//! The lowering of the member dispatch of a union operand with LLVM 23.1
//! (`llvm23-1`; AZ-0361; the plan of the dynamic values, the slice 5): a
//! module-level binding assigned an `int` and a `str`, read as `x + 1` inside
//! a function, is a `kind.test` of the box for `AZVK_INT`, the integer
//! addition on the arm the test admits and `raise.type AZOP_ADD` on the other
//! arm, lowered to R10 `azro_err_type` with the code of `AZOP_ADD`. A binding
//! of one kind declares no R10 and tests no kind for the addition. The
//! compiled program runs against the runtime static library: with the string
//! in the binding it ends with the type error of the retired interpreter and
//! the status 1.

#![cfg(feature = "llvm23-1")]
mod common;

use std::sync::Mutex;

use azro_codegen::abi::{self, R10_ERR_TYPE};
use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use common::{PROGRAM_LIMIT_SECONDS, run_program, source};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The text of the function `function` of the module `tag`, as LLVM prints
/// it: from its `define` to the next one.
fn function_text<'a>(text: &'a str, tag: &str, function: &str) -> &'a str {
    let name = abi::mangle_function(tag, function);
    let header = format!("@{name}(");
    let start = text
        .match_indices("define ")
        .find(|(at, _)| {
            text[*at..]
                .lines()
                .next()
                .is_some_and(|line| line.contains(&header))
        })
        .map(|(at, _)| at)
        .unwrap_or_else(|| panic!("no definition of {name}"));
    let end = text[start..]
        .match_indices("\ndefine ")
        .map(|(at, _)| at + 1)
        .next()
        .unwrap_or(text.len() - start);
    &text[start..start + end]
}

/// The comparisons of a masked kind byte (3.3) against the code of
/// `AZVK_INT`, 1, in `text`: the lowering of a `kind.test` for the kind
/// prints an `and` with 255 and an `icmp eq` with 1. The dispatch of a box
/// read (`print`) compares the kind byte with other codes too, so a program
/// with the dispatch is compared with one without it.
fn int_kind_tests(text: &str) -> usize {
    /// The value the line `name = ...` holds, for an `and` with 255.
    fn masked(text: &str, name: &str) -> bool {
        text.lines().any(|line| {
            line.trim_start().starts_with(&format!("{name} = and i64 ")) && line.ends_with(", 255")
        })
    }
    text.lines()
        .filter(|line| {
            let Some((_, operands)) = line.trim_start().split_once(" = icmp eq i64 ") else {
                return false;
            };
            let Some((value, constant)) = operands.split_once(", ") else {
                return false;
            };
            constant == "1" && masked(text, value)
        })
        .count()
}

/// `source` compiled: the LLVM IR before the pipeline.
fn lowered(tag: &str, source: &str) -> String {
    let options = source::options(tag);
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

/// `source` compiled, linked and run: its output, its error text and its
/// status.
fn run_source(tag: &str, source: &str) -> (String, String, Option<i32>) {
    let options = source::options(tag);
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().unwrap_or_else(|error| panic!("{tag}: {error}"));
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    let out = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    let err = String::from_utf8_lossy(&output.stderr).replace('\r', "");
    let _ = std::fs::remove_dir_all(&options.out_dir);
    (out, err, output.status.code())
}

/// The text R8 prints for the code 8 with the detail R10 composes for a
/// `str` and an `int` under `+`.
const STR_AND_INT: &str = "error: type error: unsupported operator on str and int: Add\n";

/// The dispatch lowers as the plan decides: the function that reads the
/// binding tests the kind byte of the box for `AZVK_INT` once more than a
/// function that adds a binding of one kind, adds through the integer
/// addition, and calls R10 once with the code of `AZOP_ADD`; the module
/// declares R10 as 6.2 lists it. The binding of one kind declares no R10.
#[test]
fn union_dispatch_lowers_to_a_kind_test_the_addition_and_r10() {
    let _lock = lock();
    let one_kind = lowered("union_one_kind", "x = 2\nfn f()\n    ? x + 1\nf()\n");
    let two_kinds = lowered(
        "union_two_kinds",
        "x = 1\nx = \"a\"\nfn f()\n    ? x + 1\nf()\n",
    );
    let one = function_text(&one_kind, "union_one_kind", "f");
    let two = function_text(&two_kinds, "union_two_kinds", "f");
    assert!(
        one.lines().any(|line| line.contains(" = add i64 ")),
        "the binding of one kind adds:\n{one}"
    );
    assert!(
        two.lines().any(|line| line.contains(" = add i64 ")),
        "the int arm adds:\n{two}"
    );
    assert_eq!(
        int_kind_tests(two),
        int_kind_tests(one) + 1,
        "one test of AZVK_INT more:\n{two}"
    );
    assert!(
        !one_kind.contains(&format!("declare i32 @{R10_ERR_TYPE}(")),
        "a binding of one kind declares no R10:\n{one_kind}"
    );
    assert!(
        two_kinds.contains(&format!("declare i32 @{R10_ERR_TYPE}(ptr, i32, ptr, ptr)")),
        "R10 is declared as 6.2 lists it:\n{two_kinds}"
    );
    let raises: Vec<&str> = two
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R10_ERR_TYPE}(")))
        .collect();
    assert_eq!(raises.len(), 1, "one arm raises:\n{two}");
    assert!(
        raises[0].contains("i32 1,"),
        "the code of `AZOP_ADD` is 1: {}",
        raises[0]
    );
}

/// The dispatch runs: with the string in the binding the program ends with
/// the text of the retired interpreter and the status 1, after the output
/// produced before it; with an `int` the `int` arm adds and prints.
#[test]
fn union_dispatch_runs() {
    let _lock = lock();
    let (out, err, code) = run_source(
        "union_dispatch_str",
        "x = 1\nx = \"a\"\nfn f()\n    ? x + 1\nf()\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert!(out.is_empty(), "{out}");
    assert_eq!(err, STR_AND_INT);

    let (out, err, code) = run_source(
        "union_dispatch_int",
        "x = 1\nfn f()\n    ? x + 1\nf()\nx = \"a\"\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "2\n");
}
