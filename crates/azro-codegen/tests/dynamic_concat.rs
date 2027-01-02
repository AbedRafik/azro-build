//! The lowering of the dynamic concatenation with LLVM 23.1 (`llvm23-1`;
//! AZ-0343; the plan of the dynamic values): a concatenation with `+` of a
//! string the string analysis proves and of a box it does not prove a string
//! box is a kind test on the box, the concatenation R18 on the string arm and
//! `raise.type`, lowered to R10 `azro_err_type`, on the other arm. A
//! concatenation the analysis proves keeps the direct call of R18: no kind
//! test and no R10 (D2). The compiled programs run against the runtime static
//! library: the string arm prints the concatenation, the other arm prints the
//! type error of the retired interpreter and ends with the status 1, after
//! the output produced before it.

#![cfg(feature = "llvm23-1")]
mod common;

use std::process::Command;
use std::sync::Mutex;

use azro_codegen::abi::{self, R10_ERR_TYPE, R18_STR_CONCAT, R19_RELEASE_HANDLE};
use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use common::{PROGRAM_LIMIT_SECONDS, run_program, source};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The number of lines of `text` that contain `needle`.
fn count(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// The string kind tests of `text`: the `or` of two comparisons of masked
/// kind bytes (3.3) against 4 (`AZVK_STR_STATIC`) and 17 (`AZVK_STR`), as
/// the lowering of the two `kind.test` of a dynamic concatenation and their
/// `bor` prints it. The dispatch of a box read (`print`, a subscript) masks
/// the kind byte and chains its own comparisons too, so a masked byte alone
/// is no proof of a string kind test.
fn string_kind_tests(text: &str) -> usize {
    /// The kind a comparison of the value `name` ends with.
    fn compared<'a>(text: &'a str, name: &str) -> Option<&'a str> {
        let line = text.lines().find(|line| {
            line.trim_start()
                .starts_with(&format!("{name} = icmp eq i64 "))
        })?;
        line.rsplit(',').next()
    }
    text.lines()
        .filter(|line| {
            let Some((_, sides)) = line.split_once(" = or i1 ") else {
                return false;
            };
            let Some((left, right)) = sides.split_once(", ") else {
                return false;
            };
            matches!(
                (compared(text, left), compared(text, right)),
                (Some(" 4"), Some(" 17")) | (Some(" 17"), Some(" 4"))
            )
        })
        .count()
}

/// `source` compiled, linked and run: its output lines on stdout, its error
/// text and its status.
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

/// The error the other arm raises, the text R8 prints for the code 8 with the
/// detail R10 composes for a `str` and an `int` under `+`.
const STR_AND_INT: &str = "error: type error: unsupported operator on str and int: Add\n";

/// A concatenation the analysis proves pays nothing (D2): two literals, two
/// literals inside a function, and a string a callee returns on every exit
/// keep the direct call of R18 — the lowered module declares no R10 and
/// tests no string kind.
#[test]
fn static_concat_pays_nothing() {
    let _lock = lock();
    let options = source::options("static_concat_pays_nothing");
    let compiled = compile_source(
        "? \"a\" + \"b\"\nfn g():\n    return \"x\" + \"y\"\n? \"c\" + g()\n",
        "static_concat_pays_nothing",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert_eq!(
        count(text, &format!("call i32 @{R18_STR_CONCAT}")),
        3,
        "three concatenations through R18:\n{text}"
    );
    // The symbol with its opening parenthesis: R16 `azro_err_type_check`
    // holds the name of R10 as a prefix and is declared for every module.
    assert!(
        !text.contains(&format!("declare i32 @{R10_ERR_TYPE}(")),
        "a proved concatenation declares no R10:\n{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R10_ERR_TYPE}(")),
        0,
        "a proved concatenation calls no R10:\n{text}"
    );
    assert_eq!(string_kind_tests(text), 0, "no string kind test:\n{text}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The dynamic concatenation lowers as the plan decides (D2, D3, D4): the
/// module declares R10 with the types of 6.2, the module body tests the kind
/// byte of the unproved box twice (`AZVK_STR_STATIC`, then `AZVK_STR`), calls
/// R18 once on the string arm, calls R10 once with the code of `AZOP_ADD`
/// on the other arm, and every exit releases the handle of the result
/// through R19.
#[test]
fn dynamic_concatenation_lowers_to_a_kind_test_r18_and_r10() {
    let _lock = lock();
    let options = source::options("dynamic_concatenation_text");
    let compiled = compile_source(
        "d = {\"k\": \"b\"}\nprint(\"a\" + d[\"k\"])\n",
        "dynamic_concatenation_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains(&format!("declare i32 @{R10_ERR_TYPE}(ptr, i32, ptr, ptr)")),
        "R10 is declared as 6.2 lists it:\n{text}"
    );
    assert_eq!(
        string_kind_tests(text),
        1,
        "one string kind test, of two comparisons:\n{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R18_STR_CONCAT}")),
        1,
        "the string arm concatenates once:\n{text}"
    );
    let raises = text
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R10_ERR_TYPE}")))
        .collect::<Vec<_>>();
    assert_eq!(raises.len(), 1, "one arm raises:\n{text}");
    assert!(
        raises[0].contains("i32 1,"),
        "the code of `AZOP_ADD` is 1:\n{}",
        raises[0]
    );
    assert!(
        count(text, &format!("call i32 @{R19_RELEASE_HANDLE}")) >= 2,
        "the normal exit and the error return release the handle of the result:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The dynamic concatenation runs: the string arm prints `ab`, the result of
/// R18 printed through its handle; the other arm ends the program with the
/// text of the retired interpreter and the status 1, after the output
/// produced before it; the operands are evaluated left then right, each once,
/// before the test.
#[test]
fn dynamic_concatenation_runs() {
    let _lock = lock();
    let (out, err, code) = run_source(
        "dynamic_concatenation_string",
        "d = {\"k\": \"b\"}\nprint(\"a\" + d[\"k\"])\nprint(d[\"k\"] + \"c\")\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "ab\nbc\n");

    let (out, err, code) = run_source(
        "dynamic_concatenation_int",
        "d = {\"k\": 1}\nprint(\"start\")\nprint(\"a\" + d[\"k\"])\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(err, STR_AND_INT);

    let (out, err, code) = run_source(
        "dynamic_concatenation_order",
        "d = {\"k\": 1}\n\
         fn left() -> str:\n    print(\"left\")\n    return \"a\"\n\
         fn right():\n    print(\"right\")\n    return \"k\"\n\
         print(left() + d[right()])\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "left\nright\n");
    assert_eq!(err, STR_AND_INT);
}

/// The name of R10 is the one the runtime exports: the static library of the
/// runtime defines `azro_err_type` with external linkage, so an object that
/// references it links. Read with `nm` when the host has it; skipped, never
/// failed, otherwise.
#[test]
fn r10_is_the_symbol_the_runtime_exports() {
    assert_eq!(R10_ERR_TYPE, "azro_err_type");
    assert_eq!(
        abi::R10_DECLARE,
        "declare i32 @azro_err_type(ptr, i32, ptr, ptr)"
    );
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let Ok(listed) = Command::new("nm")
        .args([
            "-g",
            "--defined-only",
            runtime.to_str().expect("a UTF-8 path"),
        ])
        .output()
    else {
        return;
    };
    if !listed.status.success() {
        return;
    }
    let listed = String::from_utf8_lossy(&listed.stdout);
    let defined: Vec<&str> = listed
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .collect();
    assert!(
        defined.contains(&R10_ERR_TYPE),
        "the runtime defines R10: {} symbols read",
        defined.len()
    );
}
