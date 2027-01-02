//! The lowering of the dynamic binary operation with LLVM 23.1 (`llvm23-1`;
//! AZ-0354; the slice 4a of the plan of the dynamic values): a `dyn.binop`
//! of an arithmetic code, or of `in` / `not in` on a right operand the
//! string plan proves nothing of, is one call of R12 `azro_dy_binop` with
//! the two operand boxes stored to slots of the entry block and the code of
//! the operator; the status takes the error edge, as after every service,
//! and the result is the box R12 wrote. The lowering tests no kind for such
//! an operand: the service decides at run time. The compiled programs run
//! against the runtime static library.

#![cfg(feature = "llvm23-1")]
mod common;

use std::process::Command;
use std::sync::Mutex;

use azro_codegen::abi::{self, R3_PRINT_VALUE, R10_ERR_TYPE, R12_DY_BINOP, R16_ERR_TYPE_CHECK};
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

/// An arithmetic `dyn.binop` on two boxes lowers to one call of R12 with the
/// types of 6.2 and the code of its operator; the lowering tests no kind of
/// the operands (no call of R16, the unboxing the arithmetic used before the
/// slice) and raises nothing through R10.
#[test]
fn dynamic_binop_lowers_to_r12() {
    let _lock = lock();
    let options = source::options("dynamic_binop_text");
    let compiled = compile_source(
        "d = {\"k\": 1, \"j\": 2}\n? d[\"k\"] * d[\"j\"]\n? d[\"k\"] + 3\n",
        "dynamic_binop_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains(&format!(
            "declare i32 @{R12_DY_BINOP}(ptr, i32, ptr, ptr, ptr)"
        )),
        "R12 is declared as 6.2 lists it:\n{text}"
    );
    assert_eq!(
        count(text, &format!("declare i32 @{R12_DY_BINOP}(")),
        1,
        "R12 is declared once:\n{text}"
    );
    let calls: Vec<&str> = text
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R12_DY_BINOP}(")))
        .collect();
    assert_eq!(calls.len(), 2, "one call per operation:\n{text}");
    assert!(
        calls[0].contains("i32 3,"),
        "the first operation carries the code of `AZOP_MUL`, 3:\n{}",
        calls[0]
    );
    assert!(
        calls[1].contains("i32 1,"),
        "the second carries the code of `AZOP_ADD`, 1:\n{}",
        calls[1]
    );
    assert_eq!(
        count(text, &format!("call i32 @{R16_ERR_TYPE_CHECK}(")),
        0,
        "no operand is unboxed through R16:\n{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R10_ERR_TYPE}(")),
        0,
        "no type error is raised through R10:\n{text}"
    );
    assert!(
        count(text, &format!("call i32 @{R3_PRINT_VALUE}(")) >= 2,
        "the two results are printed:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The dynamic operations run: two `int` boxes multiply through R12 and the
/// result prints; an `int` beside a `float` adds as floats, where the
/// unboxing of before failed with the text of R16; an `int` beside a `str`
/// raises the type error of the retired interpreter with its text and the
/// status 1; a string in a string answers the membership.
#[test]
fn dynamic_binop_runs() {
    let _lock = lock();
    let (out, err, code) = run_source(
        "dynamic_binop_int",
        "d = {\"k\": 1, \"j\": 2}\n? d[\"k\"] * d[\"j\"]\n? d[\"k\"] + 3\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "2\n4\n");

    let (out, err, code) = run_source(
        "dynamic_binop_float",
        "d = {\"k\": 1, \"j\": 2.5}\n? d[\"k\"] + d[\"j\"]\n? d[\"k\"] * 2\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "3.5\n2\n");

    let (out, err, code) = run_source(
        "dynamic_binop_type_error",
        "d = {\"k\": 1, \"j\": \"a\"}\nprint(\"start\")\n? d[\"k\"] + d[\"j\"]\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(
        err,
        "error: type error: unsupported operator on int and str: Add\n"
    );

    let (out, err, code) = run_source(
        "dynamic_binop_membership",
        "d = {\"k\": \"b\"}\n? d[\"k\"] in \"abc\"\n? d[\"k\"] not in \"abc\"\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "true\nfalse\n");
}

/// The name of R12 is the one the runtime exports: the static library of the
/// runtime defines `azro_dy_binop` with external linkage, so an object that
/// references it links. Read with `nm` when the host has it; skipped, never
/// failed, otherwise.
#[test]
fn r12_is_the_symbol_the_runtime_exports() {
    assert_eq!(R12_DY_BINOP, "azro_dy_binop");
    assert_eq!(
        abi::R12_DECLARE,
        "declare i32 @azro_dy_binop(ptr, i32, ptr, ptr, ptr)"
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
        defined.contains(&R12_DY_BINOP),
        "the runtime defines R12: {} symbols read",
        defined.len()
    );
}
