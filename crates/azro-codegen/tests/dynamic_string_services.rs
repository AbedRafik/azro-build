//! The lowering of the string services on a box the function does not prove
//! a string box, with LLVM 23.1 (`llvm23-1`; AZ-0359; the decision (B-78)):
//! `len(x)` and `x[i]` on a value a path gives a string and another path
//! another kind are a string kind test on the value, `str.len` / `str.get`
//! on the string arm and `list.len` / `list.get` on the other arm; the six
//! comparisons of a string with such a value are the test, the row on the
//! string arm and `raise.type`, lowered to R10, on the other arm; the
//! repetition with such a string operand is `dyn.binop AZOP_MUL`, lowered to
//! R12. The compiled programs run against the runtime static library.

#![cfg(feature = "llvm23-1")]
mod common;

use azro_codegen::abi::{
    R10_ERR_TYPE, R12_DY_BINOP, R24_LIST_LEN, R25_LIST_GET, R52_STR_GET, R54_STR_LEN,
    R55_STR_REPEAT,
};
use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use common::{PROGRAM_LIMIT_SECONDS, run_program, source};
use std::sync::Mutex;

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

/// The lowered text of `source`: the string kind tests of the module, as the
/// lowering of a `kind.test` prints them (a comparison of a masked kind byte
/// against 4 or 17).
fn string_kind_tests(text: &str) -> usize {
    text.lines()
        .filter(|line| line.contains(" = icmp eq i64 "))
        .filter(|line| line.trim_end().ends_with(" 4") || line.trim_end().ends_with(" 17"))
        .count()
}

/// `source` compiled, linked and run: its output, its error text and its status.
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

/// A value a path gives a string and another path a list.
const MERGED: &str = "x = \"ab\"\nif 1\n    x = [1, 2]\n";

/// `len` and the index on the merged value lower as the plan decides: the
/// module tests the string kinds of the box, calls R54 and R52 on the string
/// arms, and R24 and R25 on the other arms.
#[test]
fn dynamic_len_and_index_lower_to_a_kind_test_with_both_services() {
    let _lock = lock();
    let options = source::options("dynamic_string_services_text");
    let compiled = compile_source(
        &format!("{MERGED}print(len(x))\nprint(x[0])\n"),
        "dynamic_string_services_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        string_kind_tests(text) >= 4,
        "two string kind tests:\n{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R54_STR_LEN}(")),
        1,
        "{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R52_STR_GET}(")),
        1,
        "{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R24_LIST_LEN}(")),
        1,
        "{text}"
    );
    assert!(
        count(text, &format!("call i32 @{R25_LIST_GET}(")) >= 1,
        "the list arm of the index: {text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A comparison of a string with the merged value lowers to the kind test,
/// the row on the string arm and one call of R10 with the code of `AZOP_EQ`
/// on the other arm; the repetition on the box of a two-kind binding lowers
/// to R12 and calls R55 nowhere in the module.
#[test]
fn dynamic_comparison_and_repetition_lower_to_r10_and_r12() {
    let _lock = lock();
    let options = source::options("dynamic_string_services_compare_text");
    let compiled = compile_source(
        &format!("{MERGED}print(\"ab\" == x)\n"),
        "dynamic_string_services_compare_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains(&format!("declare i32 @{R10_ERR_TYPE}(ptr, i32, ptr, ptr)")),
        "R10 is declared:\n{text}"
    );
    assert!(string_kind_tests(text) >= 2, "{text}");
    let raises = text
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R10_ERR_TYPE}")))
        .collect::<Vec<_>>();
    assert_eq!(raises.len(), 1, "one arm raises:\n{text}");
    assert!(
        raises[0].contains("i32 8,"),
        "the code of `AZOP_EQ` is 8:\n{}",
        raises[0]
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);

    let options = source::options("dynamic_string_services_repeat_text");
    let compiled = compile_source(
        "x = 1\nx = \"a\"\nfn f()\n    ? x * 2\nf()\n",
        "dynamic_string_services_repeat_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        count(text, &format!("call i32 @{R12_DY_BINOP}(")) >= 1,
        "the repetition is R12:\n{text}"
    );
    assert_eq!(
        count(text, &format!("call i32 @{R55_STR_REPEAT}(")),
        0,
        "no direct call of R55 on the unchecked box:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The programs run: the string arm gives the string service, the other arm
/// the rule of a list; a comparison with another kind ends the program with
/// the text of the retired interpreter and the status 1; the repetition of
/// a two-kind binding repeats the string and multiplies the number.
#[test]
fn dynamic_string_services_run() {
    let _lock = lock();
    let (out, err, code) = run_source(
        "dynamic_string_services_len_list",
        &format!("{MERGED}print(len(x))\n"),
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out, "2\n");
    let (out, err, code) = run_source(
        "dynamic_string_services_len_string",
        "x = \"ab\"\nif 0\n    x = [1, 2]\nprint(len(x))\nprint(x[1])\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out, "2\nb\n");
    let (out, err, code) = run_source(
        "dynamic_string_services_index_list",
        &format!("{MERGED}print(x[0])\n"),
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out, "1\n");
    let (out, err, code) = run_source(
        "dynamic_string_services_compare",
        "x = 1\nfn f()\n    print(\"start\")\n    print(x == \"ab\")\nf()\nx = \"a\"\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(
        err,
        "error: type error: unsupported operator on int and str: Eq\n"
    );
    let (out, err, code) = run_source(
        "dynamic_string_services_repeat",
        "x = 1\nfn f()\n    print(x * 2)\nf()\nx = \"a\"\nf()\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out, "2\naa\n");
}
