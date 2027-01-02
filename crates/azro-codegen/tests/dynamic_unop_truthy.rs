//! The lowering of the dynamic unary operation and of the truthiness of a
//! box with LLVM 23.1 (`llvm23-1`; AZ-0360; the slice 4c of the plan of the
//! dynamic values): a `dyn.unop` is one call of R11 `azro_dy_unop` with the
//! code of the operator and the operand box stored to a slot of the entry
//! block, and a `dyn.truthy` is one call of R15 `azro_dy_truthy` with the box
//! in a slot; the status takes the error edge, as after every service, the
//! result of R11 is the box it wrote and the byte of R15 is the `bool` of the
//! condition. The lowering tests no kind: the services decide at run time.
//! The compiled programs run against the runtime static library.

#![cfg(feature = "llvm23-1")]
mod common;

use std::process::Command;
use std::sync::Mutex;

use azro_codegen::abi::{self, R3_PRINT_VALUE, R11_DY_UNOP, R15_DY_TRUTHY, R16_ERR_TYPE_CHECK};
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

/// A `dyn.unop` lowers to one call of R11 with the types of 6.2 and the code
/// of its operator; the lowering tests no kind of the operand (no call of
/// R16, the unboxing) and the result is printed as a box.
#[test]
fn dynamic_unop_lowers_to_r11() {
    let _lock = lock();
    let options = source::options("dynamic_unop_text");
    let compiled = compile_source(
        "d = {\"k\": 2}\n? -d[\"k\"]\n? ~d[\"k\"]\n",
        "dynamic_unop_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains(&format!("declare i32 @{R11_DY_UNOP}(ptr, i32, ptr, ptr)")),
        "R11 is declared as 6.2 lists it:\n{text}"
    );
    assert_eq!(
        count(text, &format!("declare i32 @{R11_DY_UNOP}(")),
        1,
        "R11 is declared once:\n{text}"
    );
    let calls: Vec<&str> = text
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R11_DY_UNOP}(")))
        .collect();
    assert_eq!(calls.len(), 2, "one call per operation:\n{text}");
    assert!(
        calls[0].contains("i32 23,"),
        "the negation carries the code of `AZOP_NEG`, 23:\n{}",
        calls[0]
    );
    assert!(
        calls[1].contains("i32 25,"),
        "the complement carries the code of `AZOP_BITNOT`, 25:\n{}",
        calls[1]
    );
    assert_eq!(
        count(text, &format!("call i32 @{R16_ERR_TYPE_CHECK}(")),
        0,
        "no operand is unboxed through R16:\n{text}"
    );
    assert!(
        count(text, &format!("call i32 @{R3_PRINT_VALUE}(")) >= 2,
        "the two results are printed:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A `dyn.truthy` lowers to one call of R15 with the types of 6.2, the box
/// in a slot of the entry block; the byte it writes is compared with 0 and
/// the `bool` decides the branch. A program without the dynamic rows declares
/// neither service: a static program pays nothing.
#[test]
fn dynamic_truthy_lowers_to_r15() {
    let _lock = lock();
    let options = source::options("dynamic_truthy_text");
    let compiled = compile_source(
        "x = \"a\"\nfn f()\n    if x\n        ? \"yes\"\n    return 0\n? f()\n",
        "dynamic_truthy_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains(&format!("declare i32 @{R15_DY_TRUTHY}(ptr, ptr, ptr)")),
        "R15 is declared as 6.2 lists it:\n{text}"
    );
    assert_eq!(
        count(text, &format!("declare i32 @{R15_DY_TRUTHY}(")),
        1,
        "R15 is declared once:\n{text}"
    );
    let calls: Vec<&str> = text
        .lines()
        .filter(|line| line.contains(&format!("call i32 @{R15_DY_TRUTHY}(")))
        .collect();
    assert_eq!(calls.len(), 1, "one call for the condition:\n{text}");
    assert_eq!(
        count(text, &format!("declare i32 @{R11_DY_UNOP}(")),
        0,
        "a module without a `dyn.unop` declares no R11:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);

    let options = source::options("static_truthy_text");
    let compiled = compile_source(
        "x = 2\n? -x\nif x\n    ? \"yes\"\n",
        "static_truthy_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert_eq!(
        count(text, &format!("declare i32 @{R11_DY_UNOP}(")),
        0,
        "a static negation declares no R11:\n{text}"
    );
    assert_eq!(
        count(text, &format!("declare i32 @{R15_DY_TRUTHY}(")),
        0,
        "a static condition declares no R15:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The dynamic rows run: the negation and the complement of an `int` box
/// answer through R11; a string binding decides a condition through R15, an
/// `int` box of 0 is falsy and `not` of it is `true`; a `str` under `-`
/// raises the type error of the retired interpreter with its text and the
/// status 1.
#[test]
fn dynamic_unop_and_truthy_run() {
    let _lock = lock();
    let (out, err, code) = run_source(
        "dynamic_unop_int",
        "d = {\"k\": 2}\n? -d[\"k\"]\n? ~d[\"k\"]\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "-2\n-3\n");

    let (out, err, code) = run_source(
        "dynamic_truthy_string",
        "x = \"a\"\nfn f()\n    if x\n        ? \"yes\"\n    return 0\n? f()\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "yes\n");

    let (out, err, code) = run_source(
        "dynamic_truthy_int",
        "d = {\"k\": 0}\nif d[\"k\"]\n    ? \"yes\"\nelse\n    ? \"no\"\n? not d[\"k\"]\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "no\ntrue\n");

    let (out, err, code) = run_source(
        "dynamic_unop_type_error",
        "d = {\"k\": \"a\"}\nprint(\"start\")\n? -d[\"k\"]\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(err, "error: type error: bad operand for unary Neg: str\n");
}

/// The names of R11 and R15 are the ones the runtime exports: the static
/// library of the runtime defines `azro_dy_unop` and `azro_dy_truthy` with
/// external linkage, so an object that references them links. Read with `nm`
/// when the host has it; skipped, never failed, otherwise.
#[test]
fn r11_and_r15_are_the_symbols_the_runtime_exports() {
    assert_eq!(R11_DY_UNOP, "azro_dy_unop");
    assert_eq!(
        abi::R11_DECLARE,
        "declare i32 @azro_dy_unop(ptr, i32, ptr, ptr)"
    );
    assert_eq!(R15_DY_TRUTHY, "azro_dy_truthy");
    assert_eq!(
        abi::R15_DECLARE,
        "declare i32 @azro_dy_truthy(ptr, ptr, ptr)"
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
    for service in [R11_DY_UNOP, R15_DY_TRUTHY] {
        assert!(
            defined.contains(&service),
            "the runtime defines {service}: {} symbols read",
            defined.len()
        );
    }
}
