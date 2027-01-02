//! The dynamic binary operation through `azroc run` (AZ-0354; the slice 4a
//! of the plan of the dynamic values, the decision (B-64)): the arithmetic
//! and `in` on two operands the translation does not prove are admitted and
//! decided at run time by the service R12 `azro_dy_binop`, with no kind test
//! of the lowering. `x = 2` then `? x * 3` prints `6`: a module-level binding
//! read in the body of the module is a local the translation proves, so the
//! multiplication is static and prints `6` as before the slice. The forms
//! the slice admits are the operands no analysis proves: two values read
//! from a dict add as numbers whatever their kinds, an `int` beside a `str`
//! raises the type error of the retired interpreter, and a string in a
//! string answers the membership. With the feature `llvm23-1` the programs
//! run; without the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

// This binary reads `NEXT_STEP` and `llvm` alone; `outside` stays unused.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// `source` written as `name.az` in a temporary folder of its own (the tests run
/// concurrently); its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-binop-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let path = dir.join(format!("{name}.az"));
    fs::write(&path, source).expect("the file is written");
    path
}

/// `azroc run` of `source`: its output, its error and its status.
fn run(name: &str, source: &str) -> (String, String, Option<i32>) {
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(program(name, source))
        .stdin(Stdio::null())
        .output()
        .expect("`azroc` runs");
    (
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        String::from_utf8_lossy(&output.stderr).replace('\r', ""),
        output.status.code(),
    )
}

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    /// Without LLVM nothing runs: a failure, nothing on the output stream,
    /// and the refusal of the build with its next step.
    #[test]
    fn nothing_runs_without_llvm_support() {
        let (out, err, code) = run(
            "without_llvm",
            "d = {\"k\": 1, \"j\": 2}\n? d[\"k\"] * d[\"j\"]\n",
        );
        assert_eq!(code, Some(1), "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
        assert!(err.ends_with(common::NEXT_STEP), "{err}");
    }
}

/// `x = 2` then `? x * 3` prints `6`: the principal outcome of the card for a
/// binding the translation proves (static, as before the slice).
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_binop_int() {
    let (out, err, code) = run("int", "x = 2\n? x * 3\n");
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "6\n");
}

/// Two boxes the translation proves nothing of add through R12: an `int`
/// beside a `float` gives the `float`, where the unboxing of before failed
/// with the text of R16; an `int` beside a `str` raises the type error of
/// the retired interpreter with its text and the status 1, after the output
/// produced before it.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_binop_runs_and_raises() {
    let (out, err, code) = run(
        "float",
        "d = {\"k\": 1, \"j\": 2.5}\n? d[\"k\"] + d[\"j\"]\n? d[\"k\"] * 2\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "3.5\n2\n");

    let (out, err, code) = run(
        "type_error",
        "d = {\"k\": 1, \"j\": \"a\"}\nprint(\"start\")\n? d[\"k\"] + d[\"j\"]\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(
        err,
        "error: type error: unsupported operator on int and str: Add\n"
    );
}

/// `in` on a right operand the translation proves nothing of goes through
/// R12: a string in a string answers the membership.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_binop_membership() {
    let (out, err, code) = run(
        "membership",
        "d = {\"k\": \"b\"}\n? d[\"k\"] in \"abc\"\n? d[\"k\"] not in \"abc\"\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "true\nfalse\n");
}
