//! The dynamic unary operation and the truthiness of a box through `azroc
//! run` (AZ-0360; the slice 4c of the plan of the dynamic values, the
//! decision (B-79)): `-x` and `~x` on a box the translation does not prove
//! are decided at run time by the service R11 `azro_dy_unop`, and a condition
//! on such a box by the service R15 `azro_dy_truthy`, with no kind test of
//! the lowering. The principal outcome of the card: `x = "a"` at the top
//! level, then a function reading `if x` prints `yes`, where the translation
//! refused the condition before the slice. `x = 2` then `? -x` prints `-2`
//! as before the slice: a binding the body of the module reads is a local the
//! translation proves, so the negation is static. With the feature
//! `llvm23-1` the programs run; without the feature nothing runs:
//! `LLVM_NOT_COMPILED_IN`.

// This binary reads `NEXT_STEP` and `llvm` alone; `outside` stays unused.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// `source` written as `name.az` in a temporary folder of its own (the tests run
/// concurrently); its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-unop-{name}"));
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
            "x = \"a\"\nfn f()\n    if x\n        ? \"yes\"\nf()\n",
        );
        assert_eq!(code, Some(1), "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
        assert!(err.ends_with(common::NEXT_STEP), "{err}");
    }
}

/// The principal outcome of the card: `x = "a"` at the top level, a function
/// reading `if x` prints `yes` natively, through R15 on the box of the
/// binding; an empty string is falsy, so the other arm runs.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_truthy_string_binding() {
    let (out, err, code) = run(
        "string",
        "x = \"a\"\nfn f()\n    if x\n        ? \"yes\"\nf()\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "yes\n");

    let (out, err, code) = run(
        "empty",
        "x = \"\"\nfn f()\n    if x\n        ? \"yes\"\n    else\n        ? \"no\"\nf()\n? not x\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "no\ntrue\n");
}

/// A binding of two kinds, an `int` and a `str`, decides a condition through
/// R15 whatever its kind at the call: the finding F3 of LANG-B23 lifted.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_truthy_two_kind_binding() {
    let (out, err, code) = run(
        "two_kinds",
        "x = \"a\"\nfn f()\n    if x\n        ? \"truthy\"\n    else\n        ? \"falsy\"\nx = 0\nf()\nx = 1\nf()\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "falsy\ntruthy\n");
}

/// A condition on a value of a union type: the value of `x or ""`,
/// an `int` or a `str`, is tested through R15 like a `dynamic` box; the
/// translation refused the condition before ("a condition that is a value of
/// several possible types").
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_truthy_union_value() {
    let (out, err, code) = run(
        "union",
        "fn f(x)\n    y = x or \"\"\n    if y\n        ? \"truthy\"\n    else\n        ? \"falsy\"\nf(0)\nf(1)\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "falsy\ntruthy\n");
}

/// `-x` and `~x` on a box the translation does not prove go through R11: the
/// negation of an `int` box of 2 prints `-2` and its complement `-3`; a
/// `str` under `-` raises the type error of the retired interpreter with its
/// text and the status 1, after the output produced before it.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_unop_runs_and_raises() {
    let (out, err, code) = run("int", "d = {\"k\": 2}\n? -d[\"k\"]\n? ~d[\"k\"]\n");
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "-2\n-3\n");

    let (out, err, code) = run(
        "type_error",
        "d = {\"k\": \"a\"}\nprint(\"start\")\n? -d[\"k\"]\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(err, "error: type error: bad operand for unary Neg: str\n");
}

/// `x = 2` then `? -x` prints `-2`: a guard of the base, the negation of a
/// binding the body of the module proves is static and reaches no service.
#[cfg(feature = "llvm23-1")]
#[test]
fn a_proved_negation_stays_static() {
    let (out, err, code) = run("static", "x = 2\n? -x\n");
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "-2\n");
}
