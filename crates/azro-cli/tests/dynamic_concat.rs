//! The dynamic concatenation through `azroc run` (AZ-0343; the plan of the
//! dynamic values, D1 to D4): a concatenation with `+` of a string the string
//! analysis proves and of a box it does not prove a string box is admitted by
//! the translation and decided at run time by a kind test on the box. With
//! the feature `llvm23-1` the string arm concatenates through R18, the other
//! arm raises the type error of the retired interpreter through R10, and the
//! operands are evaluated left then right, each once, before the test.
//! Without the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

// This binary reads `NEXT_STEP` and `llvm` alone; `outside` stays unused.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// `source` written as `name.az` in a temporary folder of its own (the tests run
/// concurrently); its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-concat-{name}"));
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
            "d = {\"k\": \"b\"}\nprint(\"a\" + d[\"k\"])\n",
        );
        assert_eq!(code, Some(1), "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
        assert!(err.ends_with(common::NEXT_STEP), "{err}");
    }
}

/// The string arm: `d = {"k": "b"}` then `print("a" + d["k"])` prints `ab`, the
/// result of R18 printed through its handle, and the program ends with the
/// status 0; the box on the left concatenates the same way.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_concat_string() {
    let (out, err, code) = run(
        "string",
        "d = {\"k\": \"b\"}\nprint(\"a\" + d[\"k\"])\nprint(d[\"k\"] + \"c\")\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "ab\nbc\n");
}

/// The other arm: `d = {\"k\": 1}` then `print("a" + d["k"])` raises the type
/// error of the retired interpreter through R10, `type error: unsupported
/// operator on str and int: Add`, after the output produced before it; the
/// status is 1.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_concat_int() {
    let (out, err, code) = run(
        "int",
        "d = {\"k\": 1}\nprint(\"start\")\nprint(\"a\" + d[\"k\"])\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(
        err,
        "error: type error: unsupported operator on str and int: Add\n"
    );
}

/// The operands are evaluated left then right, each once, before the kind
/// test: a call in the left operand and a call in the right operand each
/// print once, the left one first, and the error follows them.
#[cfg(feature = "llvm23-1")]
#[test]
fn dynamic_concat_order() {
    let source = "d = {\"k\": 1}\n\
                  fn left() -> str:\n    print(\"left\")\n    return \"a\"\n\
                  fn right():\n    print(\"right\")\n    return \"k\"\n\
                  print(left() + d[right()])\n";
    let (out, err, code) = run("order", source);
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "left\nright\n");
    assert_eq!(
        err,
        "error: type error: unsupported operator on str and int: Add\n"
    );
}
