//! The member dispatch of a union operand through `azroc run` (AZ-0361; the
//! plan of the dynamic values, the slice 5): a module-level binding assigned
//! an `int` and a `str`, read as `x + 1` inside a function, is admitted by
//! the translation and decided at run time by a kind test on the box. With
//! the feature `llvm23-1` the `int` arm adds through the integer addition and
//! the other arm raises the type error of the retired interpreter through
//! R10. A binding of one kind keeps its path. Without the feature nothing
//! runs: `LLVM_NOT_COMPILED_IN`.

// This binary reads `llvm` alone; the rest of `common` stays unused.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// `source` written as `name.az` in a temporary folder of its own (the tests
/// run concurrently); its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-union-dispatch-{name}"));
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

/// Without LLVM nothing runs: a failure, nothing on the output stream, and
/// the refusal of the build with its next step.
#[cfg(not(feature = "llvm23-1"))]
#[test]
fn nothing_runs_without_llvm_support() {
    let (out, err, code) = run(
        "without_llvm",
        "x = 1\nx = \"a\"\nfn f()\n    ? x + 1\nf()\n",
    );
    assert_eq!(code, Some(1), "{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.starts_with(&common::llvm()), "{err}");
    assert!(err.ends_with(common::NEXT_STEP), "{err}");
}

/// The arm that raises: `x = 1`, `x = "a"`, then `? x + 1` inside a function
/// raises the type error of the retired interpreter through R10, `type error:
/// unsupported operator on str and int: Add`, with the status 1 and nothing
/// on the output stream.
#[cfg(feature = "llvm23-1")]
#[test]
fn union_dispatch_str() {
    let (out, err, code) = run("str", "x = 1\nx = \"a\"\nfn f()\n    ? x + 1\nf()\n");
    assert_eq!(code, Some(1), "{out}{err}");
    assert!(out.is_empty(), "{out}");
    assert_eq!(
        err,
        "error: type error: unsupported operator on str and int: Add\n"
    );
}

/// The `int` arm: `x = 2` alone, then `? x + 1` inside a function prints `3`
/// with the status 0, as before; a call of the function while the two-kind
/// binding still holds its `int` prints the sum the same way.
#[cfg(feature = "llvm23-1")]
#[test]
fn union_dispatch_int() {
    let (out, err, code) = run("int", "x = 2\nfn f()\n    ? x + 1\nf()\n");
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "3\n");

    let (out, err, code) = run(
        "int_then_str",
        "x = 1\nfn f()\n    ? x + 1\nf()\nx = \"a\"\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "2\n");
}
