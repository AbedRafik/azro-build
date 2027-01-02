//! The annotation `-> int` is a checked contract: a `return` of a box in a
//! function annotated `-> int`, a function
//! of the top level or a method, gives an `int` through one `unbox -> int`,
//! whose kind test R16 raises at run time on a box of another kind. The
//! program keeps running when the box holds an `int`; a caller reads the
//! `int` the annotation states. With the feature `llvm23-1` the programs run;
//! without it nothing runs.

// This binary reads `NEXT_STEP` and `llvm` alone; `outside` stays unused.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// `source` written as `name.az` in a temporary folder of its own (the tests run
/// concurrently); its path.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-int-result-{name}"));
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
            "d = {\"k\": 7}\nfn f() -> int\n    return d[\"k\"]\n? f() + 1\n",
        );
        assert_eq!(code, Some(1), "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
    }
}

/// A function of the top level annotated `-> int` whose `return` is the read
/// of a dict: the box holds an `int`, the function gives it and the caller
/// adds an `int` to it. Before, the function gave the box and the addition
/// failed with the text of R10 (`unsupported operator on int and str`).
#[cfg(feature = "llvm23-1")]
#[test]
fn an_int_box_at_the_return_of_an_int_function_gives_the_int() {
    let (out, err, code) = run(
        "int",
        "d = {\"k\": 7}\nfn f() -> int\n    return d[\"k\"]\n? f()\n? f() + 1\n",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "7\n8\n");
}

/// The same function on a box of another kind: the kind test at the `return`
/// raises the type error of R16 with the kind of the box, and the program
/// stops with the status 1 after the output produced before it. Before, the
/// function gave the string.
#[cfg(feature = "llvm23-1")]
#[test]
fn a_str_box_at_the_return_of_an_int_function_raises_the_type_error() {
    let (out, err, code) = run(
        "str",
        "d = {\"k\": \"a\"}\nfn f() -> int\n    return d[\"k\"]\n? \"start\"\n? f()\n",
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert_eq!(out, "start\n");
    assert_eq!(err, "error: type error: expected int, got str\n");
}

/// A method annotated `-> int` whose `return` is a field the class does not
/// state to hold an `int`: the same kind test at the `return`. An instance
/// built with an `int` gives the `int`; one built with a string ends the
/// program with the text of R16.
#[cfg(feature = "llvm23-1")]
#[test]
fn a_box_at_the_return_of_an_int_method_is_tested_at_run_time() {
    const CLASS: &str = "class Point\n    fn __init__(self, a)\n        self.a = a\n    fn \
                         first(self) -> int\n        return self.a\n";
    let (out, err, code) = run(
        "method_int",
        &format!("{CLASS}let p = Point(4)\n? p.first()\n? p.first() + 1\n"),
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, "4\n5\n");
    let (out, err, code) = run(
        "method_str",
        &format!("{CLASS}let p = Point(\"a\")\n? p.first()\n"),
    );
    assert_eq!(code, Some(1), "{out}{err}");
    assert!(out.is_empty(), "{out}");
    assert_eq!(err, "error: type error: expected int, got str\n");
}
