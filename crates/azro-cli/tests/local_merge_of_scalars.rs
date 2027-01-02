//! A local merged from arms of different kinds reaches its block parameter
//! as a box on every edge, whatever the kind of each arm: `x = "ab"` then
//! `if 1: x = 1` inside a function builds and runs, where the LLVM verifier
//! refused the module before (the `int` side crossed unboxed beside the box
//! of the `str`). The same for two scalar kinds (`int`, `float`, `bool`) and
//! for a scalar beside a box of a collection, through `if`, `else` and
//! `unless`; the merged value is printed, read by the dynamic services and
//! returned. Each program is built with `azroc build` and its executable
//! runs: the output is compared line by line. With the feature `llvm23-1`
//! the programs run; without it nothing runs.
#![cfg(feature = "llvm23-1")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace('\r', "")
}

/// `source` written as `name.az` in a temporary folder of its own; the
/// folder.
fn program(name: &str, source: &str) -> PathBuf {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-local-merge-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    fs::write(dir.join(format!("{name}.az")), source).expect("the file is written");
    dir
}

/// `azroc build -o` of `source` succeeds, and its executable prints
/// `expected` on the output stream, line by line, with the status 0 and
/// nothing on the error stream.
fn prints(name: &str, source: &str, expected: &str) {
    let dir = program(name, source);
    let entry = dir.join(format!("{name}.az"));
    let output = dir.join("program");
    let built = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .args([
            "build",
            entry.to_str().expect("a UTF-8 path"),
            "-o",
            output.to_str().expect("a UTF-8 path"),
        ])
        .output()
        .expect("`azroc` runs");
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {source}\n{stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()), "{source}");
    let outcome = Command::new(&output).output().expect("the executable runs");
    let out = text(&outcome.stdout);
    let err = text(&outcome.stderr);
    assert_eq!(outcome.status.code(), Some(0), "{source}: {out}{err}");
    assert!(err.is_empty(), "{source}: {err}");
    assert_eq!(out, expected, "{source}");
    let _ = fs::remove_dir_all(&dir);
}

/// A `str` merged with an `int` inside a function: the program builds, and
/// the value printed is the one the path taken gave, the string or the
/// number, for a constant condition and for one a call decides.
#[test]
fn a_string_merged_with_an_int_locally_runs() {
    prints(
        "str_int",
        "fn f()\n    x = \"ab\"\n    if 1\n        x = 1\n    print(x)\nf()\n",
        "1\n",
    );
    prints(
        "str_kept",
        "fn f()\n    x = \"ab\"\n    if 0\n        x = 1\n    print(x)\nf()\n",
        "ab\n",
    );
    prints(
        "str_int_call",
        "fn f(n)\n    x = \"ab\"\n    if n\n        x = 1\n    print(x)\nf(0)\nf(1)\n",
        "ab\n1\n",
    );
}

/// Two scalar kinds merge whatever their kinds: `int` beside `float`, `int`
/// beside `bool`, `float` beside `bool` through an `else`, and `int` beside
/// `float` through `unless`; the value printed is the one the path taken
/// gave.
#[test]
fn two_scalar_kinds_merge_whatever_their_kinds() {
    prints(
        "int_float",
        "fn f()\n    x = 1\n    if 1\n        x = 2.5\n    print(x)\nf()\n",
        "2.5\n",
    );
    prints(
        "int_bool",
        "fn f()\n    x = 1\n    if 1\n        x = true\n    print(x)\nf()\n",
        "true\n",
    );
    prints(
        "float_bool_else",
        "fn f()\n    x = 1\n    if 0\n        x = 2.5\n    else\n        x = true\n    print(x)\nf()\n",
        "true\n",
    );
    prints(
        "int_float_unless",
        "fn f()\n    x = 1\n    unless 0\n        x = 2.5\n    print(x)\nf()\n",
        "2.5\n",
    );
}

/// A scalar beside a box of a collection: the `int` side crosses as its box,
/// and the value printed is the list or the number.
#[test]
fn a_scalar_merged_with_a_collection_box_runs() {
    prints(
        "int_list",
        "fn f()\n    x = 1\n    if 1\n        x = [1, 2]\n    print(x)\nf()\n",
        "[1, 2]\n",
    );
    prints(
        "int_kept",
        "fn f()\n    x = 1\n    if 0\n        x = [1, 2]\n    print(x)\nf()\n",
        "1\n",
    );
}

/// The merged value is a box for whoever reads it: the dynamic arithmetic,
/// the dynamic negation, the comparison and the condition answer through
/// the services by the kind at run time, and a `return` carries the box.
#[test]
fn the_merged_value_reaches_the_services_and_a_return() {
    prints(
        "services",
        "fn f()\n    x = 1\n    if 1\n        x = 2.5\n    print(x)\n    print(x * 2)\n    \
         print(-x)\n    print(x == 2.5)\n    if x\n        print(\"truthy\")\nf()\n",
        "2.5\n5.0\n-2.5\ntrue\ntruthy\n",
    );
    prints(
        "returned",
        "fn f(n)\n    x = 1\n    if n\n        x = 2.5\n    return x\nprint(f(0))\nprint(f(1))\n",
        "1\n2.5\n",
    );
}
