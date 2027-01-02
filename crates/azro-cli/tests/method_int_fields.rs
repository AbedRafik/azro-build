//! AZ-0366: a method annotated `-> int` whose `return` is an arithmetic on
//! two fields the class states to hold an `int` (every method of the class
//! assigns them `int` literals) keeps the static path: each read is unboxed
//! through R16 and the addition is the static row, so `p.sum()` prints `3`.
//! A subclass that assigns another kind to a field withdraws the statement
//! of its base: the arithmetic of the base's method is then the dynamic
//! operation of AZ-0354, which R12 decides at run time by the kinds. With the
//! feature `llvm23-1` the programs run natively; without it nothing runs.
#![cfg(feature = "llvm23-1")]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// Runs `azroc run` on `source`: whether it succeeded, its output, its error.
fn run(name: &str, source: &str) -> (bool, String, String) {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-method-int-fields-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let path = dir.join(format!("{name}.az"));
    fs::write(&path, source).expect("the file is written");
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&path)
        .output()
        .expect("`azroc` runs");
    let _ = fs::remove_dir_all(&dir);
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// `p.sum()` prints `3`; the reads of the module body are static too.
#[test]
fn the_sum_of_two_int_fields_prints_three() {
    let (ok, stdout, stderr) = run(
        "sum",
        "class Point\n    fn __init__(self)\n        self.a = 1\n        self.b = 2\n    fn \
         sum(self) -> int\n        return self.a + self.b\nlet p = Point()\n? p.sum()\n? p.a + \
         p.b\n? p.a\n",
    );
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(stdout, "3\n3\n1\n");
}

/// A subclass assigns a string to a field its base states to hold an `int`:
/// the base's method reads a box, and R12 refuses the addition at run time
/// with the text of an operator on a `str` and an `int`.
#[test]
fn a_subclass_with_another_kind_takes_the_dynamic_arithmetic() {
    let (ok, stdout, stderr) = run(
        "subclass",
        "class Base\n    fn __init__(self)\n        self.a = 1\n        self.b = 2\n    fn \
         sum(self)\n        return self.a + self.b\nclass Derived(Base)\n    fn __init__(self)\n        \
         self.a = \"x\"\n        self.b = 2\nlet d = Derived()\n? d.sum()\n",
    );
    assert!(!ok, "{stdout}{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(
        stderr.contains("error: type error: unsupported operator on str and int: Add"),
        "{stderr}"
    );
}
