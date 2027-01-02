//! `check` and `verify` of `azroc` on `len(x)` and `x[i]` on a value typed
//! `dynamic` (AZ-0200, the decision (559); AZ-0359, the decision (B-78)): a
//! value a path gives a string and another path another kind takes the
//! dynamic form and both commands admit the program; both admit the program
//! a captured `str` proves too. Every test runs the binary.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// Runs `azroc` with `args`: whether it succeeded, its output, its error.
fn azroc(args: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .args(args)
        .output()
        .expect("`azroc` runs");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// `source` written as `name.az` in a temporary folder; its path.
fn program(name: &str, source: &str) -> String {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-string-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let path = dir.join(format!("{name}.az"));
    fs::write(&path, source).expect("the file is written");
    path.to_str().expect("a UTF-8 path").to_owned()
}

/// A value a path gives a string and another path another kind (AZ-0359, the
/// decision (B-78)): the dynamic form of `len` and of the index, a string
/// kind test with the string service on one arm and the rule of a list on the
/// other; `check` and `verify` admit the program alike, without LLVM. Before
/// AZ-0359 both refused it by name.
#[test]
fn check_and_verify_admit_a_len_of_a_mixed_join_alike() {
    let path = program(
        "mixed",
        "fn f(c)\n    if c\n        x = \"ab\"\n    else\n        x = [1, 2]\n    ? len(x)\nf(1)\n",
    );
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(stdout, format!("OK {path}\n"));
    let (ok, stdout, stderr) = azroc(&["verify", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(
        stdout,
        format!("OK {path} carries no verification obligation\n")
    );
}

/// The same for an index of a string a loop carries and its body turns into a
/// list, at the top level of the file.
#[test]
fn check_and_verify_admit_an_index_of_a_loop_carried_string_alike() {
    let path = program("loop", "x = \"ab\"\nwhile 0 < 0\n    ? x[0]\n    x = [1]\n");
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(stdout, format!("OK {path}\n"));
    let (ok, stdout, stderr) = azroc(&["verify", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(
        stdout,
        format!("OK {path} carries no verification obligation\n")
    );
}

/// A `str` parameter captured by a lambda: `len` and the index inside the
/// lambda are admitted, and both commands answer `OK` without LLVM.
#[test]
fn check_and_verify_admit_a_str_captured_by_a_lambda() {
    let path = program(
        "captured",
        "fn outer(s: str)\n    size = () => len(s)\n    first = () => s[0]\n    ? size()\n    \
         ? first()\nouter(\"ab\")\n",
    );
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(stdout, format!("OK {path}\n"));
    let (ok, stdout, stderr) = azroc(&["verify", &path]);
    assert!(ok, "{stdout}{stderr}");
    assert_eq!(
        stdout,
        format!("OK {path} carries no verification obligation\n")
    );
}
