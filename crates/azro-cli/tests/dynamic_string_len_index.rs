//! `check` and `verify` of `azroc` on `len(x)` and `x[i]` on a value typed
//! `dynamic` (AZ-0200, the decision (559)): both answer the refusal of the
//! translation by name, with the cause and the position, for a value the
//! proof refuses, and both admit the program a captured `str` proves. Every
//! test runs the binary.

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

/// The refusal of a `len` of `x` the proof refuses.
const LEN_OF_X: &str = "a `len` of `x`, whose value the compiler cannot prove a string on every \
                        path: bind it as a string (a parameter or a local typed `str`, a call \
                        of a `-> str` function)";

/// A `dynamic` that is a list on one path: `check` prints the diagnostic of
/// the translation at the `len` and fails with the refusal of `run`; `verify`
/// prints the diagnostic and `FAIL`.
#[test]
fn check_and_verify_refuse_a_len_of_a_mixed_join_alike() {
    let path = program(
        "mixed",
        "fn f(c)\n    if c\n        x = \"ab\"\n    else\n        x = [1, 2]\n    ? len(x)\nf(1)\n",
    );
    // The file as a diagnostic names it: under the root of the program.
    let name = std::path::Path::new(&path)
        .file_name()
        .unwrap()
        .to_string_lossy();
    // The diagnostic takes the form of the discovery: the file, the position,
    // the construct, then the note that names the function.
    let diagnostic = format!("{name}:6:7: error: {LEN_OF_X}\n  in the function `f`\n");
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(!ok, "{stdout}{stderr}");
    assert!(stdout.starts_with(&diagnostic), "{stdout}");
    assert!(
        stderr.starts_with(&format!("error: {name}: "))
            && stderr.contains(
                "outside the subset the native compiler builds; no artifact is permitted\n"
            ),
        "{stderr}"
    );
    let (ok, stdout, stderr) = azroc(&["verify", &path]);
    assert!(!ok, "{stdout}{stderr}");
    assert!(stdout.starts_with(&diagnostic), "{stdout}");
    assert!(stdout.ends_with("FAIL\n"), "{stdout}");
    assert_eq!(stderr, "", "{stderr}");
}

/// A string a loop carries and its body turns into a list, read at an index
/// inside the loop: refused at the index, in the top level of the file.
#[test]
fn check_and_verify_refuse_an_index_of_a_loop_carried_string_alike() {
    let path = program("loop", "x = \"ab\"\nwhile 0 < 0\n    ? x[0]\n    x = [1]\n");
    // The file as a diagnostic names it: under the root of the program.
    let name = std::path::Path::new(&path)
        .file_name()
        .unwrap()
        .to_string_lossy();
    // The diagnostic takes the form of the discovery: the file, the position,
    // the construct, then the note that names the top level of the file.
    let diagnostic = format!(
        "{name}:3:7: error: an index of `x`, whose value the compiler cannot prove a string on \
         every path: bind it as a string (a parameter or a local typed `str`, a call of a `-> \
         str` function)\n  in the top level of the file\n"
    );
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(!ok, "{stdout}{stderr}");
    assert_eq!(stdout, diagnostic, "{stdout}");
    let (ok, stdout, stderr) = azroc(&["verify", &path]);
    assert!(!ok, "{stdout}{stderr}");
    assert!(stdout.ends_with("FAIL\n"), "{stdout}");
    // The message of the diagnostic, its note, then `FAIL`.
    assert_eq!(stdout.lines().count(), 3, "{stdout}");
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
