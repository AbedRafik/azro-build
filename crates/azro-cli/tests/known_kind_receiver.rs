//! AZ-0353 (the decision (B-63)): a method call on a receiver of a kind the
//! translation knows to hold no instance is compiled as `instance.call`
//! (R50): the program builds, the lines before the call print, and the call
//! raises the error 19 at run time with the text the runtime uses for a
//! method a kind does not have. With the feature `llvm23-1` the programs run
//! natively; without it nothing runs.
#![cfg(feature = "llvm23-1")]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// Runs `azroc run` on `source`: whether it succeeded, its output, its error.
fn run(name: &str, source: &str) -> (bool, String, String) {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-known-kind-receiver-{name}"));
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

/// The program builds and runs: `printed` is on the output, the error 19
/// names the method and the kind on the error stream, and the status is not
/// a success.
fn raises_error_19(name: &str, source: &str, printed: &str, text: &str) {
    let (ok, stdout, stderr) = run(name, source);
    assert!(!ok, "{source}\n{stdout}{stderr}");
    assert!(stdout.starts_with(printed), "{source}\n{stdout}");
    assert!(
        stderr.contains(&format!("error: {text}")),
        "{source}\n{stderr}"
    );
}

#[test]
fn a_method_call_on_an_int_raises_the_error_19_at_run_time() {
    raises_error_19(
        "int",
        "n = 2\n? \"start\"\n? n.foo()\n",
        "start\n",
        "attribute `foo` not found on `int`",
    );
}

#[test]
fn a_method_a_string_does_not_have_raises_the_error_19_at_run_time() {
    raises_error_19(
        "str",
        "? \"abc\".lower()\n",
        "",
        "attribute `lower` not found on `str`",
    );
}

/// The arguments are evaluated, each once, before the service raises.
#[test]
fn the_arguments_are_evaluated_before_the_call_raises() {
    raises_error_19(
        "arguments",
        "fn side()\n    ? \"argument\"\n    return 1\nn = 2\n? n.foo(side(), side())\n",
        "argument\nargument\n",
        "attribute `foo` not found on `int`",
    );
}
