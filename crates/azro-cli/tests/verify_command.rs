//! The commands `verify` and `check` of `azroc`, and the zero cost of a
//! verified file at run time. Every test runs the binary.

use std::fs;
use std::path::{Path, PathBuf};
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

fn temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("azroc-verify-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary directory is created");
    dir
}

fn write(dir: &Path, name: &str, source: &str) -> String {
    let path = dir.join(name);
    fs::write(&path, source).expect("the file is written");
    path.to_str().expect("a UTF-8 path").to_owned()
}

/// The path of the example of the verification, from this crate.
fn example() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/verify_contracts.az")
        .to_str()
        .expect("a UTF-8 path")
        .to_owned()
}

const FALSE: &str =
    "fn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n";
const HOLDS: &str =
    "fn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n";
const ORDINARY: &str = "fn divide(a: int, b: int) -> int:\n    a / b\n";

#[test]
fn verify_and_check_fail_on_a_verified_file_whose_contract_is_false() {
    let dir = temp_dir("false");
    let file = write(&dir, "false.az", FALSE);

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    // One line per finding (the five profiles of `all`, each with a
    // position), then FAIL.
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.last(), Some(&"FAIL"), "{out}");
    assert!(lines.len() >= 3, "{out}");
    assert!(
        lines[..lines.len() - 1]
            .iter()
            .all(|line| line.starts_with(|c: char| c.is_ascii_digit()) || line.starts_with('-')),
        "one line per finding: {out}"
    );
    let failing = lines
        .iter()
        .find(|line| line.starts_with("3:"))
        .unwrap_or_else(|| panic!("the line of the clause: {out}"));
    assert!(failing.contains("inc"), "{failing}");
    assert!(
        failing.contains("VIOLATION"),
        "the clause is violated: {failing}"
    );

    // `check` parses the file, then refuses the artifact with the same lines.
    let (ok, checked, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1");
    assert!(
        checked.lines().all(|line| out.contains(line)),
        "the same lines: {checked}"
    );
    assert!(err.contains("no artifact is permitted"), "{err}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn an_ordinary_file_and_a_file_that_holds_exit_zero() {
    let dir = temp_dir("zero");
    let ordinary = write(&dir, "ordinary.az", ORDINARY);
    let (ok, out, _) = azroc(&["verify", &ordinary]);
    assert!(ok, "{out}");
    assert!(out.contains("no verification obligation"), "{out}");
    let (ok, out, _) = azroc(&["check", &ordinary]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");

    let holds = write(&dir, "holds.az", HOLDS);
    let (ok, out, _) = azroc(&["verify", &holds]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");
    let (ok, out, _) = azroc(&["check", &holds]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_verified_file_runs_like_its_copy_without_the_directive() {
    let dir = temp_dir("runs");
    let verified = example();
    let text = fs::read_to_string(&verified).expect("the example is read");
    assert!(
        text.contains("@verify contracts"),
        "a verified file: {text}"
    );

    // The example holds: its verification passes.
    let (ok, out, _) = azroc(&["verify", &verified]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");

    // Without its directive, the file is still verified: its clauses activate
    // the verification.
    let by_clause = write(
        &dir,
        "by_clause.az",
        &text.replace("@verify contracts\n", ""),
    );
    assert_ne!(by_clause, verified);
    let (ok, out, _) = azroc(&["verify", &by_clause]);
    assert!(ok, "{out}");

    // Without its directive and its clauses, the file is an ordinary file.
    let plain: String = text
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("@verify")
                && !line.starts_with("requires ")
                && !line.starts_with("ensures ")
        })
        .map(|line| format!("{line}\n"))
        .collect();
    let ordinary = write(&dir, "ordinary.az", &plain);
    let (ok, out, _) = azroc(&["verify", &ordinary]);
    assert!(ok, "{out}");
    assert!(out.contains("no verification obligation"), "{out}");

    // Three files, one program: `run` prints the same lines.
    let outputs: Vec<(bool, String)> = [&verified, &by_clause, &ordinary]
        .iter()
        .map(|path| {
            let (ok, out, _) = azroc(&["run", path]);
            (ok, out)
        })
        .collect();
    assert!(outputs.iter().all(|(ok, _)| *ok), "{outputs:?}");
    assert!(
        !outputs[0].1.trim().is_empty(),
        "the program prints: {outputs:?}"
    );
    assert_eq!(outputs[0].1, outputs[1].1);
    assert_eq!(outputs[0].1, outputs[2].1);
    let _ = fs::remove_dir_all(&dir);
}
