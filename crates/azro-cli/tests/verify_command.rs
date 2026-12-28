//! The commands `verify`, `check` and `run` of `azroc` on a verified file
//! (decisions D0022, D0023 and D0026). Every test runs the binary. The
//! verification gate comes first on both builds: a file it refuses is never
//! executed. A file it admits goes to the native entry (slice R5): with the
//! feature `llvm23-1` the native entry translates an ordinary file and runs
//! it, and refuses a verified file, which is outside its subset; without the
//! feature nothing runs (`LLVM_NOT_COMPILED_IN`).

mod common;

use common::{NEXT_STEP, outside};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

/// The construct of the refusal of a verified file by the native entry: it
/// translates none (a verified file and a contract clause are outside its
/// subset), at 1:1.
const VERIFIED: &str =
    "a verified file (a `@verify` directive), which the native entry does not translate";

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

/// The number of the first line of `source` that contains `needle`, as the
/// diagnostics number the lines: from 1.
fn line_number(source: &str, needle: &str) -> usize {
    source
        .lines()
        .position(|line| line.contains(needle))
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"))
        + 1
}

/// The directive of the verified files of these tests.
const DIRECTIVE: &str = "@verify contracts\n\n";

/// A contract that does not hold: the body returns `x + 1`. The program
/// prints `2` when it runs.
const FALSE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n\n? inc(1)\n";
/// The same contract, and it holds.
const HOLDS: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\n? inc(1)\n";
/// A contract that stays UNKNOWN: nothing shows `y < 1000` at the call.
const UNKNOWN: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn twice(y: int) -> int\n    inc(y) + inc(y)\n\n? twice(1)\n";
/// An ordinary file.
const ORDINARY: &str = "fn divide(a: int, b: int) -> int\n    a / b\n\n? divide(7, 2)\n";
/// A verified file where a function holds and another stays outside the
/// translated fragment: the `while` loop.
const OUTSIDE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn total(n: int) -> int\n    let s = 0\n    while n > 0:\n        s = s + n\n        n = n - 1\n    s\n\n? inc(1)\n";
/// A file that `unsafe contract(...)` alone makes a verified file; it holds.
const UNSAFE_ALONE: &str = "fn locked(n: int) -> int\n    unsafe contract(\"the caller holds the lock\")\n    n\n\n? locked(1)\n";
/// The same file, with a construct outside the fragment: the true division.
const UNSAFE_ALONE_OUTSIDE: &str = "fn half(n: int) -> int\n    unsafe contract(\"the caller holds the lock\")\n    n / 2\n\n? half(1)\n";

#[test]
fn verify_and_check_fail_on_a_verified_file_whose_contract_is_false() {
    let dir = temp_dir("false");
    let source = format!("{DIRECTIVE}{FALSE}");
    let file = write(&dir, "false.az", &source);

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    // One line per finding (each with a position), then FAIL.
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.last(), Some(&"FAIL"), "{out}");
    assert!(lines.len() >= 3, "{out}");
    assert!(
        lines[..lines.len() - 1]
            .iter()
            .all(|line| line.starts_with(|c: char| c.is_ascii_digit()) || line.starts_with('-')),
        "one line per finding: {out}"
    );
    // The `ensures` clause is violated on its own line of the file.
    let clause_line = format!("{}:", line_number(&source, "ensures result"));
    let failing = lines
        .iter()
        .find(|line| line.starts_with(&clause_line))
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

    let holds = write(&dir, "holds.az", &format!("{DIRECTIVE}{HOLDS}"));
    let (ok, out, _) = azroc(&["verify", &holds]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");
    let (ok, out, _) = azroc(&["check", &holds]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

/// `azroc run <file>` for a file the verification gate admits: the native
/// entry decides when the binary runs programs, otherwise nothing runs.
/// Returns whether it succeeded, its output and its error.
fn run_admitted(file: &str, expected_output: &str) -> (bool, String, String) {
    let (ok, out, err) = azroc(&["run", file]);
    if NATIVE {
        assert!(ok, "`run` exits 0: {err}");
        assert_eq!(out, expected_output, "the program prints its lines");
    } else {
        assert!(!ok, "`run` without LLVM exits 1: {out}{err}");
        assert!(out.is_empty(), "nothing is executed: {out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
    }
    (ok, out, err)
}

/// A verified file the gate admits: the native entry translates none, so
/// `run` refuses it with the construct at 1:1 and nothing runs; without LLVM
/// nothing runs either.
fn run_refuses_a_verified_file(file: &str) {
    let (ok, out, err) = azroc(&["run", file]);
    assert!(!ok, "nothing runs: {out}{err}");
    assert!(out.is_empty(), "{out}");
    let expected = if NATIVE {
        outside("the top level of the file", VERIFIED, file, 1, 1)
    } else {
        common::llvm()
    };
    assert!(err.starts_with(&expected), "{err}");
    assert!(err.ends_with(NEXT_STEP), "{err}");
}

#[test]
fn run_hands_a_verified_file_the_gate_admits_and_its_ordinary_twin_to_the_native_entry() {
    let dir = temp_dir("runs");
    let verified = example();
    let text = fs::read_to_string(&verified).expect("the example is read");
    assert!(
        text.contains("@verify contracts"),
        "a verified file: {text}"
    );

    // The example holds: its verification passes. The native entry translates
    // no verified file: `run` refuses it, with the construct at 1:1, and
    // nothing runs.
    let (ok, out, _) = azroc(&["verify", &verified]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");
    run_refuses_a_verified_file(&verified);

    // Without its directive and its clauses, the file is an ordinary file: the
    // same program, translated by the native entry.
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
    run_admitted(&ordinary, "100\n0\n3\n");

    // An ordinary file that divides: the true division.
    let divide = write(&dir, "divide.az", ORDINARY);
    let (ok, out, _) = azroc(&["check", &divide]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");
    run_admitted(&divide, "3.5\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn run_refuses_a_verified_file_whose_contract_is_false() {
    let dir = temp_dir("run-false");
    let file = write(&dir, "false.az", &format!("{DIRECTIVE}{FALSE}"));

    // The file is not executed: nothing on the output stream, the report of
    // the pipeline on the error stream, then the refusal.
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    let failing = err
        .lines()
        .find(|line| line.contains("VIOLATION"))
        .unwrap_or_else(|| panic!("the report names the violated clause: {err}"));
    assert!(failing.contains("inc"), "{failing}");
    assert!(
        err.contains("the file is not executed"),
        "the refusal: {err}"
    );

    // `run` and `check` agree: the same report, the same refusal.
    let (ok, checked, err_check) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1");
    assert!(
        checked.lines().all(|line| err.contains(line)),
        "the same report: {checked}"
    );
    assert!(
        err_check.contains("no artifact is permitted"),
        "{err_check}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn run_refuses_a_verified_file_whose_contract_stays_unknown() {
    let dir = temp_dir("run-unknown");
    let file = write(&dir, "unknown.az", &format!("{DIRECTIVE}{UNKNOWN}"));

    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    let unknown = err
        .lines()
        .find(|line| line.contains("UNKNOWN") && line.contains("twice"))
        .unwrap_or_else(|| panic!("the report names the call sites: {err}"));
    assert!(unknown.contains("contracts"), "{unknown}");
    assert!(err.contains("the file is not executed"), "{err}");

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(out.trim_end().ends_with("FAIL"), "{out}");
    let (ok, _, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {err}");
    assert!(err.contains("no artifact is permitted"), "{err}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_construct_outside_the_fragment_is_refused_by_the_three_commands() {
    let dir = temp_dir("outside");
    let source = format!("{DIRECTIVE}{OUTSIDE}");
    let file = write(&dir, "outside.az", &source);
    // The `while` loop is indented by four spaces on its own line of the file.
    let at = format!("{}:5 ", line_number(&source, "while n > 0"));

    // The report names the construct and its position.
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    let diagnostic = err
        .lines()
        .find(|line| line.contains("translation"))
        .unwrap_or_else(|| panic!("the report names the construct: {err}"));
    assert!(diagnostic.starts_with(&at), "{diagnostic}");
    assert!(diagnostic.contains("total"), "{diagnostic}");
    assert!(diagnostic.contains("`while`"), "{diagnostic}");
    assert!(err.contains("the file is not executed"), "{err}");

    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1");
    assert!(
        out.lines()
            .any(|line| line.contains("translation") && line.starts_with(&at)),
        "the same diagnostic: {out}"
    );
    assert!(err.contains("no artifact is permitted"), "{err}");

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(
        out.lines()
            .any(|line| line.contains("translation") && line.starts_with(&at)),
        "the same diagnostic: {out}"
    );
    assert!(out.trim_end().ends_with("FAIL"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_clause_without_the_directive_is_the_error_e_vfy_directive() {
    let dir = temp_dir("directive");
    let file = write(&dir, "clause.az", FALSE);

    // The first clause of the file, `requires`, is named with its position:
    // its own line, indented by four spaces.
    let expected = format!(
        ":{}:5: E-VFY-DIRECTIVE: the function `inc` carries a `requires` clause",
        line_number(FALSE, "requires x")
    );
    for command in ["run", "check", "verify"] {
        let (ok, out, err) = azroc(&[command, &file]);
        assert!(!ok, "`{command}` exits 1: {out}{err}");
        assert!(
            out.is_empty(),
            "nothing on the output stream of `{command}`: {out}"
        );
        assert!(
            err.contains(&expected),
            "`{command}` names the position, the function and the clause: {err}"
        );
        assert!(
            err.contains("requires the directive `@verify`, written as the first node of the file"),
            "`{command}` says the directive is required as the first node: {err}"
        );
    }

    // `lex` and `ast` are not changed: they show the file.
    let (ok, out, err) = azroc(&["ast", &file]);
    assert!(ok, "`ast` exits 0: {err}");
    assert!(out.starts_with("Module {"), "{out}");
    assert!(
        out.contains("Requires"),
        "the clause is in the module: {out}"
    );
    let (ok, out, err) = azroc(&["lex", &file]);
    assert!(ok, "`lex` exits 0: {err}");
    assert!(
        out.contains("Ident(\"requires\")"),
        "the words of the clause are tokens: {out}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn the_error_e_vfy_directive_names_the_first_clause_of_the_file() {
    let dir = temp_dir("directive-first");
    // An `ensures` clause alone, in the second function of the file.
    let source = "fn identity(x: int) -> int\n    x\n\nfn positive(x: int) -> int\n    ensures result > 0\n    x\n\n? positive(1)\n";
    let file = write(&dir, "ensures.az", source);
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "{out}{err}");
    let expected = format!(
        ":{}:5: E-VFY-DIRECTIVE: the function `positive` carries an `ensures` clause",
        line_number(source, "ensures result")
    );
    assert!(err.contains(&expected), "{err}");

    // The error comes before the verdicts: a file that would hold is refused
    // the same way, and `verify` prints no verdict.
    let file = write(&dir, "holds-without-directive.az", HOLDS);
    for command in ["run", "check", "verify"] {
        let (ok, out, err) = azroc(&[command, &file]);
        assert!(!ok, "`{command}` exits 1: {out}{err}");
        assert!(out.is_empty(), "`{command}` prints no verdict: {out}");
        assert!(err.contains("E-VFY-DIRECTIVE"), "{err}");
        assert!(!err.contains("PASS"), "{err}");
    }

    // The directive stays the first node of the file: written later, it is the
    // parse error E-VFY-DIR of the parser.
    let misplaced = write(&dir, "misplaced.az", &format!("? 1\n{DIRECTIVE}{HOLDS}"));
    let (ok, out, err) = azroc(&["run", &misplaced]);
    assert!(!ok, "{out}{err}");
    assert!(err.contains("E-VFY-DIR"), "{err}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn an_unsafe_contract_alone_makes_the_file_a_verified_file() {
    let dir = temp_dir("unsafe");
    // The file is verified with the profile `all`: its verdict is printed,
    // and it holds.
    let file = write(&dir, "alone.az", UNSAFE_ALONE);
    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");
    // A verified file: the native entry translates none, `run` refuses it.
    run_refuses_a_verified_file(&file);
    let (ok, out, _) = azroc(&["check", &file]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");

    // A construct outside the fragment refuses the file: the translation
    // diagnostic, by itself (decision D0026).
    let file = write(&dir, "outside.az", UNSAFE_ALONE_OUTSIDE);
    let at = format!("{}:5 ", line_number(UNSAFE_ALONE_OUTSIDE, "n / 2"));
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    assert!(
        err.lines()
            .any(|line| line.starts_with(&at) && line.contains("translation")),
        "the diagnostic names the construct and its position: {err}"
    );
    assert!(err.contains("the file is not executed"), "{err}");
    let (ok, _, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {err}");
    assert!(err.contains("no artifact is permitted"), "{err}");
    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(out.trim_end().ends_with("FAIL"), "{out}");

    // `unsafe contract` does not replace the directive: a `requires` or
    // `ensures` clause beside it is still the error E-VFY-DIRECTIVE.
    const WITH_CLAUSE: &str = "fn locked(n: int) -> int\n    unsafe contract(\"the caller holds the lock\")\n    n\n\nfn always(n: int) -> int\n    ensures false\n    n\n\n? always(1)\n";
    let file = write(&dir, "with-clause.az", WITH_CLAUSE);
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "{out}{err}");
    let expected = format!(
        ":{}:5: E-VFY-DIRECTIVE: the function `always` carries an `ensures` clause",
        line_number(WITH_CLAUSE, "ensures false")
    );
    assert!(err.contains(&expected), "{err}");
    let _ = fs::remove_dir_all(&dir);
}
