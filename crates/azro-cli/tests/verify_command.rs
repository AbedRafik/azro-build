//! The commands `verify`, `check`, `run` and `build` of `azroc` on a verified
//! file (decisions D0022, D0023 and D0026), and `check` and `verify` on an
//! ordinary file: the static answer of `run`, short of codegen and execution
//! (the decision (536)). Every test runs the binary. The
//! verification gate comes first on every route: a file it refuses is never
//! executed and never built, and `run` and `build` print the same report of
//! its findings. A file it admits, verified or ordinary, goes to the native
//! entry with that report,
//! which verifies it once and translates it as its ordinary twin (slice
//! R5): with the feature `llvm23-1` the program runs, and `build` produces
//! its executable; without the feature nothing runs (`LLVM_NOT_COMPILED_IN`),
//! and `check` and `verify` still reach the translation and the verifier of
//! the Typed IR, which need no LLVM.

// Of the texts of `common`, this target uses the refusal of the build
// without LLVM only: a file the gate admits is refused by nothing else.
#[allow(dead_code)]
mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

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

/// The lines of the report of the verification in the error stream of a
/// command that refuses a verified file: the lines before its refusal.
fn report_lines(stderr: &str) -> Vec<&str> {
    let end = stderr
        .lines()
        .position(|line| line.starts_with("error:"))
        .unwrap_or(stderr.lines().count());
    stderr.lines().take(end).collect()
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

/// The recorded output of the example of the verification: `100`, `0`, `3`.
const EXAMPLE_OUTPUT: &str = "100\n0\n3\n";

#[test]
fn run_runs_a_verified_file_the_gate_admits_as_its_ordinary_twin() {
    let dir = temp_dir("runs");
    let verified = example();
    let text = fs::read_to_string(&verified).expect("the example is read");
    assert!(
        text.contains("@verify contracts"),
        "a verified file: {text}"
    );

    // The example holds: its verification passes. The native entry erases
    // its proof evidence and translates it: the program runs and prints its
    // lines.
    let (ok, out, _) = azroc(&["verify", &verified]);
    assert!(ok, "{out}");
    assert!(out.trim_end().ends_with("PASS"), "then PASS: {out}");
    run_admitted(&verified, EXAMPLE_OUTPUT);

    // Without its directive and its clauses, the file is an ordinary file: the
    // same program, with the same output.
    let plain = plain_twin(&text);
    let ordinary = write(&dir, "ordinary.az", &plain);
    let (ok, out, _) = azroc(&["verify", &ordinary]);
    assert!(ok, "{out}");
    assert!(out.contains("no verification obligation"), "{out}");
    run_admitted(&ordinary, EXAMPLE_OUTPUT);

    // An ordinary file that divides: the true division.
    let divide = write(&dir, "divide.az", ORDINARY);
    let (ok, out, _) = azroc(&["check", &divide]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");
    run_admitted(&divide, "3.5\n");
    let _ = fs::remove_dir_all(&dir);
}

/// The ordinary twin of a verified text: the lines of the directive and of
/// the clauses removed, every other line kept.
fn plain_twin(text: &str) -> String {
    text.lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("@verify")
                && !line.starts_with("requires ")
                && !line.starts_with("ensures ")
        })
        .map(|line| format!("{line}\n"))
        .collect()
}

/// `azroc build` of a verified file the gate refuses: the report of the
/// findings, on the error stream, exactly as `azroc run` prints it; then the
/// refusal of the build. The command exits 1 and writes no executable,
/// whatever the obligation that fails, with or without LLVM in the binary:
/// the gate comes before the native entry.
#[test]
fn build_refuses_a_verified_file_the_gate_refuses_with_the_report_of_run() {
    let dir = temp_dir("build-refused-report");
    for (name, body, finding, function) in [
        ("false", FALSE, "VIOLATION", "inc"),
        ("unknown", UNKNOWN, "UNKNOWN", "twice"),
        (
            "outside",
            OUTSIDE,
            "error: a `while` loop",
            "in the function `total`",
        ),
    ] {
        let file = write(&dir, &format!("{name}.az"), &format!("{DIRECTIVE}{body}"));
        let (ok, out, err) = azroc(&["build", &file]);
        assert!(!ok, "`build` of {name} exits 1: {out}{err}");
        assert!(out.is_empty(), "nothing is built: {out}");
        assert!(
            !dir.join(name).exists(),
            "no executable is written for {name}"
        );
        assert!(
            err.contains("no artifact is built"),
            "the refusal of the build: {err}"
        );
        // A finding of the analysis names its function on its line; a
        // diagnostic of the translation names the construct on its line and
        // the function on the note under it.
        let report = report_lines(&err);
        assert!(
            report
                .iter()
                .any(|line| line.contains(finding) && line.contains(function))
                || report
                    .windows(2)
                    .any(|lines| { lines[0].contains(finding) && lines[1].contains(function) }),
            "`build` of {name} names `{finding}` of `{function}`: {err}"
        );

        // The same report as `run`, line for line.
        let (ok, out, run_err) = azroc(&["run", &file]);
        assert!(!ok, "`run` of {name} exits 1: {out}{run_err}");
        assert_eq!(
            report,
            report_lines(&run_err),
            "`build` and `run` of {name}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "llvm23-1")]
mod native_build {
    use super::*;
    use std::sync::{Mutex, MutexGuard};

    /// The lock of the tests that build or run a program in this process:
    /// the gate counts its runs for the whole process, so two such tests at
    /// once would read each other's work. The tests the lock covers take it
    /// for their whole run.
    static IN_PROCESS: Mutex<()> = Mutex::new(());

    /// Holds [`IN_PROCESS`] for the test that calls it.
    fn in_process() -> MutexGuard<'static, ()> {
        IN_PROCESS
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The text of the output stream, without the carriage returns of
    /// Windows.
    fn text(bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).replace('\r', "")
    }

    /// `azroc build <file>` builds a verified file the gate admits through the
    /// same route as `run`: the verification, the erasure, the translation.
    /// The executable is the one of the ordinary twin of the file.
    #[test]
    fn build_of_a_verified_file_the_gate_admits_is_the_executable_of_its_twin() {
        let dir = temp_dir("build-verified");
        let source = fs::read_to_string(example()).expect("the example is read");
        let file = write(&dir, "verified.az", &source);
        let (ok, out, err) = azroc(&["build", &file]);
        assert!(ok, "`build` exits 0: {out}{err}");
        let program = dir.join("verified");
        let outcome = Command::new(&program)
            .output()
            .unwrap_or_else(|error| panic!("{:?} runs: {error}", program));
        assert_eq!(text(&outcome.stdout), EXAMPLE_OUTPUT, "{outcome:?}");
        assert!(outcome.status.success(), "{outcome:?}");

        // The ordinary twin: the same executable.
        let twin = write(&dir, "ordinary.az", &plain_twin(&source));
        let (ok, out, err) = azroc(&["build", &twin]);
        assert!(ok, "`build` exits 0: {out}{err}");
        let program = dir.join("ordinary");
        let outcome = Command::new(&program)
            .output()
            .unwrap_or_else(|error| panic!("{:?} runs: {error}", program));
        assert_eq!(text(&outcome.stdout), EXAMPLE_OUTPUT, "{outcome:?}");
        assert!(outcome.status.success(), "{outcome:?}");
        let _ = fs::remove_dir_all(&dir);
    }

    /// A verified file the gate refuses blocks the artifact of `build`: the
    /// command fails with the report of the gate, nothing is written,
    /// whatever the obligation that fails.
    #[test]
    fn build_of_a_verified_file_the_gate_refuses_writes_no_artifact() {
        let dir = temp_dir("build-refused");
        for (name, body) in [("false", FALSE), ("unknown", UNKNOWN), ("outside", OUTSIDE)] {
            let file = write(&dir, &format!("{name}.az"), &format!("{DIRECTIVE}{body}"));
            let (ok, out, err) = azroc(&["build", &file]);
            assert!(!ok, "`build` of {name} exits 1: {out}{err}");
            assert!(out.is_empty(), "nothing is built: {out}");
            assert!(
                err.contains("a verified file that the verification refuses")
                    && err.contains("no artifact is built"),
                "the refusal names the verification: {err}"
            );
            assert!(
                !report_lines(&err).is_empty(),
                "the report of the findings precedes the refusal: {err}"
            );
            assert!(
                !dir.join(name).exists(),
                "no executable is written for {name}"
            );
        }
        // The directive and the clauses removed, the third file is an
        // ordinary file the native entry builds: the `while` loop was
        // outside the verified fragment only.
        let plain = write(
            &dir,
            "plain.az",
            &plain_twin(&format!("{DIRECTIVE}{OUTSIDE}")),
        );
        let (ok, out, err) = azroc(&["build", &plain]);
        assert!(ok, "`build` of the plain file exits 0: {out}{err}");
        assert!(dir.join("plain").exists(), "the executable is written");
        let _ = fs::remove_dir_all(&dir);
    }

    /// The routes of `run` and of `build` verify an admitted verified file
    /// once: the gate of the command runs for its report, and the translation
    /// takes that report without running the gate again. The counter of the
    /// gate is read in this process, under the lock of the file
    /// ([`in_process`]): every other test of this binary runs the `azroc`
    /// executable, in a process of its own.
    #[test]
    fn run_and_build_verify_an_admitted_file_once() {
        let _in_process = in_process();
        let dir = temp_dir("gate-once");
        let source = format!("{DIRECTIVE}{HOLDS}");
        let file = write(&dir, "holds.az", &source);

        let before = azro_verify_pipeline::gate_runs();
        let code = azro_cli::native::run_file(Path::new(&file), "azroc").expect("the program runs");
        assert_eq!(code, 0, "the exit code of the program");
        assert_eq!(
            azro_verify_pipeline::gate_runs(),
            before + 1,
            "`run` verifies the file once"
        );

        let before = azro_verify_pipeline::gate_runs();
        let output = dir.join("holds");
        let built =
            azro_cli::native::build(Path::new(&file), &source, Some(&output)).expect("the build");
        assert_eq!(built, output);
        assert!(output.exists(), "the executable is written");
        assert_eq!(
            azro_verify_pipeline::gate_runs(),
            before + 1,
            "`build` verifies the file once"
        );
        let _ = fs::remove_dir_all(&dir);
    }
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
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    // The `while` loop is indented by four spaces on its own line of the file.
    // The diagnostic takes the form of the discovery: the file, the position,
    // then the message.
    let at = format!("{named}:{}:5: error: ", line_number(&source, "while n > 0"));

    // The report names the construct and its position.
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    let lines = err.lines().collect::<Vec<_>>();
    let at_line = lines
        .iter()
        .position(|line| line.starts_with(&at))
        .unwrap_or_else(|| panic!("the report names the construct: {err}"));
    assert!(lines[at_line].contains("`while`"), "{err}");
    assert_eq!(
        lines.get(at_line + 1),
        Some(&"  in the function `total`"),
        "{err}"
    );
    assert!(err.contains("the file is not executed"), "{err}");

    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1");
    assert!(
        out.lines().any(|line| line.starts_with(&at)),
        "the same diagnostic: {out}"
    );
    assert!(err.contains("no artifact is permitted"), "{err}");

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(
        out.lines().any(|line| line.starts_with(&at)),
        "the same diagnostic: {out}"
    );
    assert!(out.trim_end().ends_with("FAIL"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

/// A plain first assignment of a new name in a verified file (AZ-0190, the
/// decision (547)): the gate refuses it by a text that names the form, and
/// `check` and `verify` print it as they print the report of the gate.
#[test]
fn a_first_assignment_of_a_new_name_in_a_verified_file_is_refused_by_name_with_the_form() {
    let dir = temp_dir("first-assignment");
    let file = write(
        &dir,
        "first.az",
        "@verify contracts\n\nfn f(x: int) -> int\n    y = x + 1\n    y\n\n? f(1)\n",
    );
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    // The diagnostic takes the form of the discovery: the file, the position,
    // the message, then the note that names the function.
    let diagnostic = format!(
        "{named}:4:5: error: an assignment to `y`, which is not a local of the function (a name of \
         a verified file is declared by `let` before its first assignment: `let y = …`)\n  in the \
         function `f`\n"
    );

    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert!(out.starts_with(&diagnostic), "the diagnostic: {out}");
    assert!(
        err.contains("a verified file that the verification refuses")
            && err.contains("no artifact is permitted"),
        "the refusal of the gate: {err}"
    );

    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(
        out.starts_with(&diagnostic) && out.trim_end().ends_with("FAIL"),
        "the diagnostic, then FAIL: {out}"
    );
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
    // A verified file the gate admits: its clause is erased with the
    // directive of no file, and the program runs.
    run_admitted(&file, "1\n");
    let (ok, out, _) = azroc(&["check", &file]);
    assert!(ok, "{out}");
    assert!(out.contains("OK"), "{out}");

    // A construct outside the fragment refuses the file: the translation
    // diagnostic, by itself (decision D0026), in the form of the discovery.
    let file = write(&dir, "outside.az", UNSAFE_ALONE_OUTSIDE);
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    let at = format!(
        "{named}:{}:5: error: ",
        line_number(UNSAFE_ALONE_OUTSIDE, "n / 2")
    );
    let (ok, out, err) = azroc(&["run", &file]);
    assert!(!ok, "`run` exits 1: {out}{err}");
    assert!(out.is_empty(), "the program is not executed: {out}");
    assert!(
        err.lines().any(|line| line.starts_with(&at)),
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

/// An ordinary file that the translation of the native entry refuses by
/// name: a slice of a string whose step is not an integer literal, at the top
/// level of the file. `run` refuses it with the construct and its position
/// (decision 536): `check` and `verify` give the file the same static answer,
/// short of codegen and execution, without LLVM.
const SLICE_STEP: &str = "s = \"hello\"\nk = 2\n? s[0:2:k]\n";

/// What the translation names the slice: the step is at the position.
const SLICE_CONSTRUCT: &str = "a slice whose step is not an integer literal: the native path decides the walk from a constant step";

/// An ordinary file the ownership analysis refuses (AZ-0145, A3): a use
/// after the release.
const RELEASED: &str = "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    release(o)\n    \
                        let t = *o\n    return t\n\n? f()\n";

#[test]
fn an_ordinary_file_run_refuses_by_name_is_refused_by_check_and_fails_verify() {
    let dir = temp_dir("ordinary-refused");
    let file = write(&dir, "slice.az", SLICE_STEP);
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    let line = line_number(SLICE_STEP, "s[0:2:k]");
    let text = SLICE_STEP
        .lines()
        .nth(line - 1)
        .expect("the line of the slice");
    // The diagnostic names the step `k`.
    let column = text.find("2:k").expect("the step in its line") + 3;
    // The diagnostic takes the form of the discovery: the file, the position,
    // the construct, then the note that names where it stands.
    let diagnostic = format!(
        "{named}:{line}:{column}: error: {SLICE_CONSTRUCT}\n  in the top level of the file\n"
    );
    // The refusal of `run`: a summary that ends with what the command
    // refuses; the diagnostic above it names the construct and its position.
    let refused =
        format!("error: {named}: a construct outside the subset the native compiler builds");

    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert!(out.starts_with(&diagnostic), "the diagnostic: {out}");
    assert!(
        err.starts_with(&format!("{refused}; no artifact is permitted\n")),
        "`check` refuses as `run` does: {err}"
    );
    assert!(
        err.contains("remove the construct, then rerun the command"),
        "{err}"
    );

    let (ok, out, err) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}{err}");
    // The lines, then FAIL, and nothing on the error stream.
    assert_eq!(out, format!("{diagnostic}FAIL\n"), "{err}");
    assert!(err.is_empty(), "{err}");

    // With LLVM in the binary, `run` names the same construct at the same
    // position, and nothing runs.
    if NATIVE {
        let (ok, out, err) = azroc(&["run", &file]);
        assert!(!ok, "`run` exits 1: {out}{err}");
        assert!(out.is_empty(), "the program is not executed: {out}");
        assert!(
            err.starts_with(&format!(
                "{diagnostic}{refused}; the file is not executed\n"
            )),
            "{err}"
        );
    }

    // The verified twin is answered by the gate, whatever construct the gate
    // names first: its report line, the refusal of a verified file and its
    // consequence, as before; `FAIL`. Never the refusal of the static answer.
    let twin = write(&dir, "verified.az", &format!("{DIRECTIVE}{SLICE_STEP}"));
    let (ok, out, err) = azroc(&["check", &twin]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert!(
        out.lines()
            .any(|line| line.starts_with("verified.az:") && line.contains(": error: ")),
        "the diagnostic line of the gate: {out}"
    );
    assert!(
        err.contains("a verified file that the verification refuses")
            && err.contains("no artifact is permitted")
            && !err.contains("outside the subset the native compiler builds"),
        "the refusal of the gate: {err}"
    );
    let (ok, out, _) = azroc(&["verify", &twin]);
    assert!(!ok, "`verify` exits 1: {out}");
    assert!(
        out.lines()
            .any(|line| line.starts_with("verified.az:") && line.contains(": error: "))
            && out.trim_end().ends_with("FAIL"),
        "then FAIL: {out}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn an_ordinary_file_the_ownership_analysis_refuses_is_refused_by_check_and_fails_verify() {
    let dir = temp_dir("ordinary-ownership");
    let file = write(&dir, "released.az", RELEASED);
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();

    // The diagnostics of the analysis, as `run` prints them, then the
    // refusal with its consequence.
    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert!(out.is_empty(), "`check` prints no report line: {out}");
    assert!(
        err.contains(&format!(
            "error E-MEM-MOVED at {named}:4:14: use of moved value `o`"
        )) && err.contains("-->"),
        "the diagnostics of the analysis: {err}"
    );
    assert!(
        err.contains(
            "the ownership analysis refused the `mem explicit` function `f` (1 diagnostic)"
        ) && err.contains("no artifact is permitted"),
        "the refusal and its consequence: {err}"
    );

    // `verify` fails: the diagnostics of the analysis on the error stream, as
    // `run` prints them, and FAIL alone on the output stream.
    let (ok, out, err) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}{err}");
    assert_eq!(out, "FAIL\n", "{out}");
    assert!(
        err.contains(&format!(
            "error E-MEM-MOVED at {named}:4:14: use of moved value `o`"
        )),
        "the diagnostics of the analysis: {err}"
    );

    // An ordinary file that translates and verifies keeps the answers of
    // today: `OK`, and no verification obligation.
    let file = write(&dir, "ordinary.az", ORDINARY);
    let (ok, out, err) = azroc(&["check", &file]);
    assert!(ok, "`check` exits 0: {err}");
    assert!(out.contains("OK"), "{out}");
    let (ok, out, _) = azroc(&["verify", &file]);
    assert!(ok, "`verify` exits 0: {out}");
    assert!(out.contains("no verification obligation"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

/// The limit of a default through a callee the translation cannot name
/// (AZ-0193; the decision (549)), as the two commands answer it: a call
/// relying on a default through a parameter is admitted (`check` prints `OK`,
/// `verify` that the file carries no obligation; the run time answers the
/// missing argument), and a keyword argument on such a callee is refused by
/// name. The test pins the behaviour as it stands.
#[test]
fn a_default_through_a_callee_the_translation_cannot_name_is_admitted_by_both_commands() {
    let dir = temp_dir("default-unnamed-callee");
    let admitted = write(
        &dir,
        "admitted.az",
        "fn g(a, b = 2)\n    return a + b\nfn apply(f, x)\n    return f(x)\n? apply(g, 1)\n",
    );
    let (ok, out, err) = azroc(&["check", &admitted]);
    assert!(ok, "`check` admits the file: {err}");
    assert!(out.contains("OK"), "{out}");
    let (ok, out, _) = azroc(&["verify", &admitted]);
    assert!(ok, "`verify` admits the file: {out}");
    assert!(out.contains("no verification obligation"), "{out}");

    let refused = write(
        &dir,
        "refused.az",
        "fn g(a, b = 2)\n    return a + b\nfn apply(f, x)\n    return f(x, b = 5)\n? apply(g, 1)\n",
    );
    // The file as a diagnostic names it: under the root of the program.
    let named = Path::new(&refused)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    // The diagnostics take the form of the discovery: the file, the
    // position, the construct, then the note that names the function.
    let diagnostic =
        format!("{named}:4:12: error: a call with keyword arguments\n  in the function `apply`\n");
    // The body of `apply` is refused, so its result stays open: the report
    // names the call at the top level on a second diagnostic.
    let second = format!(
        "{named}:5:3: error: the result of `apply`, which no `return` of the file states\n  in \
         the top level of the file\n"
    );
    let (ok, out, err) = azroc(&["check", &refused]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert_eq!(out, format!("{diagnostic}{second}"), "{out}");
    assert!(
        err.starts_with(&format!(
            "error: {named}: 2 constructs outside the subset the native compiler builds; no \
             artifact is permitted\n"
        )),
        "{err}"
    );
    let (ok, out, _) = azroc(&["verify", &refused]);
    assert!(!ok, "`verify` exits 1: {out}");
    // The two diagnostics, then FAIL.
    assert_eq!(out, format!("{diagnostic}{second}FAIL\n"), "{out}");
    let _ = fs::remove_dir_all(&dir);
}

/// An ordinary file whose function loops over a parameter without an
/// annotation (AZ-0188, the decision (550)): the translation refuses the loop
/// by a text that names the parameter, its integer kind and the annotation
/// that translates; the call that passes a string decides nothing (D0025).
/// `check` and `verify` give the file the same static answer, and `run` the
/// same refusal, without LLVM.
const FOR_NAME: &str = "fn f(s)\n    for c in s\n        ? c\nf(\"abc\")\n";

/// What the translation names the loop over the parameter `s`.
const FOR_NAME_CONSTRUCT: &str = "a `for` loop over `s`, a parameter without an annotation, which is an integer: annotate it `s: str` to loop over its characters, or `s: list` to loop over its elements";

#[test]
fn a_loop_over_a_parameter_without_an_annotation_is_refused_by_name_by_the_three_commands() {
    let dir = temp_dir("for-name");
    let file = write(&dir, "for_name.az", FOR_NAME);
    // The file as a diagnostic names it: under the root of the program.
    let named = std::path::Path::new(&file)
        .file_name()
        .unwrap()
        .display()
        .to_string();
    let line = line_number(FOR_NAME, "for c in s");
    // The loop is indented by four spaces on its own line of the file.
    let column = 5;
    // The diagnostics take the form of the discovery: the file, the
    // position, the construct, then the note that names the function.
    let diagnostic =
        format!("{named}:{line}:{column}: error: {FOR_NAME_CONSTRUCT}\n  in the function `f`\n");
    // The string argument of a parameter the signature types `int`: refused
    // on its own, as the call decides nothing, at the top level of the file.
    let argument = format!(
        "{named}:{}:3: error: argument 1 of `f`, a str for a parameter of type int: expected int, \
         got str\n  in the top level of the file\n",
        line + 2
    );
    // The refusal of `run`: a summary of the two diagnostics above it, ended
    // by what the command refuses.
    let refused =
        format!("error: {named}: 2 constructs outside the subset the native compiler builds");

    let (ok, out, err) = azroc(&["check", &file]);
    assert!(!ok, "`check` exits 1: {out}{err}");
    assert!(
        out.contains(&diagnostic) && out.contains(&argument),
        "the two diagnostics: {out}"
    );
    assert!(
        err.starts_with(&format!("{refused}; no artifact is permitted\n")),
        "`check` refuses as `run` does: {err}"
    );
    assert!(
        err.contains("remove the construct, then rerun the command"),
        "{err}"
    );

    let (ok, out, err) = azroc(&["verify", &file]);
    assert!(!ok, "`verify` exits 1: {out}{err}");
    assert!(
        out.contains(&diagnostic) && out.contains(&argument) && out.trim_end().ends_with("FAIL"),
        "the two diagnostics, then FAIL: {out}"
    );
    assert!(err.is_empty(), "{err}");

    // With LLVM in the binary, `run` names the same constructs at the same
    // positions, and nothing runs.
    if NATIVE {
        let (ok, out, err) = azroc(&["run", &file]);
        assert!(!ok, "`run` exits 1: {out}{err}");
        assert!(out.is_empty(), "the program is not executed: {out}");
        assert!(
            err.contains(&diagnostic)
                && err.contains(&argument)
                && err.contains(&format!("{refused}; the file is not executed\n")),
            "{err}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

/// A parameter of the fragment may be assigned in the body of a function of
/// a verified file, by a plain and by an augmented assignment of an integer
/// expression (AZ-0198; the decision (555)): `check` and `verify` answer the
/// same, the file admitted and the clause that speaks of the assigned value
/// proved. The test pins the behaviour as it stands.
#[test]
fn a_parameter_assigned_in_the_body_of_a_function_of_a_verified_file_is_admitted_by_both_commands()
{
    let dir = temp_dir("parameter-assignment");
    for (name, assignment) in [("plain", "x = x + 1"), ("augmented", "x += 1")] {
        let file = write(
            &dir,
            &format!("{name}.az"),
            &format!(
                "@verify contracts\n\nfn f(x)\n    requires x < 1000\n    ensures result == x\n    \
                 {assignment}\n    return x\n\n? f(1)\n"
            ),
        );
        let (ok, out, err) = azroc(&["check", &file]);
        assert!(ok, "`check` of {name} exits 0: {err}");
        assert!(out.contains("OK"), "{name}: {out}");
        let (ok, out, _) = azroc(&["verify", &file]);
        assert!(ok, "`verify` of {name} exits 0: {out}");
        assert!(
            out.trim_end().ends_with("PASS"),
            "then PASS for {name}: {out}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

/// A verified file whose `ensures` clause is violated after the parameter is
/// assigned in the body: the clause speaks of the value before the assignment.
const FALSE_AFTER_ASSIGNMENT: &str = "fn f(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x = x + 1\n    return x\n\n? f(1)\n";
/// A verified file whose `requires` clause is violated at a call: `pos`
/// requires `y > 0` and calls `neg`, which requires `x < 0`, with `y`.
const FALSE_AT_THE_CALL: &str = "fn neg(x: int) -> int\n    requires x < 0\n    0 - x\n\nfn pos(y: int) -> int\n    requires y > 0\n    neg(y)\n\n? pos(3)\n";
/// The callee of the call above, called at the top level of the file, which
/// has no parameter.
const FALSE_AT_THE_TOP_LEVEL: &str =
    "fn neg(x: int) -> int\n    requires x < 0\n    0 - x\n\n? neg(3)\n";

/// The line of the report of `command` on `file` that carries the violation:
/// the one line of the report with a VIOLATION.
fn violation_line(command: &str, file: &str) -> String {
    let (ok, out, err) = azroc(&[command, file]);
    assert!(!ok, "`{command}` exits 1: {out}{err}");
    let text = format!("{out}{err}");
    text.lines()
        .find(|line| line.contains("VIOLATION"))
        .unwrap_or_else(|| panic!("the report of the violation of `{command}`: {text}"))
        .to_owned()
}

/// AZ-0202: a violated clause is reported on a representative path of the
/// analysis, said as such. The parameter is named as the program writes it,
/// with its index, and the number is said to be an arbitrary value the
/// search chose to reach the path: never a value of the program (here the
/// program calls `f(1)`, and `-8` is no value of it). `verify`, `check` and
/// `run` answer the same.
#[test]
fn a_violated_clause_is_reported_on_a_representative_path_of_the_analysis_by_every_command() {
    let dir = temp_dir("representative-path");
    let source = format!("{DIRECTIVE}{FALSE_AFTER_ASSIGNMENT}");
    let file = write(&dir, "false.az", &source);
    let expected = format!(
        "{}:5 f: contracts: VIOLATION AZ-V-CONTRACT: the ensures clause does not hold on a \
         normal return on a representative path of the analysis (the parameter `x` (index 0) at \
         the arbitrary value -8, chosen by the analysis to reach the path, not a value of the \
         program) (certificates checked by the kernel: ",
        line_number(&source, "ensures result")
    );
    for command in ["verify", "check", "run"] {
        let line = violation_line(command, &file);
        assert!(line.starts_with(&expected), "`{command}`: {line}");
        assert!(line.ends_with(')'), "`{command}`: {line}");
        for old_form in ["on the path with", "param 0"] {
            assert!(
                !line.contains(old_form),
                "`{command}`: {old_form:?} names a value a reader takes for the program's: {line}"
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// AZ-0202 at a call: the path is the path of the caller, and the parameter
/// named is the caller's (`y` of `pos`), at an arbitrary value the search
/// chose under its `requires` clause; at the top level, which has no
/// parameter, the message says that the path is taken whatever the values of
/// the program. `verify` and `check` answer the same.
#[test]
fn a_violated_requires_clause_at_a_call_is_reported_on_a_representative_path_of_the_analysis() {
    let dir = temp_dir("representative-path-at-a-call");
    for (name, body, call, column, function, path) in [
        (
            "at-a-call",
            FALSE_AT_THE_CALL,
            "neg(y)",
            5,
            "pos",
            "a representative path of the analysis (the parameter `y` (index 0) at the \
             arbitrary value 1, chosen by the analysis to reach the path, not a value of the \
             program)",
        ),
        (
            "at-the-top-level",
            FALSE_AT_THE_TOP_LEVEL,
            "neg(3)",
            3,
            "module",
            "a representative path of the analysis (without a parameter: whatever the values \
             of the program, the path is taken)",
        ),
    ] {
        let source = format!("{DIRECTIVE}{body}");
        let file = write(&dir, &format!("{name}.az"), &source);
        let expected = format!(
            "{}:{column} {function}: contracts: VIOLATION AZ-V-CONTRACT: the requires clause of \
             the callee does not hold at the call on {path} (certificates checked by the kernel: ",
            line_number(&source, call)
        );
        for command in ["verify", "check"] {
            let line = violation_line(command, &file);
            assert!(line.starts_with(&expected), "`{command}` of {name}: {line}");
            assert!(line.ends_with(')'), "`{command}` of {name}: {line}");
            assert!(
                !line.contains("on the path with") && !line.contains("param 0"),
                "`{command}` of {name}: {line}"
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// The line of the report of `command` on `file` that carries the `int`
/// finding of `f`, in the output or in the error stream.
fn int_line_of(command: &str, file: &str) -> String {
    let (ok, out, err) = azroc(&[command, file]);
    assert!(!ok, "`{command}` exits 1: {out}{err}");
    let text = format!("{out}{err}");
    text.lines()
        .find(|line| line.contains(" f: int: "))
        .unwrap_or_else(|| panic!("the int finding of `{command}`: {text}"))
        .to_owned()
}

/// AZ-0207: under `@verify int`, a sum that overflows under the `requires`
/// of its function and a division by zero are violations on a
/// representative path of the analysis. `verify`, `check`, `run` and `build`
/// answer without LLVM: the first two with the report, the last two with
/// the report and their refusal, since the gate comes before the native
/// entry.
#[test]
fn the_int_profile_reports_its_faults_by_every_command() {
    let dir = temp_dir("int-profile");
    for (name, clause, body, position, code, what, value) in [
        (
            "overflow",
            "    requires x > 0\n",
            "x + 9223372036854775807",
            "5:5",
            "AZ-V-INT-OVERFLOW",
            "integer overflow",
            "1",
        ),
        (
            "division",
            "",
            "x // 0",
            "4:5",
            "AZ-V-DIV-ZERO",
            "division by zero",
            "-8",
        ),
    ] {
        let file = write(
            &dir,
            &format!("{name}.az"),
            &format!("@verify int\n\nfn f(x: int) -> int\n{clause}    {body}\n\n? f(1)\n"),
        );
        let expected = format!(
            "{position} f: int: VIOLATION {code}: {what}: a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value {value}, chosen by the analysis to reach the path, not a value of the program) reaches the instruction; certificate "
        );
        for command in ["verify", "check", "run", "build"] {
            let line = int_line_of(command, &file);
            assert!(line.starts_with(&expected), "`{command}` of {name}: {line}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// The three messages of the translation on a contract clause without the
/// directive, in a function of the file, in a method of a class and in a
/// nested function, end with their code in brackets: the diagnostic takes
/// the form of the discovery, `error[E-VFY-DIRECTIVE]:`, and the code stays
/// out of the text. `run`, `check` and `verify` report the clause before the
/// translation, so the diagnostics are read through the library, as `build`
/// meets them.
#[test]
fn the_three_messages_of_a_clause_without_the_directive_carry_their_code_in_brackets() {
    let sources = [
        "fn inc(x: int) -> int\n    requires x > 0\n    x\n\n? inc(1)\n",
        "class Box:\n    fn get(self) -> int\n        requires true\n        1\n\n? Box().get()\n",
        "fn outer(x)\n    fn inner(y)\n        ensures result > 0\n        return y\n    return inner(x)\n\nouter(1)\n",
    ];
    for source in sources {
        let dir = temp_dir("directive-translation");
        let file = write(&dir, "clause.az", source);
        let module = azro_parser::parse(source).expect("the file parses");
        let Ok(error) = (match azro_cli::native::translate(Path::new(&file), &module, source, None)
        {
            Err(error) => Ok(error),
            Ok(_) => Err(source),
        }) else {
            panic!("the translation admits a clause without the directive: {source:?}")
        };
        let azro_verify_pipeline::TranslateError::Outside(diagnostics) = error else {
            panic!("a construct outside the subset, not an ownership refusal");
        };
        let lines = azro_cli::native::translation_lines(Path::new(&file), &diagnostics);
        let first = lines
            .iter()
            .find(|line| line.contains("a contract clause without the directive"))
            .unwrap_or_else(|| panic!("the diagnostic of the clause: {lines:?}"));
        assert!(
            first.ends_with(
                ": error[E-VFY-DIRECTIVE]: a contract clause without the directive `@verify`"
            ),
            "{source:?}: {first}"
        );
        assert!(
            !lines.iter().any(|line| line.contains("the error E-")),
            "{source:?}: {lines:?}"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
