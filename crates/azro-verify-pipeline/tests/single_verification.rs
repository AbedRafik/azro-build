//! A verified file goes through the gate once on the native route (decisions
//! D0019 and D0022). A command that ran [`verify_module`] for the report of
//! the user hands that report to [`translate_admitted`], which decides on the
//! report and runs no gate: [`gate_runs`] counts the runs of the gate in this
//! process. The counter is shared by the tests of a binary, which run in
//! parallel: this file holds one test, and that test holds the lock of the
//! file ([`gate_lock`]) for its whole run; a test of this file that runs the
//! gate or reads the counter takes the same lock. Every test runs without
//! LLVM: the translation ends at the Typed IR.

use std::sync::{Mutex, MutexGuard};

use azro_analysis::Edition;
use azro_ast::Module;
use azro_verify_pipeline::{
    MODULE_BODY, TranslationDiagnostic, gate_runs, translate_admitted, translate_module,
    verify_module,
};

/// The directive of the verified sources of this test.
const DIRECTIVE: &str = "@verify contracts\n\n";

/// A contract that holds; the program prints `2`.
const HOLDS: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\n? inc(1)\n";
/// The same contract, and it does not hold.
const FALSE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n\n? inc(1)\n";
/// A contract that stays UNKNOWN at the call sites of `twice`.
const UNKNOWN: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn twice(y: int) -> int\n    inc(y) + inc(y)\n\n? twice(1)\n";
/// A function that holds and a function outside the verified fragment: the
/// `while` loop.
const OUTSIDE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn total(n: int) -> int\n    let s = 0\n    while n > 0:\n        s = s + n\n        n = n - 1\n    s\n\n? inc(1)\n";
/// An ordinary file.
const ORDINARY: &str = "fn divide(a: int, b: int) -> int\n    a / b\n\n? divide(7, 2)\n";

fn parse(source: &str) -> Module {
    azro_parser::parse(source).expect("the source parses")
}

/// The lock of the tests of this file that run the gate or read its counter:
/// [`gate_runs`] counts the runs of the gate of the whole process, so two
/// tests that read it at once, or a test that reads it beside a test that
/// runs the gate, would read each other's work. The tests the lock covers
/// take it for their whole run.
static GATE: Mutex<()> = Mutex::new(());

/// Holds [`GATE`] for the test that calls it.
fn gate_lock() -> MutexGuard<'static, ()> {
    GATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The refusal of the gate at the native entry: one diagnostic, in the module
/// body at 1:1, naming the verification.
fn assert_refused_by_the_gate(diagnostics: Vec<TranslationDiagnostic>, why: &str) {
    assert_eq!(diagnostics.len(), 1, "{why}: {diagnostics:?}");
    assert_eq!(diagnostics[0].function, MODULE_BODY, "{why}");
    assert_eq!(diagnostics[0].position(), "1:1", "{why}");
    assert!(
        diagnostics[0]
            .message
            .starts_with("a verified file the verification refuses"),
        "{why}: {:?}",
        diagnostics[0].message
    );
}

#[test]
fn a_verified_file_goes_through_the_gate_once_on_the_native_route() {
    let _guard = gate_lock();
    // An admitted file. The gate of the command runs once and gives the
    // report of the user; the translation with that report runs no gate and
    // gives the translation of the native entry, which needed its own gate.
    let source = format!("{DIRECTIVE}{HOLDS}");
    let module = parse(&source);
    assert!(module.verification().is_verified, "a verified file");
    let before = gate_runs();
    let report = verify_module(&module, &Edition::open_default(), &source);
    assert_eq!(gate_runs(), before + 1, "the gate of the command ran once");
    assert!(
        report.artifact_permitted && report.diagnostics.is_empty(),
        "the gate admits the file: {:?}",
        report.describe()
    );
    let admitted = translate_admitted(&module, "program", &source, &report).expect("admitted");
    assert_eq!(
        gate_runs(),
        before + 1,
        "the translation with the report runs no gate"
    );
    assert_eq!(
        admitted,
        translate_module(&module, "program", &source).expect("the native entry translates it"),
        "the same Typed IR, positions included"
    );
    assert_eq!(gate_runs(), before + 2, "`translate_module` ran its gate");

    // A file the gate refuses: the report refuses it, the translation with
    // the report refuses it with the diagnostic of the gate, and no gate
    // runs. The report names the finding, as the user reads it.
    for (why, body, finding) in [
        ("a false contract", FALSE, "VIOLATION"),
        ("an unknown contract", UNKNOWN, "UNKNOWN"),
        (
            "a construct outside the verified fragment",
            OUTSIDE,
            "translation",
        ),
    ] {
        let source = format!("{DIRECTIVE}{body}");
        let module = parse(&source);
        let report = verify_module(&module, &Edition::open_default(), &source);
        assert!(
            !report.artifact_permitted || !report.diagnostics.is_empty(),
            "{why}: the gate refuses the file"
        );
        assert!(
            report.describe().iter().any(|line| line.contains(finding)),
            "{why}: the report names the finding: {:?}",
            report.describe()
        );
        let before = gate_runs();
        let diagnostics = translate_admitted(&module, "program", &source, &report)
            .expect_err("a refused file is not translated");
        assert_refused_by_the_gate(diagnostics, why);
        assert_eq!(gate_runs(), before, "{why}: no gate ran");
        let diagnostics = translate_module(&module, "program", &source)
            .expect_err("a refused file is not translated");
        assert_refused_by_the_gate(diagnostics, why);
    }

    // A verified file handed the report of a file that is not a verified
    // file: refused, nothing is erased, and no gate runs.
    let source = format!("{DIRECTIVE}{HOLDS}");
    let module = parse(&source);
    let ordinary = parse(ORDINARY);
    let ordinary_report = verify_module(&ordinary, &Edition::open_default(), ORDINARY);
    assert!(
        !ordinary_report.is_verified() && ordinary_report.artifact_permitted,
        "the report of an ordinary file"
    );
    let before = gate_runs();
    let diagnostics = translate_admitted(&module, "program", &source, &ordinary_report)
        .expect_err("the report of another file refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].position(), "1:1", "{diagnostics:?}");
    assert!(
        diagnostics[0]
            .message
            .contains("without the report of its verification"),
        "{diagnostics:?}"
    );
    assert_eq!(gate_runs(), before, "no gate ran");

    // An ordinary file: translated as it is, with or without a report, and
    // no gate runs for it.
    let before = gate_runs();
    let translated = translate_module(&ordinary, "program", ORDINARY).expect("ordinary");
    assert_eq!(
        translate_admitted(&ordinary, "program", ORDINARY, &ordinary_report)
            .expect("an ordinary file is translated as it is"),
        translated
    );
    assert_eq!(gate_runs(), before, "no gate ran for an ordinary file");
}
