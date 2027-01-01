//! The contract of [`translate_admitted`], the entry of a command that ran
//! the gate itself and holds the report of the file (AZ-0145): the gate does
//! not run there, and the report decides. Two checks, one negative test each:
//! a verified file is admitted by the report of a verified file alone, and an
//! ordinary file is translated as it is, whatever the report. The tests read
//! [`gate_runs`], the counter of the runs of the gate in this process: the
//! tests of a binary run in parallel, so each test holds the lock of this file
//! ([`gate_lock`]) for its whole run. Every test runs without LLVM: the
//! translation ends at the Typed IR.

use std::sync::{Mutex, MutexGuard};

use azro_analysis::Edition;
use azro_ast::Module;
use azro_verify_pipeline::{
    FileReport, MODULE_BODY, gate_runs, translate_admitted, translate_module, verify_module,
};

/// The directive of the verified sources of this file.
const DIRECTIVE: &str = "@verify contracts\n\n";

/// A contract that holds; the program prints `2`.
const HOLDS: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\n? inc(1)\n";
/// The same contract, and it does not hold: the gate refuses the file.
const FALSE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n\n? inc(1)\n";
/// An ordinary file.
const ORDINARY: &str = "fn divide(a: int, b: int) -> int\n    a / b\n\n? divide(7, 2)\n";

fn parse(source: &str) -> Module {
    azro_parser::parse(source).expect("the source parses")
}

/// The report of the gate on `source`, as the command that ran the gate holds
/// it.
fn report(source: &str) -> FileReport {
    let module = parse(source);
    verify_module(&module, &Edition::open_default(), source)
}

/// The lock of the tests of this file: [`gate_runs`] counts the runs of the
/// gate of the whole process, so two tests that read it at once, or a test
/// that reads it beside a test that runs the gate, would read each other's
/// work. The tests the lock covers take it for their whole run.
static GATE: Mutex<()> = Mutex::new(());

/// Holds [`GATE`] for the test that calls it.
fn gate_lock() -> MutexGuard<'static, ()> {
    GATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The first check of the contract: only the report of a verified file admits
/// a verified file. A verified file handed the report of a file that is not
/// one is refused with one diagnostic, in the module body at 1:1, naming the
/// report it lacks; nothing is translated and nothing is erased, since a
/// diagnostic of the gate did not decide this file. The report handed is one
/// that permits an artifact and holds no diagnostic, so that nothing in it
/// refuses: the refusal can come from the check alone.
#[test]
fn a_verified_file_handed_the_report_of_a_file_that_is_not_one_is_refused() {
    let _guard = gate_lock();
    let source = format!("{DIRECTIVE}{HOLDS}");
    let module = parse(&source);
    assert!(module.verification().is_verified, "a verified file");
    let ordinary_report = report(ORDINARY);
    assert!(
        !ordinary_report.is_verified()
            && ordinary_report.artifact_permitted
            && ordinary_report.diagnostics.is_empty(),
        "the report of an ordinary file permits an artifact: {:?}",
        ordinary_report.describe()
    );

    let before = gate_runs();
    let diagnostics = translate_admitted(&module, "program", &source, &ordinary_report)
        .expect_err("the report of a file that is not a verified file admits no verified file");
    assert_eq!(gate_runs(), before, "the gate does not run");

    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.function, MODULE_BODY, "{diagnostics:?}");
    assert_eq!(diagnostic.position(), "1:1", "{diagnostics:?}");
    assert!(
        diagnostic
            .message
            .contains("without the report of its verification"),
        "the diagnostic names the report the file lacks: {diagnostics:?}"
    );
    assert!(
        diagnostic.message.starts_with("a verified file without"),
        "the refusal is not the one of a gate that decided this file: {diagnostics:?}"
    );
}

/// The second check of the contract: an ordinary file is translated as it is,
/// whatever the report. Handed its own report, the report of a verified file
/// the gate refuses (a report that refuses a verified file), or the report of
/// a verified file the gate admits, an ordinary file gives the Typed IR of
/// [`translate_module`], positions included: no report refuses it, none has
/// it erased, and no gate runs for it.
#[test]
fn an_ordinary_file_is_translated_as_it_is_whatever_the_report() {
    let _guard = gate_lock();
    let ordinary = parse(ORDINARY);
    assert!(!ordinary.verification().is_verified, "an ordinary file");
    let expected =
        translate_module(&ordinary, "program", ORDINARY).expect("an ordinary file translates");

    let own = report(ORDINARY);
    assert!(!own.is_verified(), "the report of an ordinary file");
    let refused_source = format!("{DIRECTIVE}{FALSE}");
    let refused = report(&refused_source);
    assert!(
        refused.is_verified() && !(refused.artifact_permitted && refused.diagnostics.is_empty()),
        "the report of a verified file the gate refuses: {:?}",
        refused.describe()
    );
    let admitted_source = format!("{DIRECTIVE}{HOLDS}");
    let admitted = report(&admitted_source);
    assert!(
        admitted.is_verified() && admitted.artifact_permitted && admitted.diagnostics.is_empty(),
        "the report of a verified file the gate admits: {:?}",
        admitted.describe()
    );

    let before = gate_runs();
    for (why, report) in [
        ("its own report", &own),
        ("the report of a verified file the gate refuses", &refused),
        ("the report of a verified file the gate admits", &admitted),
    ] {
        assert_eq!(
            translate_admitted(&ordinary, "program", ORDINARY, report)
                .expect("an ordinary file is translated, whatever the report"),
            expected,
            "handed {why}: the Typed IR of `translate_module`, positions included"
        );
    }
    assert_eq!(gate_runs(), before, "no gate runs for an ordinary file");
}
