//! AZ-0198: a parameter of the verified fragment may be assigned in the body,
//! by a simple or an augmented assignment of an integer expression (the
//! decision (555)): the gate admits it, and the analysis reads the value the
//! parameter has at each return. A `let` that shadows the parameter is
//! outside the fragment, and a value that is no integer expression is
//! refused. This test PINS the rule as the gate honours it: it was green when
//! it was written and no line of the compiler moved with it.

use azro_analysis::Edition;
use azro_verify_pipeline::{FileReport, verify_module as gate};

/// A verified file whose function `f(x)` assigns its parameter: `requires x
/// < 1000`, the `ensures` clause `clause`, the assignment `assignment`,
/// then `return x`. The report of the gate on it.
fn verified(clause: &str, assignment: &str) -> FileReport {
    let source = format!(
        "@verify contracts\n\nfn f(x)\n    requires x < 1000\n    {clause}\n    {assignment}\n    \
         return x\n\n? f(1)\n"
    );
    let module = azro_parser::parse(&source).expect("the source parses");
    gate(&module, &Edition::open_default(), &source)
}

/// The line of the report for the `ensures` clause of `f`, at its position:
/// the outcome as the report spells it.
fn ensures_line(report: &FileReport) -> String {
    report
        .describe()
        .into_iter()
        .find(|line| line.starts_with("5:5 f: contracts: "))
        .unwrap_or_else(|| panic!("the finding of the clause: {:?}", report.describe()))
}

#[test]
fn a_parameter_is_assigned_in_the_body_and_the_clause_reads_the_value_at_the_return() {
    // A plain assignment and an augmented one, of an integer expression:
    // admitted, and the clause that speaks of the assigned value is proved.
    for (clause, assignment) in [
        ("ensures result == x", "x = x + 1"),
        ("ensures result == old(x) + 1", "x += 1"),
    ] {
        let report = verified(clause, assignment);
        assert!(
            report.diagnostics.is_empty(),
            "{assignment:?}: {:?}",
            report.diagnostics
        );
        assert!(
            report.artifact_permitted,
            "{assignment:?}: {}",
            report.describe().join("\n")
        );
        let line = ensures_line(&report);
        assert!(line.contains("PROVEN"), "{assignment:?}: {line}");
    }

    // The assignment is read, never ignored: a clause that speaks of the
    // value before the assignment is violated.
    let report = verified("ensures result == x + 1", "x = x + 1");
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.artifact_permitted);
    let line = ensures_line(&report);
    assert!(line.contains("VIOLATION"), "{line}");

    // The rule as the reference states it: a `let` that shadows the
    // parameter is outside the fragment, and the value is an integer
    // expression.
    for (assignment, construct) in [
        ("let x = x + 1", "a `let` that shadows the parameter `x`"),
        ("x = \"a\"", "a string"),
    ] {
        let report = verified("ensures result == x", assignment);
        assert_eq!(report.diagnostics[0].message, construct, "{assignment:?}");
        assert!(!report.artifact_permitted, "{assignment:?}");
    }
}
