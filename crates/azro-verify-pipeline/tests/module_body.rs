//! The module body of a verified file is verified like a function (AZ-0152,
//! the gap F-2 of BACKEND-63; the condition C6 of VERIFY-39; the decision
//! (224) of the Director). The statements of the top level of a file form the
//! function `@module`: no parameter, no clause of its own. In a verified file
//! every call of the module body is a call site, and the `requires` clauses of
//! its callee are obligations there as in any function. A construct of the top
//! level outside the verified fragment makes the file fail closed: the gate
//! refuses it with one diagnostic on the module body, and the native entry
//! then refuses the file with the single refusal of the gate (decision (228)).

use azro_analysis::edition::Edition;
use azro_analysis::vocabulary::{Finding, Outcome, Property};
use azro_verify_pipeline::{FileReport, MODULE_BODY, translate_module, verify_module};

/// The directive of the verified files of these tests.
const DIRECTIVE: &str = "@verify contracts\n\n";

/// The callee of the brief: its `requires` clause refuses an argument of
/// 1000 or more.
const SMALL: &str = "fn small(x: int) -> int:\n    requires x < 1000\n    x\n\n";

/// The module body as a finding names it: the name of the function of the
/// Typed IR, with its sigil.
fn module_body() -> String {
    format!("@{MODULE_BODY}")
}

fn report_of(source: &str) -> FileReport {
    let module = azro_parser::parse(source).expect("the source parses");
    verify_module(&module, &Edition::default(), source)
}

fn lines(report: &FileReport) -> String {
    report.describe().join("\n")
}

/// The findings of the `contracts` property of `function` at the line
/// `line` of the file.
fn contracts_at<'a>(report: &'a FileReport, function: &str, line: u32) -> Vec<&'a Finding> {
    report
        .findings()
        .iter()
        .filter(|finding| {
            finding.function == format!("@{function}")
                && finding.property == Property::Contracts
                && finding.position.map(|loc| loc.line) == Some(line)
        })
        .collect()
}

fn line_of(finding: &Finding) -> Option<u32> {
    finding.position.map(|loc| loc.line)
}

#[test]
fn a_call_at_the_top_level_is_refused_when_its_argument_breaks_the_requires() {
    // The file of the brief: `small(2000)` breaks `x < 1000`, at the top
    // level of the file.
    let source = format!("{DIRECTIVE}{SMALL}? small(2000)\n");
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(
        failed.len(),
        1,
        "one refused obligation, the call at the top level: {}",
        lines(&report)
    );
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(line_of(&failed[0]), Some(7), "{}", lines(&report));
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "the requires clause of the callee is violated at the call: {}",
            lines(&report)
        );
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(
        diagnostic
            .message
            .contains("the requires clause of the callee does not hold at the call"),
        "{}",
        diagnostic.message
    );
    // Nothing is outside the fragment: the refusal is the obligation alone.
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(!report.artifact_permitted, "{}", lines(&report));

    // Under `all` the obligation is the same, in the module body.
    let source = source.replace(DIRECTIVE, "@verify all\n\n");
    let report = report_of(&source);
    let refused: Vec<&Finding> = report
        .failed()
        .iter()
        .filter(|finding| finding.function == module_body())
        .collect();
    assert_eq!(refused.len(), 1, "{}", lines(&report));
    assert_eq!(refused[0].property, Property::Contracts);
    assert!(matches!(refused[0].outcome, Outcome::Violation { .. }));
    assert!(!report.artifact_permitted, "{}", lines(&report));
}

#[test]
fn a_call_at_the_top_level_whose_argument_satisfies_the_requires_is_admitted() {
    // The same file with `small(3)`: the argument satisfies `x < 1000`.
    let source = format!("{DIRECTIVE}{SMALL}? small(3)\n");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    // The call is a call site of the module body: its obligation is PROVEN.
    let call = contracts_at(&report, MODULE_BODY, 7);
    assert_eq!(call.len(), 1, "{}", lines(&report));
    assert!(
        matches!(call[0].outcome, Outcome::Proven { .. }),
        "{}",
        lines(&report)
    );
}

#[test]
fn the_same_call_inside_a_function_is_still_refused_at_the_call() {
    // The call that breaks the `requires` is inside `caller`: the refusal
    // is there, at the call, and the top level adds none (`caller` carries
    // no `requires` clause).
    let source = format!("{DIRECTIVE}{SMALL}fn caller() -> int:\n    small(2000)\n\n? caller()\n");
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", lines(&report));
    assert_eq!(failed[0].function, "@caller", "{}", lines(&report));
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(line_of(&failed[0]), Some(8), "{}", lines(&report));
    assert!(
        matches!(failed[0].outcome, Outcome::Violation { .. }),
        "{}",
        lines(&report)
    );
    assert!(
        failed
            .iter()
            .all(|finding| finding.function != module_body()),
        "{}",
        lines(&report)
    );
    assert!(!report.artifact_permitted, "{}", lines(&report));
}

#[test]
fn a_construct_outside_the_fragment_at_the_top_level_is_refused_by_the_gate() {
    // An import and a class: the gate does not know them. The module body
    // is a stub, its obligations stay UNKNOWN and the file is refused.
    for (construct, top) in [
        ("import", "import math\n\n"),
        ("class", "class Point:\n    pass\n\n"),
    ] {
        let source = format!("{DIRECTIVE}{top}{SMALL}? small(3)\n");
        let report = report_of(&source);
        assert!(
            !report.artifact_permitted,
            "{construct}: {}",
            lines(&report)
        );
        assert_eq!(
            report.diagnostics.len(),
            1,
            "{construct}: one diagnostic, on the module body: {:?}",
            report.diagnostics
        );
        let diagnostic = &report.diagnostics[0];
        assert_eq!(diagnostic.function, MODULE_BODY, "{construct}");
        assert_eq!(diagnostic.line, 3, "{construct}");
        assert!(
            diagnostic.message.contains(construct),
            "{construct}: {}",
            diagnostic.message
        );
        let refused: Vec<&Finding> = report
            .failed()
            .iter()
            .filter(|finding| finding.function == module_body())
            .collect();
        assert!(!refused.is_empty(), "{construct}: {}", lines(&report));
        assert!(
            refused
                .iter()
                .all(|finding| matches!(finding.outcome, Outcome::Unknown { .. })),
            "{construct}: the obligations of the stub stay UNKNOWN: {}",
            lines(&report)
        );

        // The native entry: the gate refuses the file before any translation,
        // with its single refusal, on the module body at 1:1 (decision (228)).
        let module = azro_parser::parse(&source).expect("the source parses");
        let diagnostics =
            translate_module(&module, "program", &source).expect_err("the gate refuses the file");
        assert_eq!(diagnostics.len(), 1, "{construct}: {diagnostics:?}");
        assert_eq!(diagnostics[0].function, MODULE_BODY, "{construct}");
        assert_eq!(
            (diagnostics[0].line, diagnostics[0].column),
            (1, 1),
            "{construct}"
        );
        assert!(
            diagnostics[0]
                .message
                .contains("a verified file the verification refuses"),
            "{construct}: {}",
            diagnostics[0].message
        );
    }
}

#[test]
fn a_verified_file_whose_top_level_is_empty_is_admitted_with_its_module_body() {
    // A file of functions only: the module body is empty, and under `all`
    // it receives the findings of a function whose body holds nothing.
    let source = format!("@verify all\n\n{SMALL}");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    let body: Vec<&Finding> = report
        .findings()
        .iter()
        .filter(|finding| finding.function == module_body())
        .collect();
    for property in [
        Property::Memory,
        Property::Init,
        Property::Bounds,
        Property::Unsafe,
    ] {
        assert!(
            body.iter().any(|finding| finding.property == property),
            "the module body has a finding of `{}`: {}",
            property.name(),
            lines(&report)
        );
    }
    assert!(
        body.iter().all(|finding| matches!(
            finding.outcome,
            Outcome::Proven { .. } | Outcome::NotApplicable { .. }
        )),
        "{}",
        lines(&report)
    );
}
