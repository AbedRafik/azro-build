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
    // An import of a module the native path does not know (AZ-0121: the
    // import of `math` is a statement without an effect for the gate), and
    // a class: the gate does not know them. The module body
    // is a stub, its obligations stay UNKNOWN and the file is refused.
    for (construct, top) in [
        ("import", "import json\n\n"),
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

/// AZ-0121: an import statement of the top level binds a name and is a
/// statement without an effect for the gate: a verified file that imports
/// `math` and holds nothing else at its top level is admitted like a file
/// whose module body is empty. A call of an imported name stays outside the
/// fragment of the verification: the gate refuses the file on it.
#[test]
fn an_import_of_a_known_module_is_a_statement_without_an_effect_for_the_gate() {
    let source = format!("{DIRECTIVE}import math as m\nfrom math import sqrt\n\n{SMALL}");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    let source = format!(
        "{DIRECTIVE}import math\n\nfn root(x: int) -> int:\n    math.sqrt(x)\n\n? root(4)\n"
    );
    let report = report_of(&source);
    assert!(!report.artifact_permitted, "{}", lines(&report));
    assert_eq!(report.diagnostics.len(), 1, "{}", lines(&report));
    assert_eq!(report.diagnostics[0].function, "root");
}

/// A user function named `module` (the condition C1 of VERIFY-40): the
/// module body comes after the functions of the file, so a call of
/// `module(...)` at the top level has the user's function as its callee,
/// and its `requires` is an obligation of the module body, as the `requires`
/// of any callee is. A gate that pushed the body first would make the body
/// its own callee, and the clause would be decided by a function that
/// carries none.
#[test]
fn a_user_function_named_module_is_the_callee_of_a_call_at_the_top_level() {
    let callee = "fn module(x: int) -> int:\n    requires x < 1000\n    x\n\n";

    // A breaking argument: one violation on the module body, at the call,
    // and nothing outside the fragment.
    let source = format!("{DIRECTIVE}{callee}? module(2000)\n");
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(
        failed.len(),
        1,
        "one refused obligation, the call of `module` at the top level: {}",
        lines(&report)
    );
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(line_of(&failed[0]), Some(7), "{}", lines(&report));
    assert!(
        matches!(failed[0].outcome, Outcome::Violation { .. }),
        "{}",
        lines(&report)
    );
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(!report.artifact_permitted, "{}", lines(&report));
    // The native entry refuses the file with the single refusal of the gate.
    let module = azro_parser::parse(&source).expect("the source parses");
    let diagnostics =
        translate_module(&module, "program", &source).expect_err("the gate refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].function, MODULE_BODY);
    assert_eq!((diagnostics[0].line, diagnostics[0].column), (1, 1));

    // A satisfying argument: the gate admits the file, the obligation of the
    // call is PROVEN on the module body, and no other is refused.
    let source = format!("{DIRECTIVE}{callee}? module(3)\n");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    let call = contracts_at(&report, MODULE_BODY, 7);
    assert_eq!(call.len(), 1, "{}", lines(&report));
    assert!(
        matches!(call[0].outcome, Outcome::Proven { .. }),
        "{}",
        lines(&report)
    );

    // The native entry refuses the file by the name of the function: the
    // name `module` is that of the module body, before anything is
    // translated; the artifact of the gate is not produced.
    let module = azro_parser::parse(&source).expect("the source parses");
    let diagnostics = translate_module(&module, "program", &source)
        .expect_err("the native entry refuses the name");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].function, MODULE_BODY);
    assert_eq!(
        (diagnostics[0].line, diagnostics[0].column),
        (3, 1),
        "the definition of the function, the first statement of the file",
    );
    assert!(
        diagnostics[0]
            .message
            .contains("a function named `module`, which is the name of the module body"),
        "{}",
        diagnostics[0].message
    );
}

/// A callee defined after the top-level call (the condition C2 of
/// VERIFY-40): every function of the file is a callee wherever it is
/// defined, so the call is checked against its `requires` at its line.
#[test]
fn a_callee_defined_after_the_top_level_call_is_checked_at_the_call() {
    let source = format!("{DIRECTIVE}? small(2000)\n{SMALL}");
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", lines(&report));
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(line_of(&failed[0]), Some(3), "{}", lines(&report));
    assert!(
        matches!(failed[0].outcome, Outcome::Violation { .. }),
        "{}",
        lines(&report)
    );
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(!report.artifact_permitted, "{}", lines(&report));

    // The satisfying argument: admitted by the gate and translated.
    let source = format!("{DIRECTIVE}? small(3)\n{SMALL}");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    let call = contracts_at(&report, MODULE_BODY, 3);
    assert_eq!(call.len(), 1, "{}", lines(&report));
    assert!(
        matches!(call[0].outcome, Outcome::Proven { .. }),
        "{}",
        lines(&report)
    );
    let module = azro_parser::parse(&source).expect("the source parses");
    assert!(
        translate_module(&module, "program", &source).is_ok(),
        "the native entry translates the admitted file"
    );
}

/// A call in a branch of an `if` at the top level (the condition C2 of
/// VERIFY-40): the branch of the module body is a branch of a function, and
/// the call in it is a call site.
#[test]
fn a_call_in_a_branch_of_the_top_level_is_a_call_site() {
    let top = "let c = 1\nif c != 0:\n    ? small({})\n";
    for (argument, outcome) in [("2000", "violation"), ("3", "proven")] {
        let source = format!("{DIRECTIVE}{SMALL}{}", top.replace("{}", argument));
        let report = report_of(&source);
        // Nothing is outside the fragment: the `if` and its assignment are
        // translated.
        assert!(
            report.diagnostics.is_empty(),
            "{outcome}: {}",
            lines(&report)
        );
        let call = contracts_at(&report, MODULE_BODY, 9);
        assert_eq!(call.len(), 1, "{outcome}: {}", lines(&report));
        match outcome {
            "violation" => {
                assert!(
                    matches!(call[0].outcome, Outcome::Violation { .. }),
                    "{}",
                    lines(&report)
                );
                assert_eq!(report.failed().len(), 1, "{}", lines(&report));
                assert!(!report.artifact_permitted, "{}", lines(&report));
            }
            _ => {
                assert!(
                    matches!(call[0].outcome, Outcome::Proven { .. }),
                    "{}",
                    lines(&report)
                );
                assert!(report.failed().is_empty(), "{}", lines(&report));
                assert!(report.artifact_permitted, "{}", lines(&report));
            }
        }
    }
}

/// A non-empty top level under `@verify all` (the condition C2 of
/// VERIFY-40): the module body is verified like a function on every
/// property, and its call is checked against the `requires` of its callee.
#[test]
fn a_non_empty_top_level_under_all_is_verified_like_a_function() {
    // A breaking argument: the contracts of the module body are violated at
    // the call alone; its other properties hold.
    let source = format!("@verify all\n\n{SMALL}? small(2000)\n");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(!report.artifact_permitted, "{}", lines(&report));
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", lines(&report));
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(line_of(&failed[0]), Some(7), "{}", lines(&report));
    assert!(
        matches!(failed[0].outcome, Outcome::Violation { .. }),
        "{}",
        lines(&report)
    );
    for property in [
        Property::Memory,
        Property::Init,
        Property::Bounds,
        Property::Unsafe,
    ] {
        let findings: Vec<&Finding> = report
            .findings()
            .iter()
            .filter(|finding| finding.function == module_body() && finding.property == property)
            .collect();
        assert!(!findings.is_empty(), "{property:?}: {}", lines(&report));
        assert!(
            findings.iter().all(|finding| matches!(
                finding.outcome,
                Outcome::Proven { .. } | Outcome::NotApplicable { .. }
            )),
            "{property:?}: {}",
            lines(&report)
        );
    }

    // A satisfying argument: the file is admitted under `all`, with the six
    // properties of the module body proved or not applicable, and the
    // native entry translates it.
    let source = format!("@verify all\n\n{SMALL}? small(3)\n");
    let report = report_of(&source);
    assert!(report.diagnostics.is_empty(), "{}", lines(&report));
    assert!(report.failed().is_empty(), "{}", lines(&report));
    assert!(report.artifact_permitted, "{}", lines(&report));
    for property in [
        Property::Memory,
        Property::Init,
        Property::Bounds,
        Property::Unsafe,
        Property::Contracts,
    ] {
        let findings: Vec<&Finding> = report
            .findings()
            .iter()
            .filter(|finding| finding.function == module_body() && finding.property == property)
            .collect();
        assert!(!findings.is_empty(), "{property:?}: {}", lines(&report));
        assert!(
            findings.iter().all(|finding| matches!(
                finding.outcome,
                Outcome::Proven { .. } | Outcome::NotApplicable { .. }
            )),
            "{property:?}: {}",
            lines(&report)
        );
    }
    let module = azro_parser::parse(&source).expect("the source parses");
    assert!(
        translate_module(&module, "program", &source).is_ok(),
        "the native entry translates the admitted file"
    );
}

/// A construct of the top level outside the verified fragment is named as a
/// construct of the top level (L13-3, AZ-0152): the gate does not say
/// "inside a function" of a statement that lies at the top level of the file,
/// directly or in a block of one of its statements. For a direct statement of
/// the top level alone, the name is the one the native entry gives the same
/// construct (`translate::describe_top_level`); for a construct in a block of
/// a statement of the top level, the native entry of an ordinary file still
/// names it as inside a function, except an import (AZ-0121), which it names
/// as the gate does. The gate gives its name in its diagnostic and in the
/// finding of the stub of the module body. A construct whose name is the same
/// at the top level keeps it, and a construct inside a function keeps the
/// name of a function body.
#[test]
fn the_gate_names_a_construct_of_the_top_level_as_one_of_the_top_level() {
    // AZ-0121: the import of `math` binds a name and is a statement without
    // an effect for the gate; an import the native path refuses keeps the
    // name of its refusal, with the list of what is known.
    const CLASS: &str = "a class definition";
    const IMPORT_IN_A_BLOCK: &str = "an import inside a block of the top level: an import binds at the top level of the file alone";
    for (construct, top, name, position) in [
        (
            "an import",
            "import json\n",
            "an import: the module `json` is not known to the native path; `math` and `list` are",
            (3, 1),
        ),
        (
            "a from-import",
            "from math import floor\n",
            "an import: `floor` is not a name of the module `math`; `pi` and `sqrt` are",
            (3, 1),
        ),
        (
            "an export of a name that is not a function of the file (AZ-0304)",
            "export nope\n",
            "the export of `nope`, which is not a function of the file: a module exports its \
             functions alone (E-EXPORT-UNKNOWN)",
            (3, 1),
        ),
        ("a class", "class Point:\n    pass\n", CLASS, (3, 1)),
        (
            "an import in a block of the top level",
            "let c = 1\nif c != 0:\n    import math\n",
            IMPORT_IN_A_BLOCK,
            (5, 5),
        ),
        (
            "an import the native path refuses, in a block of the top level",
            "let c = 1\nif c != 0:\n    import json\n",
            "an import: the module `json` is not known to the native path; `math` and `list` are",
            (5, 5),
        ),
        (
            "an import that binds the name of a built-in",
            "import math as print\n",
            "an import: `print` is a name of the built-ins; the native path does not re-bind it",
            (3, 1),
        ),
        (
            "a class in a block of the top level",
            "let c = 1\nif c != 0:\n    class Point:\n        pass\n",
            CLASS,
            (5, 5),
        ),
    ] {
        let source = format!("{DIRECTIVE}{top}\n{SMALL}? small(3)\n");
        let report = report_of(&source);
        // The verdict is that of the decision (228): refused, with one
        // diagnostic of the gate, and the obligations of the stub UNKNOWN.
        assert!(
            !report.artifact_permitted,
            "{construct}: {}",
            lines(&report)
        );
        assert_eq!(
            report.diagnostics.len(),
            1,
            "{construct}: {:?}",
            report.diagnostics
        );
        let diagnostic = &report.diagnostics[0];
        assert_eq!(diagnostic.function, MODULE_BODY, "{construct}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            position,
            "{construct}"
        );
        assert_eq!(diagnostic.message, name, "{construct}");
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
        // The report never places the construct inside a function, and the
        // stub of the module body names it as the gate does.
        assert!(
            !lines(&report).contains("inside a function"),
            "{construct}: {}",
            lines(&report)
        );
        assert!(
            lines(&report).contains(&format!("`@<{name}>`")),
            "{construct}: {}",
            lines(&report)
        );
    }

    // A construct whose name is the same at the top level keeps it: the gate
    // refuses the loop as it did.
    let source = format!("{DIRECTIVE}while 1 < 0:\n    pass\n\n{SMALL}? small(3)\n");
    let report = report_of(&source);
    assert!(!report.artifact_permitted, "{}", lines(&report));
    assert_eq!(report.diagnostics.len(), 1, "{}", lines(&report));
    assert_eq!(report.diagnostics[0].function, MODULE_BODY);
    assert_eq!(report.diagnostics[0].message, "a `while` loop");

    // Inside a function, the construct is inside a function: the gate keeps
    // the name of the translation of a function body.
    let source = format!("{DIRECTIVE}fn f(x: int) -> int:\n    import math\n    x\n\n? f(1)\n");
    let report = report_of(&source);
    assert!(!report.artifact_permitted, "{}", lines(&report));
    assert_eq!(report.diagnostics.len(), 1, "{}", lines(&report));
    assert_eq!(report.diagnostics[0].function, "f");
    assert_eq!(
        report.diagnostics[0].message,
        "an import or an export inside a function"
    );
}

/// The message of a violation at a call, up to the certificates of the kernel
/// that end it: the caller has no parameter (V40-6, AZ-0152), and the path
/// is named as a representative path of the analysis, taken whatever the
/// values of the program (AZ-0202).
const VIOLATION_AT_THE_TOP_LEVEL: &str = "the requires clause of the callee does not hold at the call on a representative path of the analysis (without a parameter: whatever the values of the program, the path is taken) (certificates checked by the kernel: ";

/// A violation at the top level is reported on a path no parameter decides
/// (V40-6, AZ-0152): the module body has no parameter, so the path is taken
/// whatever the values of the file. The message says so (AZ-0202): it named
/// "param 0 = -8", a parameter of the callee that the path does not hold,
/// then "the path with no parameter", a path a reader took for one of the
/// program.
#[test]
fn the_witness_of_a_violation_at_the_top_level_names_no_parameter() {
    let source = format!("{DIRECTIVE}{SMALL}? small(2000)\n");
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", lines(&report));
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "the requires clause of the callee is violated at the call: {}",
            lines(&report)
        );
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(
        diagnostic.message.starts_with(VIOLATION_AT_THE_TOP_LEVEL),
        "{}",
        diagnostic.message
    );
    assert!(diagnostic.message.ends_with(')'), "{}", diagnostic.message);
    assert!(
        !diagnostic.message.contains("param 0"),
        "{}",
        diagnostic.message
    );
    assert!(
        !diagnostic.message.contains("on the path with"),
        "{}",
        diagnostic.message
    );
    assert!(!report.artifact_permitted, "{}", lines(&report));
}

/// A true violation at a call is a violation whatever the parameters of the
/// callee (AZ-0152, LANG-18): the search of the witness receives the types of
/// the parameters of the caller, and the module body has none. With the types
/// of a callee of five `int` parameters, the search gave up and reported the
/// violation UNKNOWN (Reachability).
#[test]
fn a_violation_at_the_top_level_is_a_violation_whatever_the_parameters_of_the_callee() {
    let source = format!(
        "{DIRECTIVE}fn big(a: int, b: int, c: int, d: int, e: int) -> int:\n    requires a < 1000\n    a\n\n? big(2000, 0, 0, 0, 0)\n"
    );
    let report = report_of(&source);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", lines(&report));
    assert_eq!(failed[0].function, module_body(), "{}", lines(&report));
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "the requires clause of the callee is violated at the call: {}",
            lines(&report)
        );
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(
        diagnostic.message.starts_with(VIOLATION_AT_THE_TOP_LEVEL),
        "{}",
        diagnostic.message
    );
    assert!(diagnostic.message.ends_with(')'), "{}", diagnostic.message);
    assert!(!report.artifact_permitted, "{}", lines(&report));
}
