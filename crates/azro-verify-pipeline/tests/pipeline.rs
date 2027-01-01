//! The tests of the pipeline: one per line of item 8 of the brief, and the
//! treatment of a call within the file and of an `unsafe contract` clause.
//! A verified source carries the directive `@verify` (or an `unsafe
//! contract` clause): a `requires` or `ensures` clause alone does not
//! activate a file (D0023).

use std::fs;
use std::path::PathBuf;

use azro_analysis::corpus::{EntryDraft, digest_of, hex_bytes};
use azro_analysis::edition::Edition;
use azro_analysis::verified::Profile;
use azro_analysis::vocabulary::{Finding, Outcome, Property};
use azro_verify_kernel::{Expr, Kernel, Term, Weight, le};
use azro_verify_pipeline::{FileReport, verify_module};

fn pipe_report(source: &str) -> FileReport {
    pipe_report_with(source, &Edition::default())
}

fn pipe_report_with(source: &str, edition: &Edition) -> FileReport {
    let module = azro_parser::parse(source).expect("the source parses");
    verify_module(&module, edition, source)
}

fn pipe_lines(report: &FileReport) -> String {
    report.describe().join("\n")
}

fn pipe_temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "azro-verify-pipeline-{name}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary directory is created");
    dir
}

fn pipe_entries(dir: &PathBuf) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir)
        .expect("the directory is listed")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

const PIPE_ORDINARY: &str =
    "import verified_helper\n\nfn divide(a: int, b: int) -> int:\n    a / b\n\n? divide(1, 0)\n";

// A contract clause requires the directive `@verify` (D0023): the directive
// activates the file, and the clauses of the two sources are obligations.
const PIPE_HOLDS: &str = "@verify all\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n";

const PIPE_FALSE: &str = "@verify all\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n";

// `all` is written alone (the parser rejects `@verify all, int`): the six
// profiles are named to combine `int` with the five profiles of `all`.
// `/` is the true division (outside the fragment): the first function
// carries an overflow, an obligation only under `int`.
const PIPE_SCOPE: &str = "@verify memory, init, bounds, contracts, unsafe, int\n\nfn wrap(a: int) -> int:\n    9223372036854775807 + 1\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n";

const PIPE_WRAP: &str = "\nfn wrap(x: int) -> int:\n    let m = 9223372036854775807\n    m + 1\n";

#[test]
fn ordinary_file_has_no_obligation() {
    let report = pipe_report(PIPE_ORDINARY);
    assert!(!report.is_verified());
    assert!(report.verdict.is_none());
    assert!(report.diagnostics.is_empty());
    assert!(report.findings().is_empty());
    assert!(report.failed().is_empty());
    assert!(report.profiles.is_empty());
    assert!(report.artifact_permitted);
    assert!(report.describe().is_empty());
}

#[test]
fn a_clause_without_the_directive_verifies_nothing() {
    // Decision D0023: a `requires` or `ensures` clause does not activate a
    // file; the directive `@verify` does. For the pipeline, a file that
    // carries a clause and no directive is an ordinary file: no obligation
    // and no diagnostic, whether its clause holds, is false or is outside
    // the fragment. (The command line reports `E-VFY-DIRECTIVE` for such a
    // file before it calls the pipeline.)
    let outside = "@verify all\n\nfn inc(x: int) -> int:\n    requires x > \"one\"\n    x + 1\n";
    for source in [PIPE_HOLDS, PIPE_FALSE, outside] {
        let without = source.replace("@verify all\n\n", "");
        assert_ne!(without, source, "the source carries the directive");
        assert!(
            azro_parser::parse(&without)
                .expect("the source parses")
                .clause_without_directive()
                .is_some(),
            "the front end sees the clause without the directive: {without}"
        );
        let report = pipe_report(&without);
        assert!(!report.is_verified(), "{without}");
        assert!(report.verdict.is_none(), "{}", pipe_lines(&report));
        assert!(report.profiles.is_empty(), "{}", pipe_lines(&report));
        assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
        assert!(report.findings().is_empty(), "{}", pipe_lines(&report));
        assert!(report.failed().is_empty(), "{}", pipe_lines(&report));
        assert!(report.artifact_permitted, "{}", pipe_lines(&report));
        assert!(report.describe().is_empty(), "{}", pipe_lines(&report));
    }

    // The same clauses with the directive are obligations of the file.
    let report = pipe_report(PIPE_HOLDS);
    assert!(report.is_verified());
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
    assert!(!report.findings().is_empty(), "{}", pipe_lines(&report));

    let report = pipe_report(PIPE_FALSE);
    assert!(report.is_verified());
    assert_eq!(report.failed().len(), 1, "{}", pipe_lines(&report));
    assert!(!report.artifact_permitted);

    let report = pipe_report(outside);
    assert!(report.is_verified());
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(!report.artifact_permitted);
}

#[test]
fn the_scope_covers_every_function_of_the_file() {
    // With the directive, the scope covers every function of the file: under
    // `int`, the overflow of the first function, which carries no clause, is
    // an obligation of the file.
    let report = pipe_report(PIPE_SCOPE);
    assert!(report.is_verified());
    assert!(report.profiles.contains(&Profile::Int));
    assert!(report.profiles.contains(&Profile::Contracts));
    assert!(!report.profiles.contains(&Profile::All));
    let overflow = report
        .findings()
        .iter()
        .find(|finding| finding.function == "@wrap" && finding.property == Property::Int)
        .expect("the overflow of `wrap` is reported");
    assert!(
        matches!(overflow.outcome, Outcome::Violation { .. }),
        "{}",
        pipe_lines(&report)
    );
    assert_eq!(overflow.position.map(|loc| loc.line), Some(4));
    assert!(!report.artifact_permitted);

    // Without the directive, the clause of `inc` does not activate the file
    // (D0023): the same source is verified nowhere. The overflow of `wrap`
    // is not an obligation and no finding is reported; the pipeline treats
    // the file as an ordinary file. (The command line refuses the clause
    // without the directive with `E-VFY-DIRECTIVE`.)
    let without_directive = PIPE_SCOPE.replace(
        "@verify memory, init, bounds, contracts, unsafe, int\n\n",
        "",
    );
    let report = pipe_report(&without_directive);
    assert!(!report.is_verified());
    assert!(report.verdict.is_none());
    assert!(report.profiles.is_empty());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.findings().is_empty(), "{}", pipe_lines(&report));
    assert!(report.failed().is_empty());
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
}

#[test]
fn contract_that_holds_passes() {
    let report = pipe_report(PIPE_HOLDS);
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(
        report
            .verdict
            .as_ref()
            .is_some_and(|verdict| verdict.is_pass())
    );
    assert!(report.artifact_permitted);
    assert!(report.failed().is_empty());
}

#[test]
fn contract_that_is_false_fails_at_the_line_of_the_clause() {
    let report = pipe_report(PIPE_FALSE);
    assert!(!report.artifact_permitted);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", pipe_lines(&report));
    assert_eq!(failed[0].function, "@inc");
    assert_eq!(failed[0].property, Property::Contracts);
    assert_eq!(failed[0].position.map(|loc| loc.line), Some(5));
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!("expected a VIOLATION, got {}", pipe_lines(&report));
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(
        diagnostic
            .message
            .contains("certificates checked by the kernel"),
        "{}",
        diagnostic.message
    );
}

#[test]
fn a_loop_in_the_function_is_an_unknown_obligation() {
    let source = "@verify all\n\nfn total(n: int) -> int:\n    ensures result >= 0\n    let s = 0\n    let i = 0\n    while i < n:\n        s = s + i\n        i = i + 1\n    s\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    let diagnostic = &report.diagnostics[0];
    assert_eq!(diagnostic.function, "total");
    assert_eq!(diagnostic.line, 7);
    assert!(
        diagnostic.message.contains("while"),
        "{}",
        diagnostic.message
    );
    assert!(!report.artifact_permitted);
    assert!(
        report
            .failed()
            .iter()
            .any(|finding| matches!(finding.outcome, Outcome::Unknown { .. })),
        "{}",
        pipe_lines(&report)
    );
}

#[test]
fn a_clause_outside_the_fragment_fails_closed() {
    let source = "@verify all\n\nfn inc(x: int) -> int:\n    requires x > \"one\"\n    x + 1\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1);
    assert_eq!(report.diagnostics[0].line, 4);
    assert_eq!(report.diagnostics[0].column, 18);
    assert!(
        report.diagnostics[0].message.contains("string"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);
    assert!(
        report
            .describe()
            .iter()
            .any(|line| line.contains("UNKNOWN"))
    );
}

#[test]
fn a_call_into_another_file_is_unknown() {
    let source = "@verify contracts\nimport helper\n\nfn twice(x: int) -> int:\n    ensures result == x + x\n    helper(x) + x\n";
    let report = pipe_report(source);
    // The import at the top level is a construct outside the verified
    // fragment: the module body is verified like a function (AZ-0152), and
    // the gate refuses the file with one diagnostic, on the module body
    // (decision (228)).
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert_eq!(report.diagnostics[0].function, "module");
    assert_eq!(report.diagnostics[0].line, 2);
    assert!(
        report.diagnostics[0].message.contains("import"),
        "{}",
        pipe_lines(&report)
    );
    assert!(!report.artifact_permitted);
    assert!(
        report
            .failed()
            .iter()
            .any(|finding| finding.function == "@twice"
                && matches!(finding.outcome, Outcome::Unknown { .. })),
        "{}",
        pipe_lines(&report)
    );
    // No function of another file is translated or verified: the findings
    // are those of `twice` and of the module body of the file, none of
    // `helper`.
    assert!(
        report
            .findings()
            .iter()
            .all(|finding| finding.function == "@twice" || finding.function == "@module"),
        "{}",
        pipe_lines(&report)
    );
    assert!(
        report.describe().iter().any(|line| line.contains("twice")
            && line.contains("helper")
            && line.contains("UNKNOWN")),
        "{}",
        pipe_lines(&report)
    );
}

/// The same interprocedural UNKNOWN with a file of functions alone (the
/// condition C3 of VERIFY-40): without the import at the top level, the gate
/// translates the module body and refuses nothing at the top level, and the
/// obligation of `twice` is still UNKNOWN, because the callee `helper` is no
/// function of the file. The file fails closed: no artifact, and the native
/// entry refuses it with the single refusal of the gate.
#[test]
fn a_call_into_another_file_is_unknown_with_a_file_of_functions_alone() {
    let source = "@verify contracts\nfn twice(x: int) -> int:\n    ensures result == x + x\n    helper(x) + x\n";
    let report = pipe_report(source);
    // Nothing is outside the verified fragment: the refusal is the
    // obligation alone, an UNKNOWN of the contract of the callee.
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(!report.artifact_permitted, "{}", pipe_lines(&report));
    let unknown: Vec<&Finding> = report
        .failed()
        .iter()
        .filter(|finding| finding.function == "@twice")
        .filter(|finding| {
            matches!(
                &finding.outcome,
                Outcome::Unknown {
                    limit: azro_analysis::vocabulary::Limit::Unsupported(what),
                } if what == "interprocedural: the contract of `@helper` is not in the file"
            )
        })
        .collect();
    assert_eq!(unknown.len(), 1, "{}", pipe_lines(&report));
    assert_eq!(
        unknown[0].property,
        Property::Contracts,
        "{}",
        pipe_lines(&report)
    );
    // The position of the call, the fourth line of the file.
    assert_eq!(
        unknown[0].position.map(|loc| loc.line),
        Some(4),
        "{}",
        pipe_lines(&report)
    );
    // The findings are those of `twice` and of the module body, which is
    // empty; none of `helper`.
    assert!(
        report
            .findings()
            .iter()
            .all(|finding| finding.function == "@twice" || finding.function == "@module"),
        "{}",
        pipe_lines(&report)
    );
    assert!(
        report.describe().iter().any(|line| line.contains("twice")
            && line.contains("helper")
            && line.contains("UNKNOWN")),
        "{}",
        pipe_lines(&report)
    );
    // The native entry: the single refusal of the gate, before any
    // translation, on the module body at 1:1.
    let module = azro_parser::parse(source).expect("the source parses");
    let diagnostics = azro_verify_pipeline::translate_module(&module, "program", source)
        .expect_err("the gate refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].function, "module");
    assert_eq!((diagnostics[0].line, diagnostics[0].column), (1, 1));
    assert!(
        diagnostics[0]
            .message
            .contains("a verified file the verification refuses"),
        "{}",
        diagnostics[0].message
    );
}

#[test]
fn a_forged_certificate_is_rejected() {
    let dir = pipe_temp_dir("forged");
    let hyps = vec![
        le(Expr::Var(0), Expr::Var(1)),
        le(Expr::Var(1), Expr::Var(2)),
    ];
    let statement = le(Expr::Var(0), Expr::Var(2));
    let term = Term::ArithLe {
        weights: vec![
            Weight {
                hyp: 3,
                num: 1,
                den: 1,
            },
            Weight {
                hyp: 4,
                num: 1,
                den: 1,
            },
        ],
    };
    let draft = EntryDraft::new("le_trans", 3, hyps, statement, term.clone());
    draft.write(&dir).expect("the valid entry is written");

    // Forged: the digest matches the content, but the proof proves `true`.
    let text = draft.text();
    let body = text.split("digest: ").next().unwrap().to_owned();
    let forged_body = body.replace(
        &format!("proof: {}", hex_bytes(&Kernel::encode(&draft.term))),
        &format!("proof: {}", hex_bytes(&Kernel::encode(&Term::TrueI))),
    );
    assert_ne!(forged_body, body);
    fs::write(
        dir.join("forged.azrothm"),
        format!("{forged_body}digest: {}\n", digest_of(&forged_body)),
    )
    .expect("the forged entry is written");

    let edition = Edition::open(&dir);
    let corpus = edition.corpus().expect("the Full edition has a corpus");
    assert_eq!(corpus.names(), vec!["le_trans"], "{:?}", corpus.rejected);
    assert!(!corpus.rejected.is_empty(), "the forged entry is rejected");

    // The verdicts are those of the single Full edition: the synthesis decides,
    // and the forged entry never makes a file pass.
    let forged_false = pipe_report_with(PIPE_FALSE, &edition);
    let core_false = pipe_report(PIPE_FALSE);
    assert!(!forged_false.artifact_permitted);
    assert_eq!(forged_false.failed().len(), core_false.failed().len());
    let forged_holds = pipe_report_with(PIPE_HOLDS, &edition);
    assert!(
        forged_holds.artifact_permitted,
        "{}",
        pipe_lines(&forged_holds)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn explicit_memory_never_activates_and_is_verified_in_a_verified_file() {
    let ordinary = "fn twice(x: int) mem explicit -> int:\n    x + x\n\n? twice(2)\n";
    let report = pipe_report(ordinary);
    assert!(!report.is_verified());
    assert!(report.artifact_permitted);
    assert!(report.verdict.is_none());

    let verified = "@verify contracts\n\nfn twice(x: int) mem explicit -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n";
    let report = pipe_report(verified);
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
}

#[test]
fn int_is_an_obligation_only_when_it_is_named() {
    let all = pipe_report(&format!("@verify all{PIPE_WRAP}"));
    assert!(all.is_verified());
    assert!(!all.profiles.contains(&Profile::Int));
    assert!(all.artifact_permitted, "{}", pipe_lines(&all));

    let with_int = pipe_report(&format!("@verify int{PIPE_WRAP}"));
    assert_eq!(with_int.profiles, vec![Profile::Int]);
    assert!(!with_int.artifact_permitted);
    let violation = with_int
        .failed()
        .iter()
        .find(|finding| finding.property == Property::Int)
        .expect("the overflow is an obligation under `int`");
    assert!(
        matches!(violation.outcome, Outcome::Violation { .. }),
        "{}",
        pipe_lines(&with_int)
    );

    let every = pipe_report(&format!(
        "@verify memory, init, bounds, contracts, unsafe, int{PIPE_WRAP}"
    ));
    assert_eq!(every.profiles.len(), 6);
    assert!(every.profiles.contains(&Profile::Int));
    assert!(!every.artifact_permitted);
}

#[test]
fn the_pipeline_creates_no_file() {
    let dir = pipe_temp_dir("nocreate");
    let before = pipe_entries(&dir);
    let previous = std::env::current_dir().expect("the current directory");
    std::env::set_current_dir(&dir).expect("the current directory changes");
    let report = pipe_report(PIPE_FALSE);
    let after = pipe_entries(&dir);
    std::env::set_current_dir(previous).expect("the current directory is restored");
    assert_eq!(before, after);
    assert!(!report.artifact_permitted);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_call_within_the_file_checks_the_requires_at_the_call_site() {
    // The caller proves the `requires` of the callee: its own hypothesis is
    // the goal.
    let source = "@verify contracts\n\nfn callee(x: int) -> int:\n    requires x < 10\n    ensures result == x\n    x\n\nfn caller(x: int) -> int:\n    requires x < 10\n    callee(x)\n";
    let report = pipe_report(source);
    assert!(
        report.artifact_permitted,
        "the caller proves the requires of the callee: {}",
        pipe_lines(&report)
    );
    assert!(
        report
            .findings()
            .iter()
            .any(|finding| finding.function == "@caller" && finding.property == Property::Contracts),
        "the call site has a finding: {}",
        pipe_lines(&report)
    );

    // A hypothesis that does not decide the `requires` of the callee is an
    // UNKNOWN obligation of the caller.
    let too_weak = source.replace(
        "requires x < 10\n    callee(x)",
        "requires x < 50\n    callee(x)",
    );
    let report = pipe_report(&too_weak);
    assert!(!report.artifact_permitted, "{}", pipe_lines(&report));
    assert!(
        report
            .failed()
            .iter()
            .any(|finding| finding.function == "@caller" && finding.property == Property::Contracts),
        "{}",
        pipe_lines(&report)
    );
}

#[test]
fn an_unsafe_contract_is_counted_and_is_never_an_obligation() {
    let source = "fn inc(x: int) -> int:\n    requires x < 1000\n    unsafe contract(\"the caller holds the lock\")\n    ensures result == x + 1\n    x + 1\n";
    let report = pipe_report(source);
    assert_eq!(report.unsafe_contracts, 1);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
}

#[test]
fn a_branch_assigns_and_the_value_merges() {
    let source = "fn pick(a: int, b: int) -> int:\n    ensures result == 1 or result == 2\n    let d = 0\n    if a > b:\n        d = 1\n    else:\n        d = 2\n    return d\n";
    let report = pipe_report(source);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));

    // Without an `else`, the arm that is not taken keeps the first value.
    let source = "fn pick(a: int, b: int) -> int:\n    ensures result == 0 or result == 1\n    let d = 0\n    if a > b:\n        d = 1\n    return d\n";
    let report = pipe_report(source);
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));

    // A local defined in one arm only cannot be read after the `if`.
    let source = "@verify contracts\n\nfn pick(a: int, b: int) -> int:\n    if a > b:\n        let d = 1\n    d\n";
    let report = pipe_report(source);
    assert_eq!(
        report.diagnostics.len(),
        1,
        "{:#?} / {}",
        azro_parser::parse(source)
            .expect("the source parses")
            .functions()[0]
            .def
            .body,
        pipe_lines(&report)
    );
    assert!(
        report.diagnostics[0].message.contains("one arm"),
        "{}",
        pipe_lines(&report)
    );
    assert!(!report.artifact_permitted);

    // An arm that returns is dead (AZ-0140; F1 of VERIFY-58): the name the
    // live arm defines alone merges, where the name an arm that falls through
    // defines alone cannot be read after the `if`. Before the repair the two
    // programs were refused like the one above.
    for source in [
        "@verify contracts\n\nfn pick(a: int, b: int) -> int:\n    if a > b:\n        return 1\n    else:\n        let d = 2\n    d\n",
        "@verify contracts\n\nfn pick(a: int, b: int) -> int:\n    if a > b:\n        let d = 2\n    else:\n        return 1\n    d\n",
    ] {
        let report = pipe_report(source);
        assert!(
            report.diagnostics.is_empty(),
            "{source}{}",
            pipe_lines(&report)
        );
        assert!(report.artifact_permitted, "{source}{}", pipe_lines(&report));
    }
}

#[test]
fn true_division_is_outside_the_fragment() {
    // `/` is the true division: `1 / 2` is `0.5`. No integer model may stand
    // for it, or a false clause would be proved.
    let source = "@verify all\n\nfn half(a: int) -> int:\n    ensures result == 0\n    a / 2\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0].message.contains("`/`"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);

    // `//` is the floor division: it is in the fragment.
    let source = "@verify all\n\nfn half(a: int) -> int:\n    requires a >= 0\n    ensures result <= a\n    a // 2\n";
    let report = pipe_report(source);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
}

#[test]
fn a_let_never_shadows_a_parameter() {
    // A `let` that shadows a parameter leaves the fragment: the name would
    // not name the parameter in the `ensures` clause.
    let source = "@verify contracts\n\nfn next(x: int) -> int:\n    ensures result == x + 1\n    let x = x + 1\n    x\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{source}");
    assert!(
        report.diagnostics[0]
            .message
            .contains("shadows the parameter"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);
}

#[test]
fn a_function_with_ensures_returns_a_value_on_every_path() {
    let bare = "@verify all\n\nfn sign(x: int) -> int:\n    ensures result == 1\n    if x < 0:\n        return\n    1\n";
    let report = pipe_report(bare);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0]
            .message
            .contains("`return` without a value"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);

    let falls_off = "@verify all\n\nfn sign(x: int) -> int:\n    ensures result == 1\n    if x < 0:\n        return 1\n";
    let report = pipe_report(falls_off);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0].message.contains("reaches the end"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);

    // Without an `ensures` clause, a `return` without a value is in the
    // fragment.
    let show = "@verify all\n\nfn show(x: int):\n    if x < 0:\n        return\n    ? x\n";
    let report = pipe_report(show);
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
}

#[test]
fn a_call_of_the_file_takes_one_argument_per_parameter() {
    let source = "@verify contracts\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn caller(x: int) -> int:\n    inc(x, x)\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0].message.contains("2 arguments"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);

    // A local that has the name of the function is what the call reads.
    let shadowed = source.replace("    inc(x, x)\n", "    let inc = 1\n    inc(x)\n");
    let report = pipe_report(&shadowed);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0].message.contains("local"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);
}

/// The findings of the `contracts` property of `function` at `line`.
fn contracts_at<'a>(report: &'a FileReport, function: &str, line: u32) -> Vec<&'a Finding> {
    report
        .findings()
        .iter()
        .filter(|finding| {
            finding.function == format!("@{function}")
                && finding.property == Property::Contracts
                && finding.position.is_some_and(|loc| loc.line == line)
        })
        .collect()
}

#[test]
fn a_parameter_assigned_in_the_body_has_its_final_value_in_ensures() {
    // Decision D0024: in an `ensures` clause a parameter names the value it
    // has when the function exits. Under `all`, the ownership analysis sees
    // the assignment too.
    let holds = "@verify all\n\nfn f(x: int) -> int:\n    ensures x == 10\n    ensures result == x\n    x = 10\n    x\n";
    let report = pipe_report(holds);
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
    assert_eq!(contracts_at(&report, "f", 4).len(), 1);
    assert_eq!(contracts_at(&report, "f", 5).len(), 1);
    let clauses: Vec<&Finding> = contracts_at(&report, "f", 4)
        .into_iter()
        .chain(contracts_at(&report, "f", 5))
        .collect();
    assert!(
        clauses
            .iter()
            .all(|finding| matches!(finding.outcome, Outcome::Proven { .. })),
        "{}",
        pipe_lines(&report)
    );

    let false_clause =
        "@verify contracts\n\nfn f(x: int) -> int:\n    ensures x == 10\n    x = 9\n    x\n";
    let report = pipe_report(false_clause);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(!report.artifact_permitted);
    let failed = report.failed();
    assert_eq!(failed.len(), 1, "{}", pipe_lines(&report));
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "expected a VIOLATION with a witness, got {}",
            pipe_lines(&report)
        );
    };
    // AZ-0202: the clause does not hold on a representative path of the
    // analysis. The parameter is named as the program writes it (`x`), at
    // its index, and -8 is an arbitrary value the search chose to reach the
    // path: never a value of the program (which sets `x = 9` on every path).
    assert!(
        diagnostic.message.starts_with(
            "the ensures clause does not hold on a normal return on a representative path of the \
             analysis (the parameter `x` (index 0) at the arbitrary value -8, chosen by the \
             analysis to reach the path, not a value of the program) (certificates checked by \
             the kernel: "
        ),
        "{diagnostic:?}"
    );
    assert!(
        !diagnostic.message.contains("on the path with") && !diagnostic.message.contains("param 0"),
        "{diagnostic:?}"
    );
}

#[test]
fn a_parameter_assigned_in_one_branch_only_has_one_value_per_exit() {
    // The simple and the compound assignment follow the path; the value
    // that an `ensures` clause names is the value of the exit.
    for assign in ["x = x + 1", "x += 1"] {
        let source = format!(
            "@verify contracts\n\nfn bump(x: int) -> int:\n    requires x >= 0\n    requires x < 1000\n    ensures result == x\n    if x > 5:\n        {assign}\n    x\n"
        );
        let report = pipe_report(&source);
        assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
        assert!(
            report.artifact_permitted,
            "{assign}: {}",
            pipe_lines(&report)
        );

        // The value is that of the exit: the clause holds on the path that
        // takes the branch and is false on the path that skips it.
        let source = format!(
            "@verify contracts\n\nfn bump(x: int) -> int:\n    requires x >= 0\n    requires x < 1000\n    ensures result == x + 1\n    if x > 5:\n        {assign}\n    x\n"
        );
        let report = pipe_report(&source);
        assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
        let failed = report.failed();
        assert_eq!(failed.len(), 1, "{assign}: {}", pipe_lines(&report));
        assert!(
            matches!(failed[0].outcome, Outcome::Violation { .. }),
            "{assign}: {}",
            pipe_lines(&report)
        );
    }

    // `old(x)` keeps the value at the entry.
    let source = "@verify contracts\n\nfn next(x: int) -> int:\n    requires x < 1000\n    ensures result == old(x) + 1\n    x = x + 1\n    x\n";
    let report = pipe_report(source);
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));

    // A value outside the fragment assigned to a parameter takes the
    // function out of the fragment.
    let source = "@verify contracts\n\nfn half(x: int) -> int:\n    x = x / 2\n    x\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(report.diagnostics[0].message.contains("`/`"));
    assert!(!report.artifact_permitted);
}

#[test]
fn a_parameter_without_annotation_enters_the_fragment() {
    // Decision D0025: `y` has no annotation and no default value, and every
    // use of it is an operation of the integer fragment. `requires y < 1000`
    // bounds the sum: without it, `y + 1` may wrap and the clause is UNKNOWN.
    let source = "@verify contracts\n\nfn inc(y) -> int:\n    requires y < 1000\n    ensures result == y + 1\n    y + 1\n\nfn caller(x: int) -> int:\n    requires x < 1000\n    inc(x)\n";
    let report = pipe_report(source);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
    let ensures = contracts_at(&report, "inc", 5);
    assert_eq!(ensures.len(), 1, "{}", pipe_lines(&report));
    assert!(
        matches!(ensures[0].outcome, Outcome::Proven { .. }),
        "{}",
        pipe_lines(&report)
    );
    // At the call of line 10, the `requires` of `inc` is PROVEN and the
    // implicit precondition of `y` is PROVEN: `x` is an integer value.
    let call = contracts_at(&report, "caller", 10);
    assert_eq!(call.len(), 2, "{}", pipe_lines(&report));
    assert!(
        call.iter().any(|finding| matches!(
            &finding.outcome,
            Outcome::Proven {
                evidence: azro_analysis::vocabulary::Evidence::Analysis { .. }
            }
        )),
        "{}",
        pipe_lines(&report)
    );

    // An argument that is not translated as an integer value makes the
    // obligation of the call site UNKNOWN, with a limit that names `y`: the
    // result of a call is outside the fragment.
    let source = "@verify contracts\n\nfn inc(y) -> int:\n    requires y < 1000\n    ensures result == y + 1\n    y + 1\n\nfn outer(x: int) -> int:\n    requires x < 1000\n    inc(inc(x))\n";
    let report = pipe_report(source);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(!report.artifact_permitted);
    let failed = report.failed();
    assert!(
        !failed.is_empty()
            && failed.iter().all(|finding| finding.function == "@outer"
                && finding.position.map(|loc| loc.line) == Some(10)),
        "{}",
        pipe_lines(&report)
    );
    assert!(
        failed.iter().any(|finding| match &finding.outcome {
            Outcome::Unknown { limit } => {
                let limit = limit.describe();
                limit.contains("`y`") && limit.contains("integer")
            }
            _ => false,
        }),
        "{}",
        pipe_lines(&report)
    );

    // A default value, an annotation other than `int` or a use outside the
    // integer fragment keep the function out of the fragment.
    for (source, part) in [
        (
            "@verify contracts\n\nfn twice(y = 1) -> int:\n    y + y\n",
            "default value",
        ),
        (
            "@verify contracts\n\nfn text(s: str) -> int:\n    s\n",
            "other than `int`",
        ),
        (
            "@verify contracts\n\nfn half(y) -> int:\n    y / 2\n",
            "`/`",
        ),
    ] {
        let report = pipe_report(source);
        assert_eq!(report.diagnostics.len(), 1, "{source}");
        assert!(
            report.diagnostics[0].message.contains(part),
            "{}",
            report.diagnostics[0].message
        );
        assert!(!report.artifact_permitted, "{source}");
    }
}

// ----- the explicit memory domain (AZ-0145, slice 1) -----

use azro_ir::printer::print_function;
use azro_ownership::{ExitKind, LocalKind, Operand, Place, Position, ReleaseMode};
use azro_verify_pipeline::{
    ExplicitFunction, StatementPoint, TranslateError, translate_module,
    translate_module_with_ownership,
};

/// The first program of the plan (its section 4.1).
const PROBE: &str = "fn probe() mem explicit -> int:\n    own o = alloc int(21)\n    let r = &o\n    \
                     let d = *o\n    let t = *r\n    return d + t\n\n? probe()\n";

/// The fixture M1 of the design, in its source form for the slice (the
/// reference parameter of the fixture itself waits for a later slice).
const M1: &str = "fn m1(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let r = &a\n    \
                  own o\n    if c != 0\n        o = alloc int(7)\n        r = &o\n    \
                  let t = *r\n    return t\n\n? m1(0)\n? m1(1)\n";

/// The two programs of A6: one with an assignment release, one with a
/// release on an exit.
const ASSIGNMENT: &str = "fn reassign(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                          if c != 0\n        o = alloc int(2)\n    let t = *o\n    return t\n\n\
                          ? reassign(0)\n? reassign(1)\n";
const ON_EXIT: &str = "fn early(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                       if c != 0\n        return c\n    let t = *o\n    return t\n\n\
                       ? early(0)\n? early(1)\n";

fn translate_ok(source: &str, name: &str) -> azro_verify_pipeline::TranslatedModule {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{name}: {error}"));
    translate_module_with_ownership(&module, name, source)
        .unwrap_or_else(|error| panic!("{name} does not translate: {error:?}"))
}

/// The publication of `name`, borrowed from the module it was translated to.
fn published<'a>(
    translated: &'a azro_verify_pipeline::TranslatedModule,
    name: &str,
) -> &'a ExplicitFunction {
    translated
        .explicit_of(name)
        .unwrap_or_else(|| panic!("{name} is not published"))
}

/// The sites of the analysis as `(place, position, mode)`.
fn sites(explicit: &ExplicitFunction) -> Vec<(String, String, ReleaseMode)> {
    explicit
        .analysis
        .last_use_releases
        .iter()
        .map(|site| (site.place.clone(), site.position.to_string(), site.mode))
        .collect()
}

/// One cleanup of an exit: its kind, its position and its releases.
type ExitRow = (ExitKind, String, Vec<(String, ReleaseMode)>);

fn exits(explicit: &ExplicitFunction) -> Vec<ExitRow> {
    explicit
        .analysis
        .cleanup
        .iter()
        .map(|cleanup| {
            (
                cleanup.exit,
                cleanup.position.to_string(),
                cleanup
                    .actions
                    .iter()
                    .map(|action| (action.place.clone(), action.mode))
                    .collect(),
            )
        })
        .collect()
}

/// The statement of the publication that holds `line:column`, and its
/// `after` point.
fn statement_after(explicit: &ExplicitFunction, line: usize, column: usize) -> StatementPoint {
    let position = azro_ownership::Position::new(line, column);
    explicit
        .statements
        .iter()
        .filter(|statement| statement.contains(position))
        .min_by_key(|statement| (statement.end, std::cmp::Reverse(statement.start)))
        .cloned()
        .unwrap_or_else(|| panic!("no statement holds {line}:{column}"))
}

/// The refusals of the translation, as `(function, line, column, message)`.
fn refusals(source: &str, name: &str) -> Vec<(String, u32, u32, String)> {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{name}: {error}"));
    match translate_module_with_ownership(&module, name, source) {
        Ok(_) => panic!("{name} translates"),
        Err(TranslateError::Outside(diagnostics)) => diagnostics
            .iter()
            .map(|diagnostic| {
                (
                    diagnostic.function.clone(),
                    diagnostic.line,
                    diagnostic.column,
                    diagnostic.message.clone(),
                )
            })
            .collect(),
        Err(TranslateError::Ownership(refusal)) => {
            panic!("{name}: an ownership refusal: {:?}", refusal.describe())
        }
    }
}

/// The translation is refused and its first diagnostic names `construct` at
/// `line:column`.
fn refused_at(source: &str, name: &str, construct: &str, line: u32, column: u32) {
    let diagnostics = refusals(source, name);
    let first = &diagnostics[0];
    assert!(
        first.3.contains(construct) && first.1 == line && first.2 == column,
        "{name}: {:?} does not name {construct:?} at {line}:{column}",
        diagnostics
    );
}

#[test]
fn probe_translates_with_one_site_after_the_statement_that_reads_the_reference() {
    let translated = translate_ok(PROBE, "probe");
    let probe = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "probe")
        .expect("probe");
    let text = print_function(probe);
    for form in [
        "%o2 = mem.block.alloc %k1, align 8 -> own<int, 8>",
        "%r3 = mem.block.borrow %o2 -> ref<int>",
        "%t4 = mem.block.read %o2 -> int",
        "%t5 = mem.block.read %r3 -> int",
    ] {
        assert!(text.contains(form), "{form:?} is not in\n{text}");
    }
    assert!(!text.contains("mem.block.release"), "{text}");
    let explicit = translated.explicit_of("probe").expect("published");
    assert!(
        explicit.analysis.is_accepted(),
        "{}",
        explicit.analysis.render("probe")
    );
    assert_eq!(explicit.analysis.diagnostics, Vec::new());
    // One site: `o`, after the statement that reads `r`, unconditional; the
    // exit releases nothing; no drop flag.
    assert_eq!(
        sites(explicit),
        vec![("o".to_owned(), "5:14".to_owned(), ReleaseMode::Always)]
    );
    assert_eq!(exits(explicit), Vec::new());
    assert!(explicit.analysis.drop_flags.is_empty());
    assert!(explicit.analysis.implicit_releases.is_empty());
    // A1: the position of the site is the column of the name `r` in
    // `let t = *r` (the facts carry the position of the token), and the
    // containment resolves it to the `after` point of that statement: the
    // entry block, before its fifth instruction, the `iadd` of the return.
    assert_eq!(
        statement_after(explicit, 5, 14).start,
        azro_ownership::Position::new(5, 5)
    );
    let after = statement_after(explicit, 5, 14).after;
    assert_eq!((after.block.as_str(), after.index), ("entry", 5));
    assert_eq!(
        probe.blocks[0].instrs[4].op,
        azro_ir::Op::MemBlockRead {
            pointer: azro_ir::ValueId::from("r3")
        }
    );
    assert_eq!(
        probe.blocks[0].instrs[5].op,
        azro_ir::Op::Binary {
            op: azro_ir::BinaryOp::IAdd,
            lhs: azro_ir::ValueId::from("t4"),
            rhs: azro_ir::ValueId::from("t5")
        }
    );
    // A2: one owner local, one value bound to it.
    assert_eq!(explicit.owners.len(), 1);
    assert_eq!(explicit.owners[0].name, "o");
    assert_eq!(
        explicit.owners[0].values,
        vec![azro_ir::ValueId::from("o2")]
    );
    // The module body calls the function as any other.
    assert!(translated.explicit_of("module").is_none());
}

#[test]
fn m1_translates_with_two_sites_at_one_point_and_one_drop_flag() {
    let translated = translate_ok(M1, "m1");
    let m1 = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "m1")
        .expect("m1");
    let text = print_function(m1);
    // A2: the local `o`, initialized in one arm only, is neither refused nor
    // merged; the reference `r` merges through a block parameter of `ref<int>`.
    assert!(text.contains("b3(%r.10: ref<int>):"), "{text}");
    assert!(
        !text.contains(": own<int, 8>)"),
        "no block parameter of an owner: {text}"
    );
    assert!(
        text.contains("%o8 = mem.block.alloc %k7, align 8 -> own<int, 8>"),
        "{text}"
    );
    let explicit = translated.explicit_of("m1").expect("published");
    assert!(
        explicit.analysis.is_accepted(),
        "{}",
        explicit.analysis.render("m1")
    );
    // `a` keeps a site `Always` at the same point as `o`, which is released
    // under flag 0: a reference local reassigned to another owner keeps the
    // first owner live as long as it is live.
    assert_eq!(
        sites(explicit),
        vec![
            ("a".to_owned(), "8:14".to_owned(), ReleaseMode::Always),
            ("o".to_owned(), "8:14".to_owned(), ReleaseMode::IfFlag(0)),
        ]
    );
    // The allocations may fail (R20): each has its error edge into the block
    // of error handling. On the edge of the allocation of `o` (6:9) the
    // owner `a` holds its block and the ladder releases it under its own
    // flag: the edge of the allocation of `a` (2:14) names nothing, since
    // `a` holds no block there (AZ-0145, the error edges of an allocation).
    assert_eq!(
        exits(explicit),
        vec![(
            ExitKind::ErrorBlock,
            "6:9".to_owned(),
            vec![("a".to_owned(), ReleaseMode::IfFlag(1))]
        )]
    );
    let flags = &explicit.analysis.drop_flags;
    assert_eq!(flags.len(), 2);
    assert_eq!(flags[0].id, 0);
    assert_eq!(flags[0].place, "o");
    assert_eq!(flags[0].set_at, vec![azro_ownership::Position::new(6, 9)]);
    assert_eq!(
        flags[0].clear_at,
        vec![azro_ownership::Position::new(8, 14)]
    );
    // The flag of `a` is set after its allocation (2:14) and cleared by the
    // site that releases it (8:14): clear on the error edge of 2:14, set on
    // the one of 6:9.
    assert_eq!(flags[1].id, 1);
    assert_eq!(flags[1].place, "a");
    assert_eq!(flags[1].set_at, vec![azro_ownership::Position::new(2, 5)]);
    assert_eq!(
        flags[1].clear_at,
        vec![azro_ownership::Position::new(8, 14)]
    );
    // The flag is set after the allocation of `o` in the arm (`b1`, before
    // its third instruction) and the sites lie before the read of `r` in the
    // merge block (`b3`, before its first instruction).
    let set = statement_after(explicit, 6, 9).after;
    assert_eq!((set.block.as_str(), set.index), ("b1", 2));
    // The sites lie after the read of `r`, before the terminator of the
    // merge block.
    let site = statement_after(explicit, 8, 14).after;
    assert_eq!((site.block.as_str(), site.index), ("b3", 1));
    assert_eq!(explicit.owners.len(), 2);
    assert_eq!(explicit.owners[0].name, "a");
    assert_eq!(explicit.owners[1].name, "o");
    assert_eq!(
        explicit.owners[1].values,
        vec![azro_ir::ValueId::from("o8")]
    );
}

#[test]
fn the_two_programs_of_a6_have_an_assignment_release_and_a_release_on_an_exit() {
    let translated = translate_ok(ASSIGNMENT, "reassign");
    let assignment = published(&translated, "reassign");
    assert!(
        assignment.analysis.is_accepted(),
        "{}",
        assignment.analysis.render("reassign")
    );
    assert_eq!(
        sites(assignment),
        vec![("o".to_owned(), "5:14".to_owned(), ReleaseMode::Always)]
    );
    // The assignment `o = alloc int(2)` releases the block of the first
    // allocation, which `o` holds on every path that reaches it.
    let implicit = &assignment.analysis.implicit_releases;
    assert_eq!(implicit.len(), 1);
    assert_eq!(implicit[0].place, "o");
    assert_eq!(implicit[0].position, azro_ownership::Position::new(4, 9));
    assert_eq!(implicit[0].mode, ReleaseMode::Always);
    // A2: the local bound in both arms merges through a block parameter,
    // which is a value bound to the owner.
    assert_eq!(assignment.owners[0].values.len(), 3);
    assert!(assignment.analysis.drop_flags.is_empty());

    let translated = translate_ok(ON_EXIT, "early");
    let on_exit = published(&translated, "early");
    assert!(
        on_exit.analysis.is_accepted(),
        "{}",
        on_exit.analysis.render("early")
    );
    assert_eq!(
        sites(on_exit),
        vec![("o".to_owned(), "5:14".to_owned(), ReleaseMode::Always)]
    );
    // The `return c` of the arm releases `o` before it returns: the exit is
    // at the `after` point of the `return`, the entry of the terminator of
    // the block of the arm.
    assert_eq!(
        exits(on_exit),
        vec![(
            ExitKind::Return,
            "4:9".to_owned(),
            vec![("o".to_owned(), ReleaseMode::Always)]
        )]
    );
    let exit = statement_after(on_exit, 4, 9).after;
    assert_eq!((exit.block.as_str(), exit.index), ("b1", 0));
}

#[test]
fn a_mem_explicit_block_is_refused_by_its_span() {
    let source =
        "let x = 1\nmem explicit:\n    let buffer = allocate(1024)\n    x = read(buffer)\n? x\n";
    let module = azro_parser::parse(source).expect("parses");
    let block = module.mem_explicit_blocks[0].span;
    let error = translate_module(&module, "block", source).expect_err("the block is refused");
    // The block comes first; the statements it holds in the module body are
    // refused too, by the rules of the body.
    assert!(!error.is_empty());
    assert_eq!(error[0].function, "module");
    assert!(
        error[0].message.contains("`mem explicit` block"),
        "{}",
        error[0].message
    );
    assert_eq!(error[0].span, block);
    assert_eq!((error[0].line, error[0].column), (2, 1));
    // Nothing is produced for the file, and the same refusal goes through
    // the publication.
    assert!(matches!(
        translate_module_with_ownership(&module, "block", source),
        Err(TranslateError::Outside(_))
    ));
}

#[test]
fn an_explicit_form_outside_a_mem_explicit_function_is_e_mem_exit() {
    for (source, construct) in [
        ("fn f():\n    own o = alloc int(1)\n", "an owner"),
        ("fn f():\n    own o\n", "an owner declared"),
        ("fn f():\n    let r = &o\n", "a borrow"),
        ("fn f():\n    let d = *o\n", "a read"),
        ("fn f(o):\n    o = alloc int(1)\n", "an allocation"),
        ("own o = alloc int(1)\n? 1\n", "an owner"),
        ("let r = &o\n? 1\n", "a borrow"),
        ("? *o\n", "a read"),
    ] {
        let diagnostics = refusals(source, "exit");
        assert!(!diagnostics.is_empty(), "{source:?}");
        for diagnostic in &diagnostics {
            assert!(
                diagnostic.3.contains("E-MEM-EXIT"),
                "{source:?}: {:?}",
                diagnostic.3
            );
            assert!(
                diagnostic.3.contains(construct),
                "{source:?}: {:?}",
                diagnostic.3
            );
            assert!(
                diagnostic.1 >= 1 && diagnostic.2 >= 1,
                "{source:?}: no position"
            );
        }
    }
}

#[test]
fn an_owner_or_a_reference_crosses_no_function_boundary() {
    refused_at(
        "fn f(o: own[int]) mem explicit -> int:\n    let t = *o\n    return t\n",
        "parameter",
        "an owner `own<T, A>` of the explicit memory domain",
        1,
        1,
    );
    refused_at(
        "fn f(r: ref[int]) mem explicit -> int:\n    let t = *r\n    return t\n",
        "ref_parameter",
        "a reference `ref<T>` of the explicit memory domain",
        1,
        1,
    );
    refused_at(
        "fn f() mem explicit -> own[int]:\n    own o = alloc int(1)\n    return o\n",
        "result",
        "a return type other than `int`",
        1,
        1,
    );
    // A returned owner, a reference as an argument, and a printed owner.
    refused_at(
        "fn g(x: int):\n    ? x\nfn f() mem explicit -> int:\n    own o = alloc int(1)\n    return o\n",
        "returned",
        "an owner `own<int, 8>`",
        5,
        12,
    );
    refused_at(
        "fn g(x):\n    ? x\nfn f() mem explicit:\n    own o = alloc int(1)\n    g(o)\n    ? 1\n",
        "argument",
        "as an argument of the call of `g`",
        5,
        7,
    );
    refused_at(
        "fn f() mem explicit:\n    own o = alloc int(1)\n    ? o\n",
        "printed",
        "printed",
        3,
        7,
    );
}

#[test]
fn a_program_the_analysis_refuses_does_not_compile_a3() {
    // A use after `release(v)`: the analysis refuses it (E-MEM-MOVED), and
    // the refusal carries the position of the use and of the release.
    let source = "fn f() mem explicit:\n    own o = alloc int(1)\n    release(o)\n    let t = *o\n";
    let module = azro_parser::parse(source).expect("parses");
    let error = translate_module_with_ownership(&module, "use_after_release", source)
        .expect_err("the analysis refuses the function");
    let TranslateError::Ownership(refusal) = &error else {
        panic!("an ownership refusal, got {error:?}");
    };
    assert_eq!(refusal.function, "f");
    assert_eq!(refusal.diagnostics.len(), 1);
    assert_eq!(refusal.diagnostics[0].kind.identifier(), "E-MEM-MOVED");
    assert_eq!(
        refusal.diagnostics[0].position,
        azro_ownership::Position::new(4, 14)
    );
    assert_eq!(
        refusal.diagnostics[0].labels[0].position,
        azro_ownership::Position::new(3, 5)
    );
    let rendered = refusal.render("file.az");
    assert!(
        rendered.starts_with("error E-MEM-MOVED at file.az:4:14: use of moved value `o`"),
        "{rendered}"
    );
    // Through `translate_module` the refusal is a diagnostic of the
    // translation at the same position; nothing is translated.
    let diagnostics = translate_module(&module, "use_after_release", source).expect_err("refused");
    assert_eq!(diagnostics.len(), 1);
    assert_eq!((diagnostics[0].line, diagnostics[0].column), (4, 14));
    assert!(
        diagnostics[0].message.contains("use of moved value `o`"),
        "{}",
        diagnostics[0].message
    );
    // A use of the released owner in a print is refused as well.
    let twice = "fn f() mem explicit:\n    own o = alloc int(1)\n    release(o)\n    ? *o\n";
    let module = azro_parser::parse(twice).expect("parses");
    let error = translate_module_with_ownership(&module, "twice", twice).expect_err("refused");
    let TranslateError::Ownership(refusal) = error else {
        panic!("an ownership refusal, got {error:?}");
    };
    assert_eq!(refusal.diagnostics.len(), 1);
    assert_eq!(
        refusal.diagnostics[0].position,
        azro_ownership::Position::new(4, 8)
    );
    assert_eq!(
        refusal.describe(),
        vec!["f 4:8: use of moved value `o`".to_owned()]
    );
    assert_eq!(diagnostics[0].position(), "4:14");
}

#[test]
fn a_read_of_an_owner_not_initialized_on_every_path_is_refused_with_a_position() {
    refused_at(
        "fn f(c: int) mem explicit -> int:\n    own o\n    if c != 0\n        o = alloc int(7)\n    \
         let t = *o\n    return t\n",
        "uninitialized",
        "a use of the owner `o`, which is not initialized on every path that reaches it",
        5,
        14,
    );
    refused_at(
        "fn f() mem explicit -> int:\n    own o\n    let t = *o\n    return t\n",
        "never_initialized",
        "which is not initialized on every path",
        3,
        14,
    );
    // Initialized in both arms: the read is admitted.
    let both = "fn f(c: int) mem explicit -> int:\n    own o\n    if c != 0\n        o = alloc int(7)\n    \
                else\n        o = alloc int(8)\n    let t = *o\n    return t\n\n? f(0)\n? f(1)\n";
    let translated = translate_ok(both, "both");
    let explicit = translated.explicit_of("f").expect("published");
    assert!(
        explicit.analysis.is_accepted(),
        "{}",
        explicit.analysis.render("both")
    );
    assert_eq!(explicit.owners[0].values.len(), 3);
}

#[test]
fn a_move_between_owners_is_refused_by_name_a4() {
    refused_at(
        "fn f(c: int) mem explicit:\n    own a = alloc int(1)\n    own b\n    if c != 0\n        b = a\n",
        "move",
        "a move between owners is refused",
        5,
        9,
    );
    refused_at(
        "fn f() mem explicit:\n    own a = alloc int(1)\n    let b = a\n",
        "copy",
        "an owner is moved between owners by no form of this slice",
        3,
        13,
    );
}

#[test]
fn two_layouts_into_one_owner_are_refused_a5() {
    refused_at(
        "fn f() mem explicit:\n    own o = alloc int(1)\n    o = alloc float(2.0)\n",
        "layouts",
        "one layout per owner",
        3,
        5,
    );
    refused_at(
        "fn f() mem explicit:\n    own o: int\n    o = alloc float(2.0)\n",
        "annotated",
        "which holds `int`",
        3,
        5,
    );
}

#[test]
fn the_constructs_the_slice_does_not_cover_are_refused_by_name() {
    for (source, construct, line, column) in [
        // A loop: the ownership facts of a loop wait for a later slice.
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    while true\n        ? *o\n",
            "a `while` loop, which the first slice refuses inside a `mem explicit` function",
            3,
            5,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    until false\n        ? *o\n",
            "an `until` loop",
            3,
            5,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    repeat 3\n        ? *o\n",
            "a `repeat` loop",
            3,
            5,
        ),
        // A written alignment waits for its slice.
        (
            "fn f() mem explicit:\n    own o = alloc int(1) align 16\n",
            "`align 16`",
            2,
            5,
        ),
        // The element types of the first slice.
        (
            "fn f() mem explicit:\n    own o = alloc str(\"a\")\n",
            "an explicit block of `str`",
            2,
            5,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(\"a\")\n",
            "which is a `str`",
            2,
            5,
        ),
        // An allocation outside an owner; a borrow of something else.
        (
            "fn f() mem explicit:\n    let x = alloc int(1)\n",
            "`alloc T(v)` outside the initialization of an owner",
            2,
            13,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    x = alloc int(2)\n",
            "which is not an owner declared with `own`",
            3,
            5,
        ),
        (
            "fn f() mem explicit:\n    let o = 1\n    let r = &o\n",
            "is not an owner declared with `own`",
            3,
            14,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    let r = 5\n    r = &o\n",
            "which holds a value that is not a reference",
            4,
            5,
        ),
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    let r = &o\n    r = 5\n",
            "a value that is not a reference assigned to `r`",
            4,
            5,
        ),
        (
            "fn f() mem explicit:\n    let o = 1\n    let t = *o\n",
            "is neither an owner nor a reference",
            3,
            14,
        ),
        // The release.
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    let x = release(o)\n",
            "the value of `release(...)`",
            3,
            13,
        ),
        (
            "fn f() mem explicit:\n    let o = 1\n    release(o)\n    ? 1\n",
            "is not an owner declared with `own`",
            3,
            13,
        ),
        // The owner is declared once.
        (
            "fn f() mem explicit:\n    own o = alloc int(1)\n    own o\n",
            "which is declared already",
            3,
            5,
        ),
        // A local read inside the arm that declares it: a local defined in
        // one arm only is refused as before (the scope-exit releases of an
        // owner declared in an arm are the slice 2).
        (
            "fn f(c: int) mem explicit -> int:\n    if c != 0\n        own o = alloc int(1)\n        \
             let t = *o\n    return c\n",
            "defined in one arm of an `if` only",
            2,
            5,
        ),
    ] {
        refused_at(source, "constructs", construct, line, column);
    }
}

/// A last use of the owner in the header of an `if`, then a rebind of the
/// owner in both arms (VERIFY-24, F1.1): the analysis releases the first
/// block before the branch.
const HEADER: &str = "fn f(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                     if *o != 0\n        \
                     o = alloc int(2)\n    else\n        \
                     o = alloc int(3)\n    \
                     let t = *o\n    return t\n\n? f(0)\n? f(1)\n";

/// The variant with one arm that returns (VERIFY-24, F1.1): the path that
/// returns releases the owner on that exit.
const HEADER_EXIT: &str = "fn g(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                           if *o != 0\n        \
                           return 1\n    \
                           let t = *o\n    return t\n\n? g(0)\n? g(1)\n";

/// An `elif` whose header reads the owner again: its site lies before the
/// branch of the `elif`.
const ELIF: &str = "fn k(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                    if *o == 0\n        \
                    o = alloc int(2)\n    elif *o == 1\n        \
                    o = alloc int(3)\n    else\n        \
                    o = alloc int(4)\n    \
                    let t = *o\n    return t\n\n? k(0)\n? k(1)\n? k(2)\n";

/// A last use of the owner in the header of an `unless`, then a rebind of the
/// owner in both arms (VERIFY-26, F1): the twin of `HEADER`, since `unless`
/// is an `if` whose two edges are swapped.
const UNLESS: &str = "fn u(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                      unless *o == 0\n        \
                      o = alloc int(2)\n    else\n        \
                      o = alloc int(3)\n    \
                      let t = *o\n    return t\n\n? u(0)\n? u(1)\n";

/// The last use of the owner in the header of a conditional expression
/// (VERIFY-26, F1): its site lies before the branch of the expression.
const CONDITIONAL: &str = "fn e(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                           let t = 1 if *o != 0 else 2\n    return t\n\n? e(0)\n? e(1)\n";

fn at(point: &azro_verify_pipeline::IrPoint) -> (String, usize) {
    (point.block.clone(), point.index)
}

/// A7: the header of an `if`, an `unless` or an `elif` of an explicit
/// function is a statement of its own, whose `after` point is the entry of
/// the terminator of the block of its condition; the `after` of the whole
/// statement stays the entry of the merge block.
#[test]
fn the_header_of_a_conditional_is_a_statement_of_its_own_a7() {
    let translated = translate_ok(HEADER, "header");
    let f = published(&translated, "f");
    // The analysis releases after the read of the header and after the last
    // read of the function; no assignment releases the arms.
    assert_eq!(
        sites(f),
        vec![
            ("o".to_owned(), "3:9".to_owned(), ReleaseMode::Always),
            ("o".to_owned(), "7:14".to_owned(), ReleaseMode::Always)
        ]
    );
    assert!(f.analysis.implicit_releases.is_empty());
    // The header: from the condition to its end, before the branch.
    let header = statement_after(f, 3, 9);
    assert_eq!(
        (
            header.start.line,
            header.start.column,
            header.end.line,
            header.end.column
        ),
        (3, 8, 3, 15)
    );
    assert_eq!(at(&header.at), ("entry".to_owned(), 1));
    assert_eq!(at(&header.after), ("entry".to_owned(), 4));
    // The `if` keyword is outside the header: the whole statement, whose
    // `after` is the entry of the merge block.
    let whole = statement_after(f, 3, 5);
    assert_eq!(at(&whole.after), ("b3".to_owned(), 0));
    assert_eq!((whole.start.line, whole.start.column), (3, 5));

    // The header of an `elif`.
    let translated = translate_ok(ELIF, "elif");
    let k = published(&translated, "k");
    assert_eq!(
        sites(k),
        vec![
            ("o".to_owned(), "5:11".to_owned(), ReleaseMode::Always),
            ("o".to_owned(), "9:14".to_owned(), ReleaseMode::Always)
        ]
    );
    assert_eq!(
        k.analysis
            .implicit_releases
            .iter()
            .map(|release| release.position.to_string())
            .collect::<Vec<_>>(),
        vec!["4:9".to_owned()]
    );
    let elif = statement_after(k, 5, 11);
    assert_eq!(at(&elif.at), ("b2".to_owned(), 0));
    assert_eq!(at(&elif.after), ("b2".to_owned(), 3));
    // The first header: read there, no site (the owner is read again).
    let first = statement_after(k, 3, 9);
    assert_eq!(at(&first.after), ("entry".to_owned(), 4));
    assert_eq!(at(&statement_after(k, 3, 5).after), ("b3".to_owned(), 0));

    // The variant with one arm that returns: the owner is read again after
    // the conditional, so the header holds no site; the exit of the arm
    // releases the owner.
    let translated = translate_ok(HEADER_EXIT, "header_exit");
    let g = published(&translated, "g");
    assert_eq!(
        sites(g),
        vec![("o".to_owned(), "5:14".to_owned(), ReleaseMode::Always)]
    );
    assert_eq!(
        exits(g),
        vec![(
            ExitKind::Return,
            "4:9".to_owned(),
            vec![("o".to_owned(), ReleaseMode::Always)]
        )]
    );
    assert_eq!(at(&statement_after(g, 3, 9).after), ("entry".to_owned(), 4));
}

/// A7, on the two forms no test bound (VERIFY-26, F1): the header of an
/// `unless` and the header of a conditional expression are statements of
/// their own, with the span of their condition and the entry of the terminator
/// of the block of that condition as `after`, where a last use in them is
/// released.
#[test]
fn the_header_of_unless_and_of_a_conditional_expression_are_statements_of_their_own_a7() {
    // `unless`: the header is read there and the owner is rebound in both
    // arms, so the analysis releases the first block before the branch and
    // the second after its last read.
    let translated = translate_ok(UNLESS, "unless");
    let u = published(&translated, "u");
    assert_eq!(
        sites(u),
        vec![
            ("o".to_owned(), "3:13".to_owned(), ReleaseMode::Always),
            ("o".to_owned(), "7:14".to_owned(), ReleaseMode::Always)
        ]
    );
    assert!(u.analysis.implicit_releases.is_empty());
    let header = statement_after(u, 3, 13);
    assert_eq!(
        (
            header.start.line,
            header.start.column,
            header.end.line,
            header.end.column
        ),
        (3, 12, 3, 19)
    );
    assert_eq!(at(&header.at), ("entry".to_owned(), 1));
    assert_eq!(at(&header.after), ("entry".to_owned(), 4));
    // The `unless` keyword is outside the header: the whole statement, whose
    // `after` is the entry of the merge block.
    let whole = statement_after(u, 3, 5);
    assert_eq!((whole.start.line, whole.start.column), (3, 5));
    assert_eq!(at(&whole.after), ("b3".to_owned(), 0));

    // The conditional expression: its header is published by the same
    // function as the header of an `if`, before its branch; the owner has no
    // other read, so its one site is there.
    let translated = translate_ok(CONDITIONAL, "conditional");
    let e = published(&translated, "e");
    assert_eq!(
        sites(e),
        vec![("o".to_owned(), "3:19".to_owned(), ReleaseMode::Always)]
    );
    let header = statement_after(e, 3, 19);
    assert_eq!(
        (
            header.start.line,
            header.start.column,
            header.end.line,
            header.end.column
        ),
        (3, 18, 3, 25)
    );
    assert_eq!(at(&header.at), ("entry".to_owned(), 1));
    assert_eq!(at(&header.after), ("entry".to_owned(), 4));
}

/// VERIFY-24, F4.2: a value of another kind assigned to an owner is refused
/// by name, with the position of the assignment.
#[test]
fn a_value_of_another_kind_assigned_to_an_owner_is_refused_by_name() {
    refused_at(
        "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    o = 5\n    return *o\n",
        "int",
        "an owner holds a block of the explicit domain alone",
        3,
        5,
    );
    refused_at(
        "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    let v = 5\n    o = v\n    return *o\n",
        "local",
        "an owner holds a block of the explicit domain alone",
        4,
        5,
    );
    refused_at(
        "fn f(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
         if c\n        \
         o = c\n    \
         return *o\n",
        "arm",
        "an owner holds a block of the explicit domain alone",
        4,
        9,
    );
}

/// VERIFY-24, F3: `own o` without a type holds `int`; the refusal of a
/// block of another element type names the default.
#[test]
fn an_owner_declared_without_a_type_holds_int_and_says_so() {
    refused_at(
        "fn f() mem explicit -> int:\n    own o\n    o = alloc float(2.0)\n    return *o\n",
        "default",
        "which holds `int`",
        3,
        5,
    );
    let translated = translate_ok(
        "fn f() mem explicit -> int:\n    own o\n    o = alloc int(7)\n    return *o\n\n? f()\n",
        "default",
    );
    let f = published(&translated, "f");
    assert_eq!(f.owners[0].element, azro_ir::Type::Int);
    assert_eq!(f.owners[0].name, "o");
}

/// TYPES-12: a `release(v)` where `v` holds no block is refused with the
/// position of its argument. The translation refuses it by name before the
/// analysis reads the body; the analysis refuses the same facts by itself
/// with `E-MEM-ACCESS`, so the day the translation lets them through, the
/// program is still refused, through the ownership channel.
#[test]
fn a_release_of_a_local_that_holds_no_block_is_refused_with_a_position() {
    refused_at(
        "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    let r = &o\n    \
         release(r)\n    return *o\n",
        "reference",
        "`release(r)`, where `r` is not an owner declared with `own`",
        4,
        13,
    );
    refused_at(
        "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    let v = 1\n    \
         release(v)\n    return *o\n",
        "copy",
        "`release(v)`, where `v` is not an owner declared with `own`",
        4,
        13,
    );
    // The analysis alone, on the same facts.
    let mut b = azro_ownership::BodyBuilder::new("f", "f.az");
    let o = b.local("o", LocalKind::Owner, Position::new(2, 5));
    let r = b.local("r", LocalKind::SharedRef, Position::new(3, 9));
    b.init(Place::local(o), Position::new(2, 9));
    b.shared_borrow(r, Place::local(o), Position::new(3, 9));
    b.release(Place::local(r), Position::new(4, 13));
    b.return_(Operand::None, Position::new(5, 5));
    let analysis = azro_ownership::analyze(&b.finish(Position::new(6, 1)));
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.diagnostics[0].position, Position::new(4, 13));
    assert!(
        analysis.diagnostics[0]
            .message
            .contains("`r` holds no block"),
        "{}",
        analysis.diagnostics[0].message
    );
}

#[test]
fn an_ordinary_file_publishes_no_explicit_function() {
    let translated = translate_ok(
        "fn twice(x: int) -> int:\n    x + x\n\n? twice(2)\n",
        "twice",
    );
    assert!(translated.explicit.is_empty());
    assert_eq!(translated.module.functions.len(), 2);
}

// ----- the repairs of LANG-14 (AZ-0145): the decisions (222) and (226) -----

/// A call by name with no argument inside a `mem explicit` function is a
/// call like any other (F-T17-3 of TYPES-17; the decision (222)).
/// `release_call` read `args[0]` before it counted the arguments, and the
/// translation panicked on every call without an argument. A callee of the
/// file that takes no parameter translates, as it does in an ordinary
/// function; a name that is no function of the file is refused by name, as
/// an ordinary function refuses it; `release` without its one argument is
/// no release, and its call is refused like any call of an unknown name.
#[test]
fn a_call_by_name_with_no_argument_inside_a_mem_explicit_function_is_decided_like_any_call() {
    // The reproducer of F-T17-3: `g` is a function of the file with no
    // parameter; the call translates and the function is published.
    let reproducer = "fn g() -> int:\n    return 1\nfn f() mem explicit -> int:\n    let a = g()\n    return a\n";
    let translated = translate_ok(reproducer, "reproducer");
    assert!(
        translated.explicit.contains_key("f"),
        "the function is published"
    );
    assert!(
        !translated.explicit.contains_key("g"),
        "`g` is an ordinary function"
    );

    // A name that is no function of the file: refused by name, inside a
    // `mem explicit` function as inside an ordinary one, at the same place.
    let unknown = "a call of `g`, which is not a function of the file";
    refused_at(
        "fn f() mem explicit -> int:\n    let a = g()\n    return a\n",
        "explicit-unknown",
        unknown,
        2,
        13,
    );
    refused_at(
        "fn f() -> int:\n    let a = g()\n    return a\n",
        "ordinary-unknown",
        unknown,
        2,
        13,
    );
    // `release` with no argument and with two: never the release, which
    // takes one owner, but a call of a name that is no function of the
    // file, at the statement.
    for (name, source, line) in [
        (
            "release-none",
            "fn f() mem explicit -> int:\n    release()\n    return 1\n",
            2,
        ),
        (
            "release-two",
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    \
             release(o, o)\n    return *o\n",
            3,
        ),
    ] {
        refused_at(
            source,
            name,
            "a call of `release`, which is not a function of the file",
            line,
            5,
        );
    }
    // A call with no argument as the statement of a `release` site, and as
    // the value of a `return`: decided, never a panic.
    translate_ok(
        "fn g() -> int:\n    return 1\nfn f() mem explicit -> int:\n    own o = alloc int(1)\n    \
         g()\n    return *o\n",
        "statement",
    );
    translate_ok(
        "fn g() -> int:\n    return 1\nfn f() mem explicit -> int:\n    return g()\n",
        "returned",
    );
}

/// The identifier of the refusal of a managed object inside a `mem explicit`
/// function, as the diagnostics of the translation carry it.
const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// A `mem explicit` function creates no managed object (AZ-0145; the
/// decision (226) of the Director, on the mandate of the owner: no work of
/// the collector on the call path of an explicit program; V39-1 of
/// VERIFY-39). The concatenation of two strings builds a string on the
/// managed heap, through the services R18 and R19: it is refused by name
/// in a binding, as an argument of a call, in a `?`, and as an augmented
/// assignment; the file is refused and nothing is produced for it.
#[test]
fn a_concatenation_inside_a_mem_explicit_function_is_refused_by_name() {
    for (name, source, line, column) in [
        (
            "binding",
            "fn f() mem explicit:\n    let s = \"a\" + \"b\"\n    ? s\n",
            2,
            13,
        ),
        (
            "print",
            "fn f() mem explicit:\n    print(\"a\" + \"b\")\n",
            2,
            11,
        ),
        (
            "question",
            "fn f() mem explicit:\n    ? \"a\" + \"b\"\n",
            2,
            7,
        ),
        (
            "augmented",
            "fn f() mem explicit:\n    let s = \"a\"\n    s += \"b\"\n",
            3,
            5,
        ),
        (
            "chain",
            "fn f() mem explicit:\n    let s = \"a\" + \"b\" + \"c\"\n",
            2,
            13,
        ),
    ] {
        // The diagnostic names the construct, the rule and the identifier.
        refused_at(source, name, "E-MEM-MANAGED", line, column);
        let diagnostics = refusals(source, name);
        assert_eq!(diagnostics.len(), 1, "{name}: {diagnostics:?}");
        let message = &diagnostics[0].3;
        for part in [
            "the concatenation of two strings",
            "a `mem explicit` function creates no managed object",
            MEM_MANAGED,
        ] {
            assert!(
                message.contains(part),
                "{name}: {message:?} does not name {part:?}"
            );
        }
        // The native entry fails closed: no module for the file, and the one
        // diagnostic of the refusal.
        let module = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            translate_module(&module, name, source).expect_err("the native entry refuses the file");
        assert_eq!(diagnostics.len(), 1, "{name}: {diagnostics:?}");
        assert_eq!(diagnostics[0].function, "f", "{name}");
        assert_eq!(
            (diagnostics[0].line, diagnostics[0].column),
            (line, column),
            "{name}"
        );
    }
}

/// An ordinary function still concatenates: the refusal is that of the
/// explicit domain alone. The module body concatenates too.
#[test]
fn an_ordinary_function_still_concatenates() {
    let translated = translate_ok(
        "fn f():\n    let s = \"a\" + \"b\"\n    ? s\n\n? \"a\" + \"b\"\n",
        "ordinary",
    );
    assert!(translated.explicit.is_empty());
    let concatenations = |name: &str| {
        translated
            .module
            .functions
            .iter()
            .filter(|function| function.name.as_str() == name)
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instrs)
            .filter(|instruction| {
                matches!(
                    instruction.op,
                    azro_ir::Op::DynBinop {
                        op: azro_ir::OperatorCode::Add,
                        ..
                    }
                )
            })
            .count()
    };
    assert_eq!(concatenations("f"), 1, "the function `f` concatenates");
    assert_eq!(
        concatenations(azro_verify_pipeline::MODULE_BODY),
        1,
        "the module body concatenates"
    );
}
