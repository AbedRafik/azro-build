//! The tests of the pipeline: one per line of item 8 of the brief, and the
//! treatment of a call within the file and of an `unsafe contract` clause.

use std::fs;
use std::path::PathBuf;

use azro_analysis::corpus::{EntryDraft, digest_of, hex_bytes};
use azro_analysis::edition::Edition;
use azro_analysis::verified::Profile;
use azro_analysis::vocabulary::{Outcome, Property};
use azro_verify_kernel::{Expr, Kernel, Term, Weight, le};
use azro_verify_pipeline::{FileReport, verify_module};

fn pipe_report(source: &str) -> FileReport {
    pipe_report_with(source, &Edition::Core)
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

const PIPE_HOLDS: &str =
    "fn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n";

const PIPE_FALSE: &str =
    "fn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n";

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
fn the_scope_covers_every_function_of_the_file() {
    // Under `int`, the overflow of the first function, which carries no
    // clause, is an obligation of the file.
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

    // Activated by its clause alone, the file is verified under `all`: the
    // first function is in the scope and the overflow is not an obligation.
    let by_clause = PIPE_SCOPE.replace(
        "@verify memory, init, bounds, contracts, unsafe, int\n\n",
        "",
    );
    let report = pipe_report(&by_clause);
    assert!(report.is_verified());
    assert!(!report.profiles.contains(&Profile::Int));
    assert!(
        report
            .findings()
            .iter()
            .any(|finding| finding.function == "@wrap"),
        "{}",
        pipe_lines(&report)
    );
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
    assert_eq!(failed[0].position.map(|loc| loc.line), Some(3));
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
    let source = "fn total(n: int) -> int:\n    ensures result >= 0\n    let s = 0\n    let i = 0\n    while i < n:\n        s = s + i\n        i = i + 1\n    s\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    let diagnostic = &report.diagnostics[0];
    assert_eq!(diagnostic.function, "total");
    assert_eq!(diagnostic.line, 5);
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
    let source = "fn inc(x: int) -> int:\n    requires x > \"one\"\n    x + 1\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1);
    assert_eq!(report.diagnostics[0].line, 2);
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
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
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
    // No function of another file is translated or verified.
    assert!(
        report
            .findings()
            .iter()
            .all(|finding| finding.function == "@twice"),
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

    // The verdicts are those of the Core edition: the synthesis decides,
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
}

#[test]
fn true_division_is_outside_the_fragment() {
    // `/` is the true division: `1 / 2` is `0.5`. No integer model may stand
    // for it, or a false clause would be proved.
    let source = "fn half(a: int) -> int:\n    ensures result == 0\n    a / 2\n";
    let report = pipe_report(source);
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert!(
        report.diagnostics[0].message.contains("`/`"),
        "{}",
        report.diagnostics[0].message
    );
    assert!(!report.artifact_permitted);

    // `//` is the floor division: it is in the fragment.
    let source =
        "fn half(a: int) -> int:\n    requires a >= 0\n    ensures result <= a\n    a // 2\n";
    let report = pipe_report(source);
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
}

#[test]
fn a_parameter_is_never_assigned() {
    // A parameter named in `ensures` has one value only when nothing assigns
    // it: an assignment, an augmented assignment or a shadowing `let` leaves
    // the fragment.
    for source in [
        "fn next(x: int) -> int:\n    ensures result == x + 1\n    x = x + 1\n    x\n",
        "fn next(x: int) -> int:\n    ensures result == x + 1\n    x += 1\n    x\n",
        "fn next(x: int) -> int:\n    ensures result == x + 1\n    let x = x + 1\n    x\n",
    ] {
        let report = pipe_report(source);
        assert_eq!(report.diagnostics.len(), 1, "{source}");
        assert!(
            report.diagnostics[0].message.contains("parameter"),
            "{}",
            report.diagnostics[0].message
        );
        assert!(!report.artifact_permitted);
    }
}

#[test]
fn a_function_with_ensures_returns_a_value_on_every_path() {
    let bare =
        "fn sign(x: int) -> int:\n    ensures result == 1\n    if x < 0:\n        return\n    1\n";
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

    let falls_off =
        "fn sign(x: int) -> int:\n    ensures result == 1\n    if x < 0:\n        return 1\n";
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
