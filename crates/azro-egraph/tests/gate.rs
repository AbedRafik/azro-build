//! The gate: a candidate is installed only behind a record that says PASS
//! for exactly that input and that candidate, from the authority, for this
//! version of the pass and of its rule table; anything else keeps the last
//! verified region.

#![forbid(unsafe_code)]

use azro_egraph::gate::{
    AUTHORITY, PASS_NAME, PASS_VERSION, Refusal, ValidationRecord, Verdict, apply,
};
use azro_egraph::pass::{Limits, Outcome, Policy, rewrite};
use azro_egraph::rules::RULE_TABLE_VERSION;
use azro_egraph::term::{BinOp, Instr, Node, Region, Ty};

fn region(instrs: Vec<Node<Instr>>, root: Instr) -> Region {
    Region {
        inputs: vec![Ty::Int],
        instrs,
        roots: vec![root],
    }
}

/// `x * 1`: the pass rewrites it to `x`.
fn input() -> Region {
    region(
        vec![
            Node::Input(0),
            Node::ConstInt(1),
            Node::Binary {
                op: BinOp::IMul,
                lhs: 0,
                rhs: 1,
            },
        ],
        2,
    )
}

fn run_pass(input: &Region) -> Outcome {
    rewrite(input, &Limits::PROPOSED, &Policy::PROPOSED).expect("the region is valid")
}

fn make_record(input: &Region, outcome: &Outcome, verdict: Verdict) -> ValidationRecord {
    ValidationRecord::new(verdict, "0.1.0", input, outcome)
}

#[test]
fn a_record_that_says_pass_installs_the_candidate() {
    let input = input();
    let outcome = run_pass(&input);
    assert!(outcome.rewritten);
    let decision = apply(
        &input,
        &outcome,
        &make_record(&input, &outcome, Verdict::Pass),
    );
    assert!(decision.installed, "{:?}", decision.refusal);
    assert_eq!(decision.region, outcome.candidate);
    assert_eq!(decision.region, region(vec![Node::Input(0)], 0));
}

#[test]
fn a_record_that_does_not_say_pass_keeps_the_verified_region() {
    let input = input();
    let outcome = run_pass(&input);
    for verdict in [Verdict::Fail, Verdict::Inconclusive] {
        let decision = apply(&input, &outcome, &make_record(&input, &outcome, verdict));
        assert!(!decision.installed);
        assert_eq!(decision.refusal, Some(Refusal::Verdict(verdict)));
        assert_eq!(decision.region, input);
    }
}

#[test]
fn a_record_of_another_authority_version_input_or_candidate_is_refused() {
    let input = input();
    let outcome = run_pass(&input);
    let other = region(vec![Node::Input(0), Node::ConstInt(2)], 1);

    let mut record = make_record(&input, &outcome, Verdict::Pass);
    record.checker = PASS_NAME.to_owned();
    let decision = apply(&input, &outcome, &record);
    assert_eq!(decision.refusal, Some(Refusal::Checker));
    assert_eq!(decision.region, input);

    let mut record = make_record(&input, &outcome, Verdict::Pass);
    record.pass_version = "0.0.0".to_owned();
    assert_eq!(
        apply(&input, &outcome, &record).refusal,
        Some(Refusal::PassVersion)
    );

    let mut record = make_record(&input, &outcome, Verdict::Pass);
    record.rule_table_version = RULE_TABLE_VERSION + 1;
    assert_eq!(
        apply(&input, &outcome, &record).refusal,
        Some(Refusal::RuleTableVersion)
    );

    // A PASS for another input does not install this candidate.
    let record = make_record(&other, &outcome, Verdict::Pass);
    let decision = apply(&input, &outcome, &record);
    assert_eq!(decision.refusal, Some(Refusal::Input));
    assert_eq!(decision.region, input);

    // A PASS for another candidate, made on the same input, does not install
    // this one.
    let kept = run_pass(&other);
    let mut record = make_record(&input, &kept, Verdict::Pass);
    record.input = input.clone();
    let decision = apply(&input, &outcome, &record);
    assert_eq!(decision.refusal, Some(Refusal::Candidate));
    assert_eq!(decision.region, input);

    // The verified region is the one that stays, whatever the candidate.
    let record = make_record(&input, &outcome, Verdict::Fail);
    let decision = apply(&other, &outcome, &record);
    assert!(!decision.installed);
    assert_eq!(decision.region, other);
}

#[test]
fn a_verdict_is_read_from_its_name_only() {
    assert_eq!(Verdict::parse("PASS"), Some(Verdict::Pass));
    assert_eq!(Verdict::parse("FAIL"), Some(Verdict::Fail));
    assert_eq!(Verdict::parse("INCONCLUSIVE"), Some(Verdict::Inconclusive));
    for name in ["pass", "Pass", "PASS ", "", "OK", "0"] {
        assert_eq!(Verdict::parse(name), None, "{name:?} read as a verdict");
    }
    assert_eq!(Verdict::Pass.as_str(), "PASS");
    assert_eq!(AUTHORITY, "azro-verify-kernel");
    assert_eq!(PASS_NAME, "azro-egraph");
    assert!(!PASS_VERSION.is_empty());
}

#[test]
fn an_unrewritten_outcome_installs_nothing_new() {
    let input = region(vec![Node::Input(0)], 0);
    let outcome = run_pass(&input);
    assert!(!outcome.rewritten);
    assert_eq!(outcome.candidate, input);
    let decision = apply(
        &input,
        &outcome,
        &make_record(&input, &outcome, Verdict::Pass),
    );
    assert!(decision.installed);
    assert_eq!(decision.region, input);
    let decision = apply(
        &input,
        &outcome,
        &make_record(&input, &outcome, Verdict::Inconclusive),
    );
    assert!(!decision.installed);
    assert_eq!(decision.region, input);
}
