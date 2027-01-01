//! The tests of item 9 of the brief.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, ValueId,
};
use azro_ownership::{Body, BodyBuilder, LocalKind, Operand, Position};
use azro_verify_kernel::{Kernel, Term, Weight};

use azro_analysis::contract::{Clause, Contract, ContractExpr};
use azro_analysis::corpus::{Corpus, EntryDraft, Rejection, digest_of, hex_bytes};
use azro_analysis::edition::Edition;
use azro_analysis::ordinary::{OrdinaryOptions, analyze_ordinary, analyze_ordinary_with};
use azro_analysis::paths::{self, AtReturn, LOOP};
use azro_analysis::synth::Prover;
use azro_analysis::verified::{
    FileVerdict, FunctionInput, ParameterFacts, Profile, VerifiedFile, verify_file,
};
use azro_analysis::vocabulary::{Evidence, Finding, Limit, Outcome, Property};
use azro_verify_kernel::{Expr, le};

fn v(name: &str) -> ValueId {
    ValueId::new(name.to_string())
}

fn label(name: &str) -> Label {
    Label::new(name.to_string())
}

fn at(line: u32) -> SourceLoc {
    SourceLoc::new(line, 1)
}

fn param(name: &str, ty: Type) -> Param {
    Param { name: v(name), ty }
}

fn int_param(name: &str) -> Param {
    param(name, Type::Int)
}

fn instr(result: Option<&str>, op: Op, line: u32) -> Instruction {
    Instruction {
        result: result.map(v),
        ty: None,
        op,
        loc: at(line),
    }
}

fn constant(result: &str, c: i64, line: u32) -> Instruction {
    instr(Some(result), Op::ConstInt(c), line)
}

fn binary(result: &str, op: BinaryOp, lhs: &str, rhs: &str, line: u32) -> Instruction {
    instr(
        Some(result),
        Op::Binary {
            op,
            lhs: v(lhs),
            rhs: v(rhs),
        },
        line,
    )
}

fn block(name: &str, params: Vec<Param>, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: label(name),
        params,
        instrs,
        term,
    }
}

fn jump(target: &str, args: Vec<ValueId>, line: u32) -> Terminator {
    Terminator::Jump {
        target: label(target),
        args,
        loc: at(line),
    }
}

fn ret(value: Option<&str>, line: u32) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(line),
    }
}

fn branch_with(
    cond: &str,
    then: &str,
    then_args: Vec<ValueId>,
    else_: &str,
    else_args: Vec<ValueId>,
    line: u32,
) -> Terminator {
    Terminator::Br {
        cond: v(cond),
        then_edge: Edge {
            target: label(then),
            args: then_args,
        },
        else_edge: Edge {
            target: label(else_),
            args: else_args,
        },
        loc: at(line),
    }
}

fn branch(cond: &str, then: &str, else_: &str, args: Vec<ValueId>, line: u32) -> Terminator {
    Terminator::Br {
        cond: v(cond),
        then_edge: Edge {
            target: label(then),
            args: args.clone(),
        },
        else_edge: Edge {
            target: label(else_),
            args,
        },
        loc: at(line),
    }
}

fn function(name: &str, params: Vec<Param>, blocks: Vec<Block>) -> Function {
    let mut blocks = blocks;

    if let Some(first) = blocks.first_mut() {
        first.params.clear();
    }

    Function {
        name: FnName::new(name.to_string()),
        params: params.clone(),
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

fn module(functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "analysis tests".to_string(),
        slots: Vec::new(),
        functions,
    }
}

fn clause(line: u32, expr: ContractExpr) -> Clause {
    Clause {
        position: at(line),
        expr,
    }
}

fn contract(requires: Vec<ContractExpr>, ensures: Vec<ContractExpr>) -> Contract {
    Contract {
        requires: requires
            .into_iter()
            .enumerate()
            .map(|(i, e)| clause(100 + i as u32, e))
            .collect(),
        ensures: ensures
            .into_iter()
            .enumerate()
            .map(|(i, e)| clause(200 + i as u32, e))
            .collect(),
    }
}

fn contracts_file<'a>(functions: Vec<FunctionInput<'a>>, edition: &'a Edition) -> VerifiedFile<'a> {
    VerifiedFile::new(functions, edition).with_profile(Profile::Contracts)
}

fn outcome_of(findings: &[Finding], property: Property, line: u32) -> Option<&Outcome> {
    findings
        .iter()
        .find(|f| {
            f.property == property
                && f.position
                    .is_some_and(|p| p.to_string() == at(line).to_string())
        })
        .map(|f| &f.outcome)
}

fn is_unknown(outcome: &Outcome, part: &str) -> bool {
    match outcome {
        Outcome::Unknown { limit } => limit.describe().contains(part),
        _ => false,
    }
}

/// A representative path of the analysis on one parameter, `x` (index 0),
/// at the arbitrary value -8 the search chose (AZ-0202): the path a
/// violation is reported on, as a message names it.
const X_AT_AN_ARBITRARY_VALUE: &str = "a representative path of the analysis (the parameter `x` \
     (index 0) at the arbitrary value -8, chosen by the analysis to reach the path, not a value \
     of the program)";
/// A representative path of the analysis on one parameter, `x` (index 0),
/// at the arbitrary value 5 the search chose on the path `x >= 5` of
/// `shifted` (AZ-0202): the first value of its search from -8 that reaches
/// the path.
const X_ABOVE_AT_AN_ARBITRARY_VALUE: &str = "a representative path of the analysis (the \
     parameter `x` (index 0) at the arbitrary value 5, chosen by the analysis to reach the path, \
     not a value of the program)";
/// A representative path of the analysis of a function without a parameter
/// (AZ-0202): whatever the values of the program, the path is taken.
const WITHOUT_A_PARAMETER: &str = "a representative path of the analysis (without a parameter: whatever the values of the \
     program, the path is taken)";

/// `f(%x)`: `%c = const 2; %d = ifloor_div x, c; ret d`.
fn divide_by(divisor: &str, value: i64, name: &str) -> Function {
    let entry = block(
        "entry",
        vec![int_param("x")],
        vec![
            constant("k", value, 1),
            binary("d", BinaryOp::IFloorDiv, "x", divisor, 2),
        ],
        ret(Some("d"), 3),
    );
    function(name, vec![int_param("x")], vec![entry])
}

fn divisor_proven_violated_and_unknown() {
    let proven = analyze_ordinary(&divide_by("k", 2, "proven"));
    assert!(matches!(
        outcome_of(&proven, Property::Int, 2),
        Some(Outcome::Proven { .. })
    ));
    assert_eq!(proven.len(), 1);

    let violated = analyze_ordinary(&divide_by("k", 0, "violated"));
    let Some(Outcome::Violation { diagnostic }) = outcome_of(&violated, Property::Int, 2) else {
        panic!("a divisor equal to 0 must be a violation, got {violated:?}");
    };
    assert_eq!(diagnostic.code, "AZ-V-DIV-ZERO");
    assert!(
        diagnostic.message.contains("certificate"),
        "{}",
        diagnostic.message
    );
    // AZ-0202: the path is a representative path of the analysis. The
    // parameter is named as the analysis knows it (the name `x` of the IR),
    // and its number is an arbitrary value the search chose to reach the
    // path: never a value of the program.
    assert!(
        diagnostic.message.starts_with(&format!(
            "division by zero: {X_AT_AN_ARBITRARY_VALUE} reaches the instruction; certificate "
        )),
        "{}",
        diagnostic.message
    );
    assert!(
        diagnostic.message.ends_with(") checked by the kernel"),
        "{}",
        diagnostic.message
    );
    assert!(
        !diagnostic.message.contains("the path with"),
        "{}",
        diagnostic.message
    );

    let unknown = analyze_ordinary(&function(
        "unknown",
        vec![int_param("x"), int_param("y")],
        vec![block(
            "entry",
            vec![int_param("x"), int_param("y")],
            vec![binary("d", BinaryOp::IFloorDiv, "x", "y", 5)],
            ret(Some("d"), 6),
        )],
    ));
    assert!(is_unknown(
        outcome_of(&unknown, Property::Int, 5).unwrap(),
        "no certificate"
    ));
}

/// The divisor is a parameter, but the path that divides excludes 0: two
/// certificates, one per path.
fn divisor_proven_on_every_path_by_certificates() {
    let f = function(
        "guarded",
        vec![int_param("x"), int_param("y")],
        vec![
            block(
                "entry",
                vec![int_param("x"), int_param("y")],
                vec![
                    constant("zero", 0, 1),
                    binary("t", BinaryOp::IEq, "y", "zero", 2),
                ],
                branch("t", "zero_path", "divide", vec![], 3),
            ),
            block("zero_path", vec![], vec![], ret(Some("zero"), 4)),
            block(
                "divide",
                vec![],
                vec![binary("d", BinaryOp::IFloorDiv, "x", "y", 5)],
                ret(Some("d"), 6),
            ),
        ],
    );
    let findings = analyze_ordinary(&f);
    assert_eq!(findings.len(), 1, "{findings:?}");
    match &findings[0].outcome {
        Outcome::Proven {
            evidence: Evidence::Set(parts),
        } => {
            assert_eq!(parts.len(), 2, "{parts:?}");
            assert!(
                parts
                    .iter()
                    .all(|p| matches!(p, Evidence::Certificate { .. }))
            );
        }
        other => panic!("expected PROVEN by two certificates, got {other:?}"),
    }
}

fn overflow_proven_violated_and_unknown() {
    let proven = analyze_ordinary(&function(
        "sum",
        vec![],
        vec![block(
            "entry",
            vec![],
            vec![
                constant("a", 1, 1),
                constant("b", 2, 2),
                binary("c", BinaryOp::IAdd, "a", "b", 3),
            ],
            ret(Some("c"), 4),
        )],
    ));
    assert!(matches!(
        outcome_of(&proven, Property::Int, 3),
        Some(Outcome::Proven { .. })
    ));

    let violated = analyze_ordinary(&function(
        "overflow",
        vec![],
        vec![block(
            "entry",
            vec![],
            vec![
                constant("m", i64::MAX, 1),
                constant("one", 1, 2),
                binary("c", BinaryOp::IAdd, "m", "one", 3),
            ],
            ret(Some("c"), 4),
        )],
    ));
    let Some(Outcome::Violation { diagnostic }) = outcome_of(&violated, Property::Int, 3) else {
        panic!("a sum beyond the range of int must be a violation, got {violated:?}");
    };
    assert_eq!(diagnostic.code, "AZ-V-INT-OVERFLOW");
    // AZ-0202: the function has no parameter, so the path is taken whatever
    // the values of the program; the message says so.
    assert!(
        diagnostic.message.starts_with(&format!(
            "integer overflow: {WITHOUT_A_PARAMETER} reaches the instruction; certificate "
        )),
        "{}",
        diagnostic.message
    );
    assert!(
        !diagnostic.message.contains("no parameter"),
        "{}",
        diagnostic.message
    );

    // A sum of two parameters no fact bounds: UNKNOWN before, while the probe
    // pinned one parameter and set the other at 0; now its fault sits at a
    // pair of bounds (AZ-0214, the decision (570)).
    let sum = analyze_ordinary(&function(
        "may_wrap",
        vec![int_param("x"), int_param("y")],
        vec![block(
            "entry",
            vec![int_param("x"), int_param("y")],
            vec![binary("c", BinaryOp::IAdd, "x", "y", 3)],
            ret(Some("c"), 4),
        )],
    ));
    let Outcome::Violation { diagnostic } = outcome_of(&sum, Property::Int, 3).unwrap() else {
        panic!(
            "a sum of two unbounded parameters is a violation, got {:?}",
            outcome_of(&sum, Property::Int, 3)
        )
    };
    assert_eq!(diagnostic.code, "AZ-V-INT-OVERFLOW");
    assert!(
        diagnostic.message.contains(
            "the parameter `x` (index 0) at the arbitrary value 9223372036854775807 and the parameter `y` (index 1) at the arbitrary value 9223372036854775807"
        ),
        "{}",
        diagnostic.message
    );

    let product = analyze_ordinary(&function(
        "square",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![binary("c", BinaryOp::IMul, "x", "x", 3)],
            ret(Some("c"), 4),
        )],
    ));
    assert!(matches!(
        outcome_of(&product, Property::Int, 3),
        Some(Outcome::Unknown {
            limit: Limit::Nonlinear
        })
    ));
}

/// `clamp(%x)`: `%x` when it is below 10, else 10.
fn clamp() -> Function {
    function(
        "clamp",
        vec![int_param("x")],
        vec![
            block(
                "entry",
                vec![int_param("x")],
                vec![
                    constant("ten", 10, 1),
                    binary("t", BinaryOp::ILt, "x", "ten", 2),
                ],
                branch("t", "below", "above", vec![], 3),
            ),
            block("below", vec![], vec![], ret(Some("x"), 4)),
            block("above", vec![], vec![], ret(Some("ten"), 5)),
        ],
    )
}

fn ensures_is_proven_on_a_two_branch_function() {
    let edition = Edition::default();
    let clamp_function = clamp();
    let file = contracts_file(
        vec![FunctionInput::new(
            &clamp_function,
            contract(
                vec![],
                vec![ContractExpr::le(
                    ContractExpr::result(),
                    ContractExpr::int(10),
                )],
            ),
        )],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(verdict.is_pass(), "{}", verdict.describe());
    let ensures = verdict
        .findings()
        .iter()
        .find(|f| {
            f.position
                .is_some_and(|p| p.to_string() == at(200).to_string())
        })
        .expect("the ensures clause has a finding");
    match &ensures.outcome {
        Outcome::Proven {
            evidence: Evidence::Set(parts),
        } => assert_eq!(parts.len(), 2, "one certificate per normal exit"),
        other => panic!("expected PROVEN by two certificates, got {other:?}"),
    }
}

fn ensures_false_is_a_violation_with_a_certificate() {
    let edition = Edition::default();
    let f = function(
        "identity",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![],
            ret(Some("x"), 1),
        )],
    );
    let file = contracts_file(
        vec![FunctionInput::new(
            &f,
            contract(vec![], vec![ContractExpr::bool_(false)]),
        )],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass());
    assert_eq!(verdict.failed().len(), 1, "{}", verdict.describe());
    let Outcome::Violation { diagnostic } = &verdict.failed()[0].outcome else {
        panic!("expected a violation, got {:?}", verdict.failed()[0]);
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

fn nonlinear_obligations_are_unknown() {
    let edition = Edition::default();
    let square = function(
        "square",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![binary("r", BinaryOp::IMul, "x", "x", 1)],
            ret(Some("r"), 2),
        )],
    );
    let zero = function(
        "zero",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![constant("z", 0, 1)],
            ret(Some("z"), 2),
        )],
    );
    let product = ContractExpr::mul(ContractExpr::param(0), ContractExpr::param(0));
    let file = contracts_file(
        vec![
            FunctionInput::new(
                &square,
                contract(
                    vec![],
                    vec![ContractExpr::eq(ContractExpr::result(), product.clone())],
                ),
            ),
            FunctionInput::new(
                &zero,
                contract(
                    vec![],
                    vec![ContractExpr::eq(ContractExpr::result(), product)],
                ),
            ),
        ],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass());
    assert_eq!(verdict.failed().len(), 2, "{}", verdict.describe());
    assert!(
        verdict.failed().iter().all(|f| {
            matches!(
                &f.outcome,
                Outcome::Unknown {
                    limit: Limit::Nonlinear
                }
            )
        }),
        "{}",
        verdict.describe()
    );
}

fn zero_steps_never_pass() {
    let edition = Edition::default();
    let clamp_function = clamp();
    let mut file = contracts_file(
        vec![FunctionInput::new(
            &clamp_function,
            contract(
                vec![],
                vec![ContractExpr::le(
                    ContractExpr::result(),
                    ContractExpr::int(10),
                )],
            ),
        )],
        &edition,
    );
    file.options.steps = 0;
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass(), "a budget of zero steps must never pass");
    assert!(verdict.failed().iter().all(|f| matches!(
        &f.outcome,
        Outcome::Unknown {
            limit: Limit::Budget(_)
        }
    )));

    let options = OrdinaryOptions {
        steps: 0,
        ..OrdinaryOptions::default()
    };
    let findings = analyze_ordinary_with(&divide_by("x", 0, "zero_budget"), &options);
    assert!(
        findings
            .iter()
            .all(|f| !matches!(f.outcome, Outcome::Proven { .. })),
        "{findings:?}"
    );
}

fn forged_certificate_is_refused_by_the_kernel() {
    let ctx = azro_analysis::contract::context(&[Type::Int]);
    let mut prover = Prover::new(1_000, None);
    // A proof of `true` offered for `v0 <= 5`: the kernel must refuse it.
    assert!(
        prover
            .accept(
                &le(Expr::Var(0), Expr::Int(5)),
                &ctx,
                &Term::TrueI,
                "forged"
            )
            .is_none()
    );
    assert!(prover.prove(&le(Expr::Var(0), Expr::Int(5)), &ctx).is_err());
    // The same goal with the arithmetic certificate is accepted.
    let forged_weights = Term::ArithLe {
        weights: vec![Weight {
            hyp: 0,
            num: 1,
            den: 1,
        }],
    };
    assert!(
        prover
            .accept(
                &le(Expr::Var(0), Expr::Int(5)),
                &ctx,
                &forged_weights,
                "forged"
            )
            .is_none()
    );
    assert!(prover.steps_left() < 1_000);
}

fn corpus_directory() -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("corpus-test");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn le_trans_draft() -> EntryDraft {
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
    EntryDraft::new("le_trans", 3, hyps, statement, term)
}

/// Rewrites the digest of an entry whose content was changed after the
/// digest was computed.
fn with_digest_of(body: String) -> String {
    format!("{body}digest: {}\n", digest_of(&body))
}

fn corpus_valid_forged_stale_foreign_with_fallback() {
    let dir = corpus_directory();
    let draft = le_trans_draft();
    draft.write(&dir).unwrap();

    // Forged: the digest matches the content, but the proof proves `true`
    // instead of the statement.
    let text = draft.text();
    let body = text.split("digest: ").next().unwrap().to_owned();
    let forged_body = body.replace(
        &format!("proof: {}", hex_bytes(&Kernel::encode(&draft.term))),
        &format!("proof: {}", hex_bytes(&Kernel::encode(&Term::TrueI))),
    );
    assert_ne!(forged_body, body);
    fs::write(dir.join("forged.azrothm"), with_digest_of(forged_body)).unwrap();

    // Stale: written for another version of the kernel.
    let stale = EntryDraft {
        name: "le_trans_stale".to_owned(),
        kernel: "0.0.9".to_owned(),
        ..draft.clone()
    };
    stale.write(&dir).unwrap();

    // Foreign: a file of another system.
    fs::write(dir.join("notes.azrothm"), "a note, not an entry\n").unwrap();

    let corpus = Corpus::open(&dir);
    assert_eq!(corpus.names(), vec!["le_trans"], "{:?}", corpus.rejected);
    let reason = |name: &str| {
        corpus
            .rejected
            .iter()
            .find(|r| r.name.as_deref() == Some(name))
            .map(|r| r.rejection.clone())
            .unwrap_or_else(|| panic!("`{name}` must be rejected: {:?}", corpus.rejected))
    };
    assert!(matches!(reason("le_trans"), Rejection::Forged(_)));
    assert!(matches!(reason("le_trans_stale"), Rejection::Stale(_)));
    assert!(
        matches!(
            corpus
                .rejected
                .iter()
                .find(|r| r.file.ends_with("notes.azrothm"))
                .map(|r| r.rejection.clone())
                .unwrap_or_else(|| panic!("notes must be rejected")),
            Rejection::Foreign(_)
        ) || corpus
            .rejected
            .iter()
            .any(|r| r.file.ends_with("notes.azrothm")
                && matches!(r.rejection, Rejection::Foreign(_)))
    );

    // The valid entry is offered before the synthesis...
    let edition = Edition::open(&dir);
    let transitive = function(
        "transitive",
        vec![int_param("x"), int_param("y"), int_param("z")],
        vec![block(
            "entry",
            vec![int_param("x"), int_param("y"), int_param("z")],
            vec![],
            ret(Some("x"), 1),
        )],
    );
    let file = contracts_file(
        vec![FunctionInput::new(
            &transitive,
            contract(
                vec![
                    ContractExpr::le(ContractExpr::param(0), ContractExpr::param(1)),
                    ContractExpr::le(ContractExpr::param(1), ContractExpr::param(2)),
                ],
                vec![ContractExpr::le(
                    ContractExpr::result(),
                    ContractExpr::param(2),
                )],
            ),
        )],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(verdict.is_pass(), "{}", verdict.describe());
    let ensures = &verdict.findings()[verdict.findings().len() - 1];
    let described = ensures.outcome.describe();
    assert!(described.contains("corpus theorem le_trans"), "{described}");

    // ...and a goal that no entry covers falls back to the synthesis.
    let bounded = function(
        "bounded",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![
                constant("one", 1, 1),
                binary("y", BinaryOp::IAdd, "x", "one", 2),
            ],
            ret(Some("y"), 3),
        )],
    );
    let file = contracts_file(
        vec![FunctionInput::new(
            &bounded,
            contract(
                vec![ContractExpr::lt(
                    ContractExpr::param(0),
                    ContractExpr::int(5),
                )],
                vec![ContractExpr::le(
                    ContractExpr::result(),
                    ContractExpr::int(5),
                )],
            ),
        )],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(verdict.is_pass(), "{}", verdict.describe());
    let described = verdict
        .findings()
        .iter()
        .find(|f| f.position.is_some_and(|p| p.line == 200))
        .unwrap()
        .outcome
        .describe();
    assert!(
        described.contains("arithLe"),
        "the synthesis must prove it: {described}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// `count(%n)`: `%i = 0; while %i < %n { %i = %i + 1 }; ret %i`.
fn count() -> Function {
    let i = v("i");
    function(
        "count",
        vec![int_param("n")],
        vec![
            block(
                "entry",
                vec![int_param("n")],
                vec![constant("zero", 0, 1)],
                jump("head", vec![v("zero")], 2),
            ),
            block(
                "head",
                vec![int_param("i")],
                vec![binary("t", BinaryOp::ILt, "i", "n", 3)],
                branch_with("t", "body", vec![], "done", vec![i.clone()], 4),
            ),
            block(
                "body",
                vec![],
                vec![
                    constant("one", 1, 5),
                    binary("j", BinaryOp::IAdd, "i", "one", 6),
                ],
                jump("head", vec![v("j")], 7),
            ),
            block("done", vec![int_param("k")], vec![], ret(Some("k"), 8)),
        ],
    )
}

fn loop_is_unknown_with_the_construct_name() {
    let edition = Edition::default();
    let f = count();
    let file = contracts_file(
        vec![FunctionInput::new(
            &f,
            contract(
                vec![],
                vec![ContractExpr::ge(
                    ContractExpr::result(),
                    ContractExpr::int(0),
                )],
            ),
        )],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass());
    let described = verdict.failed()[0].outcome.describe();
    assert!(described.contains(LOOP), "{described}");
    assert!(
        matches!(
            &verdict.failed()[0].outcome,
            Outcome::Unknown {
                limit: Limit::AbsentInvariant(_)
            }
        ),
        "{described}"
    );

    let findings = analyze_ordinary(&f);
    assert!(
        findings
            .iter()
            .all(|f| !matches!(f.outcome, Outcome::Violation { .. }))
    );
}

fn requires_are_obligations_at_call_sites() {
    let edition = Edition::default();
    let callee = function(
        "inc",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![
                constant("one", 1, 1),
                binary("y", BinaryOp::IAdd, "x", "one", 2),
            ],
            ret(Some("y"), 3),
        )],
    );
    let caller = |name: &str| {
        function(
            name,
            vec![int_param("x")],
            vec![block(
                "entry",
                vec![int_param("x")],
                vec![instr(
                    Some("r"),
                    Op::Call {
                        callee: FnName::new("inc".to_string()),
                        args: vec![v("x")],
                        catch: None,
                    },
                    1,
                )],
                ret(Some("r"), 2),
            )],
        )
    };
    let callee_input = FunctionInput::new(
        &callee,
        contract(
            vec![ContractExpr::lt(
                ContractExpr::param(0),
                ContractExpr::int(100),
            )],
            vec![],
        ),
    );
    let bounded_caller = caller("bounded");
    let bounded = contracts_file(
        vec![
            callee_input,
            FunctionInput::new(
                &bounded_caller,
                contract(
                    vec![ContractExpr::lt(
                        ContractExpr::param(0),
                        ContractExpr::int(50),
                    )],
                    vec![],
                ),
            ),
        ],
        &edition,
    );
    let verdict = verify_file(&bounded);
    assert!(verdict.is_pass(), "{}", verdict.describe());
    let unbounded_caller = caller("unbounded");

    let unbounded = contracts_file(
        vec![
            FunctionInput::new(
                &callee,
                contract(
                    vec![ContractExpr::lt(
                        ContractExpr::param(0),
                        ContractExpr::int(100),
                    )],
                    vec![],
                ),
            ),
            FunctionInput::new(&unbounded_caller, contract(vec![], vec![])),
        ],
        &edition,
    );
    let verdict = verify_file(&unbounded);
    assert!(!verdict.is_pass(), "{}", verdict.describe());
}

fn two_thousand_blocks() {
    let mut blocks = Vec::new();
    let total = 2_000;
    for k in 0..total {
        let line = k as u32 * 3 + 1;
        let instrs = if k == 0 {
            vec![constant("a0", 0, line)]
        } else {
            vec![
                constant(&format!("c{k}"), 1, line),
                binary(
                    &format!("a{k}"),
                    BinaryOp::IAdd,
                    &format!("a{}", k - 1),
                    &format!("c{k}"),
                    line + 1,
                ),
            ]
        };
        let term = if k == total - 1 {
            ret(Some(&format!("a{}", k)), line + 2)
        } else {
            jump(&format!("b{}", k + 1), vec![], line + 2)
        };
        blocks.push(block(&format!("b{k}"), vec![], instrs, term));
    }
    let last = blocks.last_mut().unwrap();
    last.instrs.push(binary(
        "half",
        BinaryOp::IFloorDiv,
        &format!("a{}", total - 1),
        "c1",
        9_000,
    ));
    last.instrs
        .push(binary("by_x", BinaryOp::IFloorDiv, "a1", "x", 9_001));
    let f = function("chain", vec![int_param("x")], blocks);
    assert_eq!(f.blocks.len(), total);

    let start = Instant::now();
    let findings = analyze_ordinary(&f);
    let elapsed = start.elapsed();
    eprintln!(
        "2,000-block function: {} findings in {elapsed:?}",
        findings.len()
    );
    assert_eq!(
        findings.len(),
        total + 1,
        "one sum per block after the first, two divisions"
    );
    let unknown = findings
        .iter()
        .filter(|f| matches!(f.outcome, Outcome::Unknown { .. }))
        .count();
    assert_eq!(unknown, 1, "only the division by the parameter is unknown");
    assert!(
        findings
            .iter()
            .all(|f| !matches!(f.outcome, Outcome::Violation { .. }))
    );
    assert!(elapsed.as_secs() < 120, "the analysis took {elapsed:?}");
}

fn printer_and_verifier_are_unchanged() {
    let m = module(vec![clamp(), count()]);
    let before = azro_ir::printer::print_module(&m);
    let verified_before = azro_ir::verify::verify_module(&m);
    assert!(verified_before.is_ok(), "{verified_before:?}");

    let edition = Edition::default();
    for f in &m.functions {
        analyze_ordinary(f);
    }
    let file = VerifiedFile::new(
        m.functions
            .iter()
            .map(|f| {
                FunctionInput::new(
                    f,
                    contract(
                        vec![],
                        vec![ContractExpr::ge(
                            ContractExpr::result(),
                            ContractExpr::int(0),
                        )],
                    ),
                )
            })
            .collect(),
        &edition,
    );
    let _ = verify_file(&file);
    assert_eq!(before, azro_ir::printer::print_module(&m));
    assert_eq!(verified_before, azro_ir::verify::verify_module(&m));
}

fn ownership_profile() {
    let edition = Edition::default();
    let f = clamp();
    let ok = {
        let mut b = BodyBuilder::new("clamp", "f.azro");
        let a = b.local("a", LocalKind::Owner, Position::new(1, 1));
        let place = BodyBuilder::place(a);
        b.init(place.clone(), Position::new(2, 1));
        b.read(place.clone(), Position::new(3, 1));
        b.return_(Operand::None, Position::new(4, 1));
        b.finish(Position::new(5, 1))
    };
    let file = VerifiedFile::new(
        vec![FunctionInput::new(&f, contract(vec![], vec![])).with_ownership(&ok)],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(matches!(
        outcome_of(verdict.findings(), Property::Init, 0),
        Some(Outcome::Proven { .. }) | None
    ));
    assert!(matches!(
        verdict
            .findings()
            .iter()
            .find(|f| f.property == Property::Memory)
            .map(|f| &f.outcome),
        Some(Outcome::Proven { .. })
    ));

    let moved = {
        let mut b = BodyBuilder::new("moved", "f.azro");
        let a = b.local("a", LocalKind::Owner, Position::new(1, 1));
        let c = b.local("c", LocalKind::Owner, Position::new(1, 4));
        let source = BodyBuilder::place(a);
        let target = BodyBuilder::place(c);
        b.init(source.clone(), Position::new(2, 1));
        b.move_(target, source.clone(), Position::new(3, 1));
        b.read(source, Position::new(4, 1));
        b.return_(Operand::None, Position::new(5, 1));
        b.finish(Position::new(6, 1))
    };
    let body: &Body = &moved;
    let file = VerifiedFile::new(
        vec![FunctionInput::new(&f, contract(vec![], vec![])).with_ownership(body)],
        &edition,
    );
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass(), "a use after a move must fail the file");
    assert!(verdict
        .failed()
        .iter()
        .any(|f| matches!(&f.outcome, Outcome::Violation { diagnostic } if diagnostic.code.starts_with("E-MEM-"))));
}

#[test]
fn vocabulary_describes_every_outcome() {
    let finding =
        Finding::not_applicable("f", Property::Unsafe, None, "no unsafe block".to_owned());
    assert!(finding.describe().contains("NOT APPLICABLE"));
    assert_eq!(Property::ALL.len(), 6);
    assert_eq!(Property::Int.name(), "int");
    let unknown = Finding::unknown("f", Property::Int, None, Limit::Nonlinear);
    assert!(unknown.describe().contains("UNKNOWN"));
    assert!(!unknown.describe().contains("PASS"));
    let _ = clause(1, ContractExpr::int(1));
}

#[test]
fn divisor() {
    divisor_proven_violated_and_unknown();
    divisor_proven_on_every_path_by_certificates();
}

#[test]
fn overflow() {
    overflow_proven_violated_and_unknown();
}

#[test]
fn contracts() {
    ensures_is_proven_on_a_two_branch_function();
    ensures_false_is_a_violation_with_a_certificate();
    nonlinear_obligations_are_unknown();
    zero_steps_never_pass();
    requires_are_obligations_at_call_sites();
}

#[test]
fn kernel_refuses_forged_certificates() {
    forged_certificate_is_refused_by_the_kernel();
}

#[test]
fn corpus() {
    corpus_valid_forged_stale_foreign_with_fallback();
}

#[test]
fn loop_is_unknown() {
    loop_is_unknown_with_the_construct_name();
}

#[test]
fn large_function() {
    two_thousand_blocks();
}

#[test]
fn printer_and_verifier_unchanged() {
    printer_and_verifier_are_unchanged();
}

#[test]
fn ownership() {
    ownership_profile();
}

/// `all` selects every profile except `int` (proposal section 1.4), and a
/// file carries several profiles: `int` is an obligation only when it is
/// selected, beside `all` or alone; a file without a profile requires
/// nothing.
fn all_excludes_int_and_profiles_combine() {
    use azro_analysis::verified::FileVerdict;

    let edition = Edition::default();
    assert!(!Profile::All.includes(Property::Int));
    for property in [
        Property::Contracts,
        Property::Memory,
        Property::Init,
        Property::Bounds,
        Property::Unsafe,
    ] {
        assert!(Profile::All.includes(property), "{property:?}");
    }

    // `f(%x)`: `%d = ifloor_div x, 0` on line 2.
    let divides = divide_by("k", 0, "divides_by_zero");
    fn file<'a>(
        function: &'a Function,
        edition: &'a Edition,
        profiles: Vec<Profile>,
    ) -> VerifiedFile<'a> {
        VerifiedFile::new(
            vec![FunctionInput::new(function, contract(vec![], vec![]))],
            edition,
        )
        .with_profiles(profiles)
    }

    let all = verify_file(&file(&divides, &edition, vec![Profile::All]));
    assert!(
        all.findings()
            .iter()
            .all(|finding| finding.property != Property::Int),
        "`all` must not make `int` an obligation: {all:?}"
    );

    let with_int = verify_file(&file(&divides, &edition, vec![Profile::All, Profile::Int]));
    assert!(
        matches!(
            outcome_of(with_int.failed(), Property::Int, 2),
            Some(Outcome::Violation { .. })
        ),
        "`int` beside `all` must make the division an obligation: {with_int:?}"
    );

    let only_int = verify_file(&file(&divides, &edition, vec![Profile::Int]));
    assert!(matches!(only_int, FileVerdict::Fail { .. }), "{only_int:?}");

    let only_contracts = verify_file(&file(&divides, &edition, vec![Profile::Contracts]));
    assert!(
        matches!(only_contracts, FileVerdict::Pass { .. }),
        "{only_contracts:?}"
    );

    let no_profile = verify_file(&file(&divides, &edition, Vec::new()));
    assert!(
        matches!(no_profile, FileVerdict::Pass { .. }),
        "{no_profile:?}"
    );
}

#[test]
fn profiles() {
    all_excludes_int_and_profiles_combine();
}

/// `f(x)`: `x < 5` gives `x + 1`, anything else `x - 1`; the block that
/// returns receives that value as its parameter `%p`. With `at_return`, the
/// final value of `x` at the return is `%p`.
fn shifted() -> Function {
    function(
        "shifted",
        vec![int_param("x")],
        vec![
            block(
                "entry",
                vec![],
                vec![
                    constant("five", 5, 1),
                    constant("one", 1, 2),
                    binary("t", BinaryOp::ILt, "x", "five", 3),
                ],
                branch("t", "below", "above", vec![], 4),
            ),
            block(
                "below",
                vec![],
                vec![binary("y", BinaryOp::IAdd, "x", "one", 5)],
                jump("merge", vec![v("y")], 6),
            ),
            block(
                "above",
                vec![],
                vec![binary("z", BinaryOp::ISub, "x", "one", 7)],
                jump("merge", vec![v("z")], 8),
            ),
            block("merge", vec![int_param("p")], vec![], ret(Some("p"), 9)),
        ],
    )
}

/// The final value of `x` at the return of `shifted` is the value of `%p`.
fn shifted_facts(outside: Option<&str>) -> ParameterFacts {
    ParameterFacts {
        names: vec!["x".to_owned()],
        implicit: Vec::new(),
        at_return: AtReturn {
            values: if outside.is_some() {
                BTreeMap::new()
            } else {
                BTreeMap::from([(3, vec![v("p")])])
            },
            outside: outside.map(str::to_owned),
        },
    }
}

fn shifted_file(facts: ParameterFacts, ensures: Vec<ContractExpr>) -> VerifiedFile<'static> {
    let function: &'static Function = Box::leak(Box::new(shifted()));
    let edition: &'static Edition = Box::leak(Box::<Edition>::default());
    contracts_file(
        vec![
            FunctionInput::new(
                function,
                contract(
                    vec![ContractExpr::gt(
                        ContractExpr::param(0),
                        ContractExpr::int(2),
                    )],
                    ensures,
                ),
            )
            .with_parameters(facts),
        ],
        edition,
    )
}

fn ensures_outcome(file: &VerifiedFile<'_>) -> Outcome {
    let verdict = verify_file(file);
    verdict
        .findings()
        .iter()
        .find(|f| {
            f.property == Property::Contracts
                && f.position.is_some_and(|p| p.line == 200 && p.column == 1)
        })
        .map(|f| f.outcome.clone())
        .unwrap_or_else(|| panic!("no finding of the ensures clause: {}", verdict.describe()))
}

fn an_ensures_clause_names_the_final_value_of_a_parameter() {
    // Decision D0024: `x` is the value at the return. The returned value is
    // that value: the clause holds on both exits.
    let file = shifted_file(
        shifted_facts(None),
        vec![ContractExpr::eq(
            ContractExpr::result(),
            ContractExpr::param(0),
        )],
    );
    match ensures_outcome(&file) {
        Outcome::Proven {
            evidence: Evidence::Set(parts),
        } => assert_eq!(parts.len(), 2, "one certificate per normal exit"),
        other => panic!("expected PROVEN by two certificates, got {other:?}"),
    }

    // `old(x)` keeps the value at the entry: the clause is false on every
    // path, and an assignment of the parameters shows it.
    let file = shifted_file(
        shifted_facts(None),
        vec![ContractExpr::eq(
            ContractExpr::param(0),
            ContractExpr::old(ContractExpr::param(0)),
        )],
    );
    let Outcome::Violation { diagnostic } = ensures_outcome(&file) else {
        panic!("expected a VIOLATION");
    };
    // AZ-0202: the clause is violated on a representative path of the
    // analysis; the parameter is named as the program writes it (`x`), at
    // its index, and the number is an arbitrary value of the search, never a
    // value of the program.
    assert!(
        diagnostic.message.starts_with(&format!(
            "the ensures clause does not hold on a normal return on {X_ABOVE_AT_AN_ARBITRARY_VALUE} \
             (certificates checked by the kernel: "
        )),
        "{}",
        diagnostic.message
    );
    assert!(diagnostic.message.ends_with(')'), "{}", diagnostic.message);
    for old_form in ["on the path with", "param 0", "the path with"] {
        assert!(
            !diagnostic.message.contains(old_form),
            "{old_form:?} names a value a reader takes for the program's: {}",
            diagnostic.message
        );
    }

    // Without the facts of the translation, a parameter keeps its value at
    // the entry: the clause on the final value is then false. The analysis
    // has no name for the parameter there: the path names it by its index.
    let file = shifted_file(
        ParameterFacts::default(),
        vec![ContractExpr::eq(
            ContractExpr::result(),
            ContractExpr::param(0),
        )],
    );
    let Outcome::Violation { diagnostic } = ensures_outcome(&file) else {
        panic!("the entry value is not the returned value");
    };
    assert!(
        diagnostic.message.starts_with(&format!(
            "the ensures clause does not hold on a normal return on {} (certificates checked by \
             the kernel: ",
            path_of_an_unnamed_parameter(0, 5)
        )),
        "{}",
        diagnostic.message
    );
    assert!(
        !diagnostic.message.contains("the parameter `"),
        "no name of the program: {}",
        diagnostic.message
    );
}

fn a_parameter_of_a_body_outside_the_fragment_is_unknown() {
    // The body is a stub: the final value of a parameter is unknown. A
    // clause true on the value at the entry is not PROVEN on that value.
    let file = shifted_file(
        shifted_facts(Some("a `while` loop")),
        vec![ContractExpr::eq(
            ContractExpr::param(0),
            ContractExpr::int(10),
        )],
    );
    let outcome = ensures_outcome(&file);
    assert!(
        is_unknown(
            &outcome,
            "the final value of the parameter `x`: the body of the function is outside the fragment: a `while` loop"
        ),
        "{outcome:?}"
    );

    // A return missing from the record of the translation is never read as
    // the value at the entry.
    let mut facts = shifted_facts(None);
    facts.at_return.values = BTreeMap::from([(99, vec![v("p")])]);
    let file = shifted_file(
        facts,
        vec![ContractExpr::eq(
            ContractExpr::result(),
            ContractExpr::param(0),
        )],
    );
    assert!(is_unknown(&ensures_outcome(&file), "not recorded"));
}

/// `callee(y)` has one parameter without annotation; `caller(x)` passes an
/// integer, then a float, then the result of a call.
fn implicit_argument_file() -> VerifiedFile<'static> {
    let callee: &'static Function = Box::leak(Box::new(function(
        "callee",
        vec![int_param("y")],
        vec![block("entry", vec![], vec![], ret(Some("y"), 1))],
    )));
    let caller: &'static Function = Box::leak(Box::new(function(
        "caller",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![],
            vec![
                instr(
                    Some("r1"),
                    Op::Call {
                        callee: FnName::new("callee".to_owned()),
                        args: vec![v("x")],
                        catch: None,
                    },
                    10,
                ),
                instr(Some("f"), Op::ConstFloat(1.5), 11),
                instr(
                    Some("r2"),
                    Op::Call {
                        callee: FnName::new("callee".to_owned()),
                        args: vec![v("f")],
                        catch: None,
                    },
                    12,
                ),
                instr(
                    Some("r3"),
                    Op::Call {
                        callee: FnName::new("callee".to_owned()),
                        args: vec![v("r1")],
                        catch: None,
                    },
                    13,
                ),
            ],
            ret(Some("r3"), 14),
        )],
    )));
    let callee_input =
        FunctionInput::new(callee, contract(vec![], vec![])).with_parameters(ParameterFacts {
            names: vec!["y".to_owned()],
            implicit: vec![0],
            at_return: AtReturn::default(),
        });
    let edition: &'static Edition = Box::leak(Box::<Edition>::default());
    contracts_file(
        vec![
            callee_input,
            FunctionInput::new(caller, contract(vec![], vec![])),
        ],
        edition,
    )
}

fn an_unannotated_parameter_carries_an_implicit_precondition_at_each_call() {
    // Decision D0025: the argument of `y` must be an integer value.
    let file = implicit_argument_file();
    let verdict = verify_file(&file);
    let findings = verdict.findings();
    match outcome_of(findings, Property::Contracts, 10) {
        Some(Outcome::Proven {
            evidence: Evidence::Analysis { detail, .. },
        }) => assert!(detail.contains("`y`"), "{detail}"),
        other => panic!("the integer argument proves the implicit precondition, got {other:?}"),
    }
    for line in [12, 13] {
        let outcome = outcome_of(findings, Property::Contracts, line).expect("a finding");
        assert!(
            is_unknown(
                outcome,
                "the argument of the parameter `y` is not an integer value"
            ),
            "line {line}: {outcome:?}"
        );
    }
    assert!(verdict.failed().len() == 2, "{}", verdict.describe());
}

#[test]
fn incomplete_path_summary_is_unknown_never_proven() {
    // Regression test of the correction 18b661a. `clamp` has two paths. A
    // budget of two blocks reaches one exit only, on which `result <= 10`
    // holds: that is no evidence for the exit that was not reached.
    let edition = Edition::default();
    let clamp_function = clamp();
    let mut prover = Prover::new(OrdinaryOptions::default().steps, edition.corpus());
    let short = paths::summarize(&clamp_function, &[], &mut prover, 2);
    assert_eq!(short.exits.len(), 1, "one exit is reached");
    assert!(!short.complete, "the summary stopped at its budget");
    let full = paths::summarize(&clamp_function, &[], &mut prover, 3);
    assert_eq!(full.exits.len(), 2);
    assert!(full.complete);

    for (path_steps, complete) in [(2, false), (3, true)] {
        let mut file = contracts_file(
            vec![FunctionInput::new(
                &clamp_function,
                contract(
                    vec![],
                    vec![ContractExpr::le(
                        ContractExpr::result(),
                        ContractExpr::int(10),
                    )],
                ),
            )],
            &edition,
        );
        file.options.path_steps = path_steps;
        let verdict = verify_file(&file);
        let outcome =
            outcome_of(verdict.findings(), Property::Contracts, 200).expect("the ensures");
        if complete {
            assert!(verdict.is_pass(), "{}", verdict.describe());
            assert!(
                matches!(outcome, Outcome::Proven { evidence: Evidence::Set(parts) } if parts.len() == 2),
                "{outcome:?}"
            );
        } else {
            assert!(!verdict.is_pass(), "an incomplete summary never passes");
            assert!(
                matches!(
                    outcome,
                    Outcome::Unknown {
                        limit: Limit::Budget(_)
                    }
                ),
                "{outcome:?}"
            );
        }
    }
}

#[test]
fn ensures_names_the_final_value_of_a_parameter() {
    an_ensures_clause_names_the_final_value_of_a_parameter();
    a_parameter_of_a_body_outside_the_fragment_is_unknown();
}

#[test]
fn unannotated_parameter_is_checked_at_each_call_site() {
    an_unannotated_parameter_carries_an_implicit_precondition_at_each_call();
}

/// A violation at a call of a caller without a parameter takes a path that
/// no parameter decides (V40-6, AZ-0152): the path of a call is a path of
/// the caller, and a caller without a parameter, as the module body of a
/// file, has none to assign. The message names a representative path of the
/// analysis and says that the path is taken whatever the values of the
/// program (AZ-0202). Before, it named "param 0 = -8", a parameter of the
/// callee that the path does not hold, then "the path with no parameter":
/// a path a reader took for one of the program.
#[test]
fn a_violation_at_a_call_of_a_caller_without_a_parameter_names_no_parameter() {
    let edition = Edition::default();
    let callee = function(
        "inc",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![int_param("x")],
            vec![
                constant("one", 1, 1),
                binary("y", BinaryOp::IAdd, "x", "one", 2),
            ],
            ret(Some("y"), 3),
        )],
    );
    let caller = function(
        "module",
        vec![],
        vec![block(
            "entry",
            vec![],
            vec![
                constant("big", 200, 1),
                instr(
                    Some("r"),
                    Op::Call {
                        callee: FnName::new("inc".to_string()),
                        args: vec![v("big")],
                        catch: None,
                    },
                    2,
                ),
            ],
            ret(Some("r"), 3),
        )],
    );
    let file = contracts_file(
        vec![
            FunctionInput::new(
                &callee,
                contract(
                    vec![ContractExpr::lt(
                        ContractExpr::param(0),
                        ContractExpr::int(100),
                    )],
                    vec![],
                ),
            ),
            FunctionInput::new(&caller, contract(vec![], vec![])),
        ],
        &edition,
    );
    let verdict = verify_file(&file);
    let failed = verdict.failed();
    assert_eq!(failed.len(), 1, "{}", verdict.describe());
    assert_eq!(failed[0].function, "@module", "{}", verdict.describe());
    assert_eq!(failed[0].property, Property::Contracts);
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "expected a VIOLATION at the call, got {}",
            verdict.describe()
        );
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(
        diagnostic.message.starts_with(&format!(
            "the requires clause of the callee does not hold at the call on {WITHOUT_A_PARAMETER} \
             (certificates checked by the kernel: "
        )),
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
}

/// The message of a violation at a call, before the path of the analysis.
const VIOLATION_AT_THE_CALL: &str =
    "the requires clause of the callee does not hold at the call on ";
/// The message of a violation at a call, after the path.
const CERTIFICATES_OF_THE_KERNEL: &str = " (certificates checked by the kernel: ";

/// The representative path of a parameter the analysis has no name for:
/// `(index, value)`, the arbitrary value the search chose (AZ-0202).
fn path_of_an_unnamed_parameter(index: usize, value: i64) -> String {
    format!(
        "a representative path of the analysis (the parameter of index {index} at the arbitrary \
         value {value}, chosen by the analysis to reach the path, not a value of the program)"
    )
}

/// The message of the one failed finding of the verdict, which must be a
/// violation of a `requires` clause of the callee at a call of the function
/// `caller` (named with its sigil, as a finding names a function).
fn message_of_the_violation_at_the_call(verdict: &FileVerdict, caller: &str) -> String {
    let failed = verdict.failed();
    assert_eq!(failed.len(), 1, "{}", verdict.describe());
    assert_eq!(
        failed[0].function,
        format!("@{caller}"),
        "{}",
        verdict.describe()
    );
    assert_eq!(failed[0].property, Property::Contracts);
    let Outcome::Violation { diagnostic } = &failed[0].outcome else {
        panic!(
            "expected a VIOLATION at the call, got {}",
            verdict.describe()
        );
    };
    assert_eq!(diagnostic.code, "AZ-V-CONTRACT");
    assert!(diagnostic.message.ends_with(')'), "{}", diagnostic.message);
    diagnostic.message.clone()
}

/// The message of a violation at a call names `path`, the representative
/// path of the analysis (the parameters of the caller at the arbitrary
/// values the search chose), and no other parameter (AZ-0202).
fn assert_path_of_the_violation_at_the_call(message: &str, path: &str) {
    let expected = format!("{VIOLATION_AT_THE_CALL}{path}{CERTIFICATES_OF_THE_KERNEL}");
    assert!(
        message.starts_with(&expected),
        "expected `{expected}...`, got `{message}`"
    );
}

/// A function `callee` of `arity` `int` parameters whose `requires` clause
/// refuses a first argument of 1000 or more (nothing when it has no
/// parameter); its body returns its first parameter, or 0.
fn callee_of_arity(arity: usize) -> Function {
    let params: Vec<Param> = (0..arity).map(|i| int_param(&format!("p{i}"))).collect();
    let result = if arity == 0 { "zero" } else { "p0" };
    function(
        "callee",
        params.clone(),
        vec![block(
            "entry",
            params,
            vec![constant("zero", 0, 1)],
            ret(Some(result), 2),
        )],
    )
}

/// The contract of the callee of `callee_of_arity`.
fn contract_of_the_callee(arity: usize) -> Contract {
    let requires = if arity == 0 {
        // A clause that never holds.
        vec![ContractExpr::eq(ContractExpr::int(1), ContractExpr::int(2))]
    } else {
        vec![ContractExpr::lt(
            ContractExpr::param(0),
            ContractExpr::int(1000),
        )]
    };
    contract(requires, vec![])
}

/// A caller of `params` `int` parameters whose single block calls `callee`
/// with `args`.
fn caller_calling(params: &[&str], args: Vec<&str>) -> Function {
    let params: Vec<Param> = params.iter().map(|name| int_param(name)).collect();
    let args: Vec<ValueId> = args.iter().map(|name| v(name)).collect();
    function(
        "caller",
        params.clone(),
        vec![block(
            "entry",
            params,
            vec![
                constant("big", 2000, 1),
                constant("zero", 0, 2),
                instr(
                    Some("r"),
                    Op::Call {
                        callee: FnName::new("callee".to_string()),
                        args,
                        catch: None,
                    },
                    3,
                ),
            ],
            ret(Some("r"), 4),
        )],
    )
}

/// The verdict on a file of the callee and of the caller with the contract
/// `contract`; the facts of the caller give `names`, the names of its
/// parameters as the program writes them (none when the analysis has none).
fn verdict_on_a_call(
    callee: Function,
    caller: Function,
    contract: Contract,
    names: &[&str],
) -> FileVerdict {
    let edition = Edition::default();
    let arity = callee.params.len();
    let caller_input = FunctionInput::new(&caller, contract).with_parameters(ParameterFacts {
        names: names.iter().map(|name| (*name).to_owned()).collect(),
        ..ParameterFacts::default()
    });
    let file = contracts_file(
        vec![
            FunctionInput::new(&callee, contract_of_the_callee(arity)),
            caller_input,
        ],
        &edition,
    );
    verify_file(&file)
}

/// The search of the witness at a call receives the types of the parameters
/// of the caller, whose path the call lies on, not those of the callee
/// (AZ-0152, LANG-18). The types of the callee decide which levels the search
/// assigns and in which range; with them, a true violation was reported
/// UNKNOWN (Reachability) whenever the callee did not cover the parameters of
/// the caller. The path names the parameters of the caller alone: here a
/// caller of two parameters and a callee of one, by the names the program
/// gives them (AZ-0202).
#[test]
fn the_witness_at_a_call_names_the_parameters_of_a_caller_of_two_parameters() {
    let verdict = verdict_on_a_call(
        callee_of_arity(1),
        caller_calling(&["n", "m"], vec!["big"]),
        contract(vec![], vec![]),
        &["n", "m"],
    );
    let message = message_of_the_violation_at_the_call(&verdict, "caller");
    assert_path_of_the_violation_at_the_call(
        &message,
        "a representative path of the analysis (the parameter `n` (index 0) at the arbitrary \
         value -8 and the parameter `m` (index 1) at the arbitrary value -8, chosen by the \
         analysis to reach the path, not values of the program)",
    );
    for old_form in ["on the path with", "param 0", "param 1"] {
        assert!(
            !message.contains(old_form),
            "{old_form:?}: a reader must not take the number for a value of the program: {message}"
        );
    }
}

/// The range of the search follows the count of the `int` parameters of the
/// caller: a caller of one parameter is searched from -8 to 8, so a call on
/// the path `n > 4` has a witness (`n = 5`) although the callee has three
/// parameters, which searched it from -2 to 2 and found none.
#[test]
fn the_witness_at_a_call_is_searched_in_the_range_of_the_parameters_of_the_caller() {
    let callee = callee_of_arity(3);
    let caller = function(
        "caller",
        vec![int_param("n")],
        vec![
            block(
                "entry",
                vec![int_param("n")],
                vec![
                    constant("four", 4, 1),
                    binary("above", BinaryOp::IGt, "n", "four", 2),
                ],
                branch("above", "big", "small", vec![], 3),
            ),
            block(
                "big",
                vec![],
                vec![
                    constant("big", 2000, 4),
                    constant("zero", 0, 5),
                    instr(
                        Some("r"),
                        Op::Call {
                            callee: FnName::new("callee".to_string()),
                            args: vec![v("big"), v("zero"), v("zero")],
                            catch: None,
                        },
                        6,
                    ),
                ],
                ret(Some("r"), 7),
            ),
            block("small", vec![], vec![], ret(Some("n"), 8)),
        ],
    );
    let verdict = verdict_on_a_call(callee, caller, contract(vec![], vec![]), &[]);
    let message = message_of_the_violation_at_the_call(&verdict, "caller");
    // The analysis has no name for the parameter of the caller: the path
    // names it by its index alone, at the arbitrary value the search chose.
    assert_path_of_the_violation_at_the_call(&message, &path_of_an_unnamed_parameter(0, 5));
}

/// A caller of one parameter calling a callee without one: the clause of the
/// callee speaks of no parameter, and the path is the caller's, so the path
/// names the parameter of the caller under its own `requires` clause.
#[test]
fn the_witness_at_a_call_of_a_parameterless_callee_names_the_parameter_of_the_caller() {
    let verdict = verdict_on_a_call(
        callee_of_arity(0),
        caller_calling(&["n"], vec![]),
        contract(
            vec![ContractExpr::gt(
                ContractExpr::param(0),
                ContractExpr::int(0),
            )],
            vec![],
        ),
        &[],
    );
    let message = message_of_the_violation_at_the_call(&verdict, "caller");
    assert_path_of_the_violation_at_the_call(&message, &path_of_an_unnamed_parameter(0, 1));
}

/// A caller of one parameter whose callee has one too: the indices agree, so
/// the witness was right before the repair and stays the one of the caller,
/// the first value above 0 under its `requires` clause. The facts of the
/// caller give the name of the program: the path names the parameter by it
/// (AZ-0202).
#[test]
fn the_witness_at_a_call_of_a_caller_of_one_parameter_is_unchanged() {
    let verdict = verdict_on_a_call(
        callee_of_arity(1),
        caller_calling(&["n"], vec!["big"]),
        contract(
            vec![ContractExpr::gt(
                ContractExpr::param(0),
                ContractExpr::int(0),
            )],
            vec![],
        ),
        &["n"],
    );
    let message = message_of_the_violation_at_the_call(&verdict, "caller");
    assert_path_of_the_violation_at_the_call(
        &message,
        "a representative path of the analysis (the parameter `n` (index 0) at the arbitrary \
         value 1, chosen by the analysis to reach the path, not a value of the program)",
    );
}
