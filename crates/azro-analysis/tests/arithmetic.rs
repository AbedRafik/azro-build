//! AZ-0207: the `int` profile on IR — a `raise` of an arithmetic code that a
//! path reaches is the fault of the instruction its guard stands for, at the
//! position of the raise (R4); a `raise` of another kind is never an
//! arithmetic fault. The unary minus is a site (D4), a modulo by zero says
//! so (D5), and the `requires` clauses are the hypotheses of every path (D6)
//! with the names of the program in the wording.

use azro_analysis::ordinary::{
    OrdinaryInput, OrdinaryOptions, analyze_ordinary, analyze_ordinary_in,
};
use azro_analysis::vocabulary::{Finding, Outcome, Property};
use azro_ir::{
    BinaryOp, Block, ErrorCode, FnName, Function, Instruction, Op, Param, SourceLoc, Terminator,
    Type, UnaryOp, ValueId,
};
use azro_verify_kernel::{Expr, Prop, le, lt};

fn v(name: &str) -> ValueId {
    ValueId::new(name.to_string())
}

fn at(line: u32) -> SourceLoc {
    SourceLoc::new(line, 1)
}

fn int_param(name: &str) -> Param {
    Param {
        name: v(name),
        ty: Type::Int,
    }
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

fn block(instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: azro_ir::Label::new("entry".to_string()),
        params: Vec::new(),
        instrs,
        term,
    }
}

fn ret(value: Option<&str>, line: u32) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(line),
    }
}

fn function(name: &str, params: Vec<Param>, blocks: Vec<Block>) -> Function {
    Function {
        name: FnName::new(name.to_string()),
        params,
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// `fn f(x: int) -> int { %k = const k; %c = x <op> %k; ret %c }`.
fn on_a_constant(op: BinaryOp, k: i64) -> Function {
    function(
        "f",
        vec![int_param("x")],
        vec![block(
            vec![constant("k", k, 1), binary("c", op, "x", "k", 2)],
            ret(Some("c"), 3),
        )],
    )
}

/// The outcome of the `int` finding at `line` of the findings, which must
/// be there.
fn outcome_at(findings: &[Finding], line: u32) -> Outcome {
    findings
        .iter()
        .find(|f| f.property == Property::Int && f.position.is_some_and(|p| p.line == line))
        .map(|f| f.outcome.clone())
        .unwrap_or_else(|| panic!("no finding at line {line}: {findings:?}"))
}

fn outcome_in(function: &Function, input: &OrdinaryInput<'_>) -> Outcome {
    outcome_at(
        &analyze_ordinary_in(function, &OrdinaryOptions::default(), input),
        2,
    )
}

/// The message of a violation of the outcome at line 2, which must be one.
fn violation_message(outcome: Outcome) -> String {
    let Outcome::Violation { diagnostic } = outcome else {
        panic!("expected a VIOLATION, got {outcome:?}")
    };
    diagnostic.message
}

/// R4: a `raise` of each arithmetic code that the entry reaches is the
/// fault of the instruction its guard stands for, at the position of the
/// raise, with the text of the run time and the path of AZ-0202. Red on the
/// base (no finding: the path was dropped at the `raise`).
#[test]
fn a_raise_of_an_arithmetic_code_that_a_path_reaches_is_the_fault_of_its_instruction() {
    for (code, az, what) in [
        (ErrorCode::DivByZero, "AZ-V-DIV-ZERO", "division by zero"),
        (ErrorCode::ModByZero, "AZ-V-DIV-ZERO", "modulo by zero"),
        (
            ErrorCode::IntDivOverflow,
            "AZ-V-INT-OVERFLOW",
            "integer division overflow",
        ),
        (
            ErrorCode::IntModOverflow,
            "AZ-V-INT-OVERFLOW",
            "integer modulo overflow",
        ),
    ] {
        let raised = function(
            "raised",
            vec![int_param("x")],
            vec![block(Vec::new(), Terminator::Raise { code, loc: at(3) })],
        );
        let findings = analyze_ordinary(&raised);
        assert_eq!(findings.len(), 1, "{what}: {findings:?}");
        assert_eq!(findings[0].property, Property::Int);
        assert_eq!(findings[0].position, Some(at(3)), "{what}");
        let Outcome::Violation { diagnostic } = &findings[0].outcome else {
            panic!(
                "{what}: expected a VIOLATION, got {:?}",
                findings[0].outcome
            )
        };
        assert_eq!(diagnostic.code, az, "{what}");
        assert_eq!(
            diagnostic.message,
            format!(
                "{what}: a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value -8, chosen by the analysis to reach the path, not a value of the program) reaches the raise of the guard"
            )
        );
    }
}

/// R4: a `raise` of another code and an explicit `raise` are never an
/// arithmetic fault — no finding stands at their position — and a `raise`
/// no path reaches gives none.
#[test]
fn a_raise_of_another_kind_is_never_an_arithmetic_fault() {
    for term in [
        Terminator::Raise {
            code: ErrorCode::Value,
            loc: at(3),
        },
        Terminator::RaiseValue {
            value: v("c"),
            loc: at(3),
        },
    ] {
        let raised = function(
            "raised",
            Vec::new(),
            vec![block(
                vec![
                    constant("one", 1, 1),
                    constant("two", 2, 2),
                    binary("c", BinaryOp::IAdd, "one", "two", 2),
                ],
                term,
            )],
        );
        let findings = analyze_ordinary(&raised);
        assert!(
            findings.iter().all(|f| f.position != Some(at(3))),
            "{findings:?}"
        );
        assert!(
            !findings
                .iter()
                .any(|f| matches!(f.outcome, Outcome::Violation { .. })),
            "{findings:?}"
        );
        assert!(
            matches!(outcome_at(&findings, 2), Outcome::Proven { .. }),
            "{findings:?}"
        );
    }

    let dangling = function(
        "dangling",
        Vec::new(),
        vec![
            block(Vec::new(), ret(None, 1)),
            Block {
                label: azro_ir::Label::new("lost".to_string()),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::Raise {
                    code: ErrorCode::DivByZero,
                    loc: at(3),
                },
            },
        ],
    );
    assert!(analyze_ordinary(&dangling).is_empty());
}

/// D4, red on the base (`ineg` was no site): the unary minus is a site: no
/// fact bounds the operand, and the fault sits at the smallest int.
#[test]
fn the_unary_minus_is_a_site() {
    let negated = |x: &str| {
        function(
            "neg",
            vec![int_param(x)],
            vec![block(
                vec![instr(
                    Some("n"),
                    Op::Unary {
                        op: UnaryOp::INeg,
                        operand: v(x),
                    },
                    2,
                )],
                ret(Some("n"), 3),
            )],
        )
    };
    let message = violation_message(outcome_in(&negated("x"), &OrdinaryInput::default()));
    assert!(
        message.starts_with(
            "integer overflow: a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value -9223372036854775808, "
        ),
        "{message}"
    );

    // The names of the program replace the names of the IR.
    let names = ["x".to_owned()];
    let message = violation_message(outcome_in(
        &negated("x.p"),
        &OrdinaryInput {
            names: &names,
            hypotheses: &[],
        },
    ));
    assert!(
        message.contains("the parameter `x` (index 0) at the arbitrary value -9223372036854775808"),
        "{message}"
    );

    // Under a hypothesis that bounds the operand, the unary minus is PROVEN.
    let hypotheses = [lt(Expr::Int(i64::MIN), Expr::Var(0))];
    assert!(
        matches!(
            outcome_in(
                &negated("x"),
                &OrdinaryInput {
                    names: &[],
                    hypotheses: &hypotheses
                }
            ),
            Outcome::Proven { .. }
        ),
        "the unary minus of a parameter above the smallest int is in range"
    );
}

/// D5, red on the base ("division by zero"): a modulo by zero on IR.
#[test]
fn a_modulo_by_zero_is_reported_modulo_by_zero() {
    let message = violation_message(outcome_in(
        &on_a_constant(BinaryOp::IMod, 0),
        &OrdinaryInput::default(),
    ));
    assert!(
        message.starts_with(
            "modulo by zero: a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value -8, "
        ),
        "{message}"
    );
}

/// D6, red on the base (UNKNOWN): the `requires` clauses are the hypotheses
/// of every path — the sum by the greatest int under `0 < x` is a VIOLATION
/// at `x = 1`; the sum by 1 under `x < 1000` is PROVEN. Without a hypothesis
/// each faults at the greatest int, where no fact bounds `x` (D3).
#[test]
fn the_requires_clauses_are_the_hypotheses_of_every_path() {
    let above = [lt(Expr::Int(0), Expr::Var(0))];
    let message = violation_message(outcome_in(
        &on_a_constant(BinaryOp::IAdd, i64::MAX),
        &OrdinaryInput {
            names: &[],
            hypotheses: &above,
        },
    ));
    assert!(
        message.starts_with(
            "integer overflow: a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value 1, "
        ),
        "{message}"
    );
    let message = violation_message(outcome_in(
        &on_a_constant(BinaryOp::IAdd, i64::MAX),
        &OrdinaryInput::default(),
    ));
    assert!(
        message.contains("9223372036854775807"),
        "without its hypothesis the sum by the greatest int faults at the greatest int: {message}"
    );

    let below = [lt(Expr::Var(0), Expr::Int(1000))];
    assert!(
        matches!(
            outcome_in(
                &on_a_constant(BinaryOp::IAdd, 1),
                &OrdinaryInput {
                    names: &[],
                    hypotheses: &below
                }
            ),
            Outcome::Proven { .. }
        ),
        "the sum by 1 under x < 1000 is in range"
    );
    let message = violation_message(outcome_in(
        &on_a_constant(BinaryOp::IAdd, 1),
        &OrdinaryInput::default(),
    ));
    assert!(message.contains("9223372036854775807"), "{message}");
}

/// `fn f(x: int, y: int) -> int { %c = x <op> %y; ret %c }`.
fn on_two_parameters(op: BinaryOp) -> Function {
    function(
        "f",
        vec![int_param("x"), int_param("y")],
        vec![block(vec![binary("c", op, "x", "y", 2)], ret(Some("c"), 3))],
    )
}

/// AZ-0214 (a), red on the base (UNKNOWN: one parameter pinned, the other
/// at 0): a sum and a difference of two parameters no fact bounds fault at a
/// pair of bounds.
#[test]
fn two_unbounded_parameters_fault_at_a_pair_of_bounds() {
    let message = violation_message(outcome_at(
        &analyze_ordinary(&on_two_parameters(BinaryOp::IAdd)),
        2,
    ));
    assert!(
        message.contains(
            "the parameter `x` (index 0) at the arbitrary value 9223372036854775807 and the parameter `y` (index 1) at the arbitrary value 9223372036854775807"
        ),
        "{message}"
    );
    let message = violation_message(outcome_at(
        &analyze_ordinary(&on_two_parameters(BinaryOp::ISub)),
        2,
    ));
    assert!(
        message.contains(
            "the parameter `x` (index 0) at the arbitrary value 9223372036854775807 and the parameter `y` (index 1) at the arbitrary value -9223372036854775808"
        ),
        "{message}"
    );
}

/// AZ-0214 (b), red on the base (UNKNOWN): the hypothesis `y != 0`, as the
/// elaboration encodes it, is two cases — a division by `y` is PROVEN under
/// both; the message of a violation under a disequality names its case.
#[test]
fn a_disequality_hypothesis_decides_a_site_under_its_two_cases() {
    let division = on_two_parameters(BinaryOp::IFloorDiv);
    let nonzero = [Prop::Implies(
        Box::new(le(Expr::Var(1), Expr::Int(0))),
        Box::new(lt(Expr::Var(1), Expr::Int(0))),
    )];
    assert!(
        matches!(
            outcome_in(
                &division,
                &OrdinaryInput {
                    names: &[],
                    hypotheses: &nonzero
                }
            ),
            Outcome::Proven { .. }
        ),
        "the division by y is proven under 0 < y and under y < 0"
    );
    assert!(
        matches!(
            outcome_in(&division, &OrdinaryInput::default()),
            Outcome::Unknown { .. }
        ),
        "without its hypothesis the division is UNKNOWN"
    );

    let names = ["x".to_owned()];
    let different = [Prop::Implies(
        Box::new(le(Expr::Var(0), Expr::Int(0))),
        Box::new(lt(Expr::Var(0), Expr::Int(0))),
    )];
    let message = violation_message(outcome_in(
        &on_a_constant(BinaryOp::IAdd, i64::MAX),
        &OrdinaryInput {
            names: &names,
            hypotheses: &different,
        },
    ));
    assert!(
        message.ends_with("checked by the kernel, under the case `0 < x`"),
        "{message}"
    );
}

/// AZ-0214 (c): `x * 0` stays UNKNOWN by name — a rule of the kernel, the
/// trust root, is missing; no line of the analysis moves for it.
#[test]
fn a_product_by_zero_stays_unknown_by_name() {
    let outcome = outcome_in(&on_a_constant(BinaryOp::IMul, 0), &OrdinaryInput::default());
    let Outcome::Unknown { limit } = outcome else {
        panic!("x * 0 must stay UNKNOWN, got {outcome:?}")
    };
    assert_eq!(
        limit.describe(),
        "no certificate accepted by the kernel within the strategies"
    );
}
