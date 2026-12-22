//! Every rule of the table preserves the value of its left side on an
//! exhaustive enumeration of a small domain of its variables and of the
//! counts its condition accepts, the constant folding gives the value of the
//! semantics of Azro, and the pass applies each rule of the table at least
//! once, with a witness an independent validator accepts.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use azro_egraph::egraph::{EGraph, Id};
use azro_egraph::pass::{Limits, Policy, Statistics, rewrite};
use azro_egraph::rules::{
    self, CountPat, Guard, Invalid, Pat, RULE_TABLE_VERSION, Rule, RuleId, RuleInstance,
};
use azro_egraph::term::{
    BinOp, Float, Instr, Node, Region, ShiftOp, Ty, UnOp, Value, wrapping_pow,
};

const INTS: [i64; 7] = [i64::MIN, -2, -1, 0, 1, 2, i64::MAX];
const BOOLS: [bool; 2] = [false, true];
/// The floats of the small domain: both zeros, ±1, a half, two, both
/// infinities, the smallest subnormal, the largest finite float, `2^53 + 1`
/// and two NaNs of different bits.
const FLOATS: [Float; 15] = [
    Float::of(0.0),
    Float::of(-0.0),
    Float::of(1.0),
    Float::of(-1.0),
    Float::of(0.5),
    Float::of(2.0),
    Float::of(f64::INFINITY),
    Float::of(f64::NEG_INFINITY),
    Float::of(f64::from_bits(1)),
    Float::of(f64::from_bits(1 | (1 << 63))),
    Float::of(f64::MAX),
    Float::of(f64::from_bits((1u64 << 52) + 1)),
    Float::of(f64::NAN),
    Float::of(f64::from_bits(0x7FF8_0000_0000_0001)),
    Float::of(f64::from_bits(0xFFF8_0000_0000_0001)),
];
/// The divisors of the small domain for the rules whose divisor is a
/// variable bound to a constant: other than 0 and -1, so that the region is
/// in the subset, with a negative divisor and the smallest int.
const DIVISORS: [i64; 7] = [i64::MIN, -7, -3, -2, 2, 3, i64::MAX];
/// The identifiers of the research in the pattern table: I13 is recorded by
/// the hash-consing and F08 is the constant folding, neither in the table.
const SOURCES_OF_THE_TABLE: [&str; 21] = [
    "I01", "I02", "I03", "I04", "I05", "I06", "I07", "I08", "I09", "I10", "I11", "I12", "B", "T",
    "F01", "F02", "F03", "F04", "F05", "F06", "F07",
];

fn bin(op: BinOp, lhs: Pat, rhs: Pat) -> Pat {
    Pat::Bin(op, Box::new(lhs), Box::new(rhs))
}

fn pow(base: Pat, exponent: u64) -> Pat {
    Pat::Pow(Box::new(base), exponent)
}

fn var(index: u8) -> Pat {
    Pat::Var(index)
}

fn int_const(value: i64) -> Pat {
    Pat::ConstInt(value)
}

/// The types of the two operands of an opcode whose result has the type
/// `result`: the row of the opcode on that result.
fn operand_types(op: BinOp, result: Ty) -> (Ty, Ty) {
    match op {
        BinOp::IAdd | BinOp::ISub | BinOp::IMul | BinOp::IFloorDiv | BinOp::IMod => {
            (Ty::Int, Ty::Int)
        }
        BinOp::BAnd | BinOp::BOr | BinOp::BXor if result == Ty::Int => (Ty::Int, Ty::Int),
        BinOp::BAnd | BinOp::BOr | BinOp::BXor => (Ty::Bool, Ty::Bool),
        BinOp::BEq | BinOp::BNe => (Ty::Bool, Ty::Bool),
        BinOp::IEq | BinOp::INe | BinOp::ILt | BinOp::ILe | BinOp::IGt | BinOp::IGe => {
            (Ty::Int, Ty::Int)
        }
        BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv => (Ty::Float, Ty::Float),
        BinOp::FEq | BinOp::FNe | BinOp::FLt | BinOp::FLe | BinOp::FGt | BinOp::FGe => {
            (Ty::Float, Ty::Float)
        }
    }
}

/// Records the type of every variable of the pattern, given the type of the
/// pattern at this position, and checks that the pattern is well typed.
fn var_types(pat: &Pat, at: Ty, out: &mut Vec<Option<Ty>>) {
    match pat {
        Pat::Var(index) => {
            let index = usize::from(*index);
            if out.len() <= index {
                out.resize(index + 1, None);
            }
            if let Some(held) = out[index] {
                assert_eq!(held, at, "a variable of the rule has two types");
            }
            out[index] = Some(at);
        }
        Pat::ConstInt(_) | Pat::ConstPow2(_) | Pat::ConstLowBits(_) => assert_eq!(at, Ty::Int),
        Pat::ConstBool(_) => assert_eq!(at, Ty::Bool),
        Pat::ConstFloat(_) => assert_eq!(at, Ty::Float),
        Pat::Un(op, operand) => {
            let operand_at = match op {
                UnOp::INeg | UnOp::BNot | UnOp::Truthy => Ty::Int,
                UnOp::B2I => Ty::Bool,
                UnOp::FNeg => Ty::Float,
            };
            assert_eq!(op.result_ty(operand_at), Some(at));
            var_types(operand, operand_at, out);
        }
        Pat::Bin(op, lhs, rhs) => {
            let (lhs_at, rhs_at) = operand_types(*op, at);
            var_types(lhs, lhs_at, out);
            var_types(rhs, rhs_at, out);
        }
        Pat::Pow(base, _) | Pat::Shift(_, base, _) => {
            assert_eq!(at, Ty::Int);
            var_types(base, Ty::Int, out);
        }
    }
}

/// The constant a count pattern names on the counts of the instantiation.
fn count_of(count_pat: &CountPat, counts: &[u32]) -> u32 {
    match count_pat {
        CountPat::Const(k) => *k,
        CountPat::Var(index) => counts[usize::from(*index)],
        CountPat::Sum(lhs, rhs) => counts[usize::from(*lhs)] + counts[usize::from(*rhs)],
    }
}

#[allow(clippy::too_many_arguments)]
fn emit(
    pat: &Pat,
    instrs: &mut Vec<Node<Instr>>,
    placed: &mut [Option<Instr>],
    counts: &[u32],
    constants: &[Option<i64>],
) -> Instr {
    let fresh = |node: Node<Instr>, instrs: &mut Vec<Node<Instr>>| {
        let at = instrs.len();
        instrs.push(node);
        at
    };
    match pat {
        Pat::Var(index) => {
            let slot = usize::from(*index);
            if let Some(at) = placed[slot] {
                return at;
            }
            let at = match constants[slot] {
                Some(value) => fresh(Node::ConstInt(value), instrs),
                None => fresh(Node::Input(u32::from(*index)), instrs),
            };
            placed[slot] = Some(at);
            at
        }
        Pat::ConstInt(value) => fresh(Node::ConstInt(*value), instrs),
        Pat::ConstBool(value) => fresh(Node::ConstBool(*value), instrs),
        Pat::ConstFloat(value) => fresh(Node::ConstFloat(*value), instrs),
        Pat::ConstPow2(count_pat) => fresh(
            Node::ConstInt((1u64 << count_of(count_pat, counts)) as i64),
            instrs,
        ),
        Pat::ConstLowBits(count_pat) => fresh(
            Node::ConstInt(((1u64 << count_of(count_pat, counts)) - 1) as i64),
            instrs,
        ),
        Pat::Un(op, operand) => {
            let operand = emit(operand, instrs, placed, counts, constants);
            fresh(Node::Unary { op: *op, operand }, instrs)
        }
        Pat::Shift(op, operand, count_pat) => {
            let operand = emit(operand, instrs, placed, counts, constants);
            fresh(
                Node::Shift {
                    op: *op,
                    operand,
                    count: count_of(count_pat, counts),
                },
                instrs,
            )
        }
        Pat::Bin(op, lhs, rhs) => {
            let lhs = emit(lhs, instrs, placed, counts, constants);
            let rhs = emit(rhs, instrs, placed, counts, constants);
            fresh(Node::Binary { op: *op, lhs, rhs }, instrs)
        }
        Pat::Pow(base, exponent) => {
            let base = emit(base, instrs, placed, counts, constants);
            fresh(
                Node::IPow {
                    base,
                    exponent: *exponent,
                },
                instrs,
            )
        }
    }
}

/// The variables of a rule that its validator binds to a constant: the
/// divisor of I12. They are emitted as a constant of the small domain
/// instead of an input, and the enumeration of the values skips them.
fn constant_vars(rule: &Rule) -> Vec<Option<i64>> {
    let mut types = Vec::new();
    var_types(&rule.left, rule.ty, &mut types);
    var_types(&rule.right, rule.ty, &mut types);
    let mut constants = vec![None; types.len()];
    if rule.id == RuleId::DivModIdentity {
        constants[1] = Some(DIVISORS[0]);
    }
    constants
}

/// The two sides of the rule as two regions over the same inputs, one input
/// per variable of the rule that is not a constant, for the given counts.
fn sides(rule: &Rule, counts: &[u32], constants: &[Option<i64>]) -> (Region, Region) {
    let mut types = Vec::new();
    var_types(&rule.left, rule.ty, &mut types);
    var_types(&rule.right, rule.ty, &mut types);
    let inputs: Vec<Ty> = types
        .iter()
        .zip(constants)
        .filter(|(_, constant)| constant.is_none())
        .map(|(ty, _)| ty.expect("a variable of the rule has no type"))
        .collect();
    let region_of = |pat: &Pat| {
        let mut instrs = Vec::new();
        let mut placed = vec![None; types.len()];
        let root = emit(pat, &mut instrs, &mut placed, counts, constants);
        Region {
            inputs: inputs.clone(),
            instrs,
            roots: vec![root],
        }
    };
    let sides = (region_of(&rule.left), region_of(&rule.right));
    sides
        .0
        .check()
        .expect("the left side is a region of the subset");
    sides
        .1
        .check()
        .expect("the right side is a region of the subset");
    sides
}

/// Every assignment of the counts of a rule: each count from 0 to 63, the
/// whole domain of the count of a shift of the subset.
fn count_assignments(rule: &Rule) -> Vec<Vec<u32>> {
    let count_vars = rules::rule_count_vars(rule);
    let mut all = vec![Vec::new()];
    for _ in 0..count_vars {
        all = all
            .into_iter()
            .flat_map(|prefix| {
                (0u32..64).map(move |count| {
                    let mut next = prefix.clone();
                    next.push(count);
                    next
                })
            })
            .collect();
    }
    all
}

/// Whether the counts satisfy every condition of the rule.
fn accepted(rule: &Rule, counts: &[u32]) -> bool {
    let bound: Vec<Option<u32>> = counts.iter().map(|count| Some(*count)).collect();
    rule.guards.iter().all(|guard| guard.holds(&bound))
}

/// Every assignment of a value of the small domain to each input.
fn assignments(inputs: &[Ty]) -> Vec<Vec<Value>> {
    let mut all = vec![Vec::new()];
    for ty in inputs {
        let domain: Vec<Value> = match ty {
            Ty::Int => INTS.iter().map(|v| Value::Int(*v)).collect(),
            Ty::Bool => BOOLS.iter().map(|b| Value::Bool(*b)).collect(),
            Ty::Float => FLOATS.iter().map(|f| Value::Float(*f)).collect(),
        };
        all = all
            .into_iter()
            .flat_map(|prefix| {
                domain.iter().map(move |value| {
                    let mut next = prefix.clone();
                    next.push(*value);
                    next
                })
            })
            .collect();
    }
    all
}

/// Whether two values agree: the same value, or two NaNs, whose bits the
/// language does not fix (CMP-7).
fn agree(lhs: &Value, rhs: &Value) -> bool {
    match (lhs, rhs) {
        (Value::Float(a), Value::Float(b)) => a == b || (a.is_nan() && b.is_nan()),
        _ => lhs == rhs,
    }
}

/// Whether the roots of two regions agree on the same inputs.
fn roots_agree(lhs: &[Value], rhs: &[Value]) -> bool {
    lhs.len() == rhs.len() && lhs.iter().zip(rhs).all(|(a, b)| agree(a, b))
}

/// Every choice of the constant divisor of the small domain, when the rule
/// binds a variable to a constant; otherwise the variables as inputs.
fn divisors(base: &[Option<i64>]) -> Vec<Vec<Option<i64>>> {
    match base.iter().position(Option::is_some) {
        None => vec![base.to_vec()],
        Some(slot) => DIVISORS
            .iter()
            .map(|&divisor| {
                let mut constants = base.to_vec();
                constants[slot] = Some(divisor);
                constants
            })
            .collect(),
    }
}

/// Checks the rule on every assignment of the small domain to its variables
/// and of the counts its condition accepts: the left side and the right side
/// give the same value. Returns the first assignment on which they differ.
fn check_rule(rule: &Rule) -> Result<(), String> {
    for constants in divisors(&constant_vars(rule)) {
        for counts in count_assignments(rule) {
            if !accepted(rule, &counts) {
                continue;
            }
            let (left, right) = sides(rule, &counts, &constants);
            for values in assignments(&left.inputs) {
                let lhs = left.eval_roots(&values).expect("the left side is a region");
                let rhs = right
                    .eval_roots(&values)
                    .expect("the right side is a region");
                let divisor = constants.iter().find_map(|c| *c);
                if !roots_agree(&lhs, &rhs) {
                    return Err(format!(
                        "{} ({}): on {values:?}{divisor:?} with counts {counts:?} the left side gives {lhs:?} and the right side {rhs:?}",
                        rule.id,
                        rule.id.statement()
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The graph of the region after the rounds of the proposed limits, and every
/// rule instance the rounds recorded, whether or not a better region exists.
fn saturate(region: &Region) -> (EGraph, Vec<RuleInstance>) {
    let (mut graph, _) = EGraph::from_region(region).expect("the region is valid");
    let mut stats = Statistics::default();
    let mut witness = Vec::new();
    for _ in 0..Limits::PROPOSED.max_rounds {
        let changed = rules::run_round(
            &mut graph,
            &Limits::PROPOSED,
            None,
            &mut stats,
            &mut witness,
        )
        .expect("no limit is reached on a region of this size");
        if !changed {
            break;
        }
    }
    (graph, witness)
}

/// The left side of the rule on a concrete instantiation of its counts and
/// of its constant divisor, in the subset.
fn concrete_left(rule: &Rule) -> Region {
    let count_vars = rules::rule_count_vars(rule);
    let counts: Vec<u32> = (0..count_vars as u32).map(|index| 2 + index % 2).collect();
    assert!(accepted(rule, &counts), "{}", rule.id.statement());
    let mut constants = constant_vars(rule);
    if let Some(slot) = constants.iter_mut().find(|c| c.is_some()) {
        *slot = Some(3);
    }
    sides(rule, &counts, &constants).0
}

fn values() -> Vec<Value> {
    INTS.iter()
        .map(|v| Value::Int(*v))
        .chain(BOOLS.iter().map(|b| Value::Bool(*b)))
        .chain(FLOATS.iter().map(|f| Value::Float(*f)))
        .collect()
}

#[test]
fn the_table_holds_the_rules_of_the_recommendation_only() {
    assert_eq!(RULE_TABLE_VERSION, 2);
    let table = rules::table();
    let ids: BTreeSet<RuleId> = table.iter().map(|rule| rule.id).collect();
    assert_eq!(
        ids.len(),
        table.len(),
        "two entries have the same identifier"
    );
    assert_eq!(table.len(), 58);
    let sources: BTreeSet<&str> = table.iter().map(|rule| rule.id.source()).collect();
    assert_eq!(sources, SOURCES_OF_THE_TABLE.into_iter().collect());
    // F08 and I13 are applied outside the pattern table: by the constant
    // folding and by the hash-consing.
    assert!(!table.iter().any(|rule| rule.id == RuleId::ConstantFold));
    assert!(
        !table
            .iter()
            .any(|rule| rule.id == RuleId::CommonSubexpression)
    );
}

#[test]
fn every_rule_preserves_the_value_on_exhaustive_small_inputs() {
    for rule in rules::table() {
        check_rule(rule).unwrap_or_else(|error| panic!("{error}"));
    }
}

#[test]
fn the_check_detects_a_wrong_rule() {
    let wrong = [
        Rule {
            id: RuleId::AddZero,
            ty: Ty::Int,
            left: bin(BinOp::IAdd, var(0), int_const(1)),
            right: var(0),
            guards: Vec::new(),
        },
        Rule {
            id: RuleId::LtGt,
            ty: Ty::Bool,
            left: bin(BinOp::ILt, var(0), var(1)),
            right: bin(BinOp::ILt, var(1), var(0)),
            guards: Vec::new(),
        },
        Rule {
            id: RuleId::PowSquare,
            ty: Ty::Int,
            left: pow(var(0), 2),
            right: var(0),
            guards: Vec::new(),
        },
        Rule {
            id: RuleId::AddSubCancel,
            ty: Ty::Int,
            left: bin(BinOp::ISub, bin(BinOp::IAdd, var(0), var(1)), int_const(1)),
            right: var(0),
            guards: Vec::new(),
        },
    ];
    for rule in &wrong {
        assert!(
            check_rule(rule).is_err(),
            "the wrong rule {} was not detected",
            rule.id.statement()
        );
    }
}

#[test]
fn the_conditions_are_checked_on_the_counts_of_an_instance() {
    // I05 without its condition: at k = 63 the divisor is the smallest int.
    let unguarded = Rule {
        id: RuleId::FloorDivPow2ToShift,
        ty: Ty::Int,
        left: bin(BinOp::IFloorDiv, var(0), Pat::ConstPow2(CountPat::Var(0))),
        right: Pat::Shift(ShiftOp::Right, Box::new(var(0)), CountPat::Var(0)),
        guards: Vec::new(),
    };
    let error = check_rule(&unguarded).expect_err("I05 at k = 63 differs");
    assert!(error.contains("counts [63]"), "{error}");
    // I06 without its condition.
    let unguarded = Rule {
        id: RuleId::ModPow2ToMask,
        ty: Ty::Int,
        left: bin(BinOp::IMod, var(0), Pat::ConstPow2(CountPat::Var(0))),
        right: bin(BinOp::BAnd, var(0), Pat::ConstLowBits(CountPat::Var(0))),
        guards: Vec::new(),
    };
    let error = check_rule(&unguarded).expect_err("I06 at k = 63 differs");
    assert!(error.contains("counts [63]"), "{error}");
    // The guard of the table refuses 63 and accepts 62.
    let guard = Guard::Range {
        count: 0,
        min: 0,
        max: 62,
    };
    assert!(guard.holds(&[Some(62)]));
    assert!(!guard.holds(&[Some(63)]));
    assert!(!guard.holds(&[None]));
    let sum = Guard::SumAtMost {
        lhs: 0,
        rhs: 1,
        max: 63,
    };
    assert!(sum.holds(&[Some(31), Some(32)]));
    assert!(!sum.holds(&[Some(32), Some(32)]));
    assert!(!sum.holds(&[Some(1)]));
}

#[test]
fn every_rule_is_applied_and_its_instances_validate() {
    for rule in rules::table() {
        let left = concrete_left(rule);
        let (graph, applied) = saturate(&left);
        assert!(
            applied.iter().any(|instance| instance.rule == rule.id),
            "the pass never applied {} ({})",
            rule.id,
            rule.id.statement()
        );
        for instance in &applied {
            rules::validate(instance, &graph).unwrap_or_else(|error| {
                panic!("the instance {instance:?} does not validate: {error}")
            });
        }
        let outcome = rewrite(&left, &Limits::PROPOSED, &Policy::PROPOSED).expect("valid region");
        for values in assignments(&left.inputs) {
            let before = left.eval_roots(&values).expect("the region is valid");
            let after = outcome
                .candidate
                .eval_roots(&values)
                .expect("the candidate is a region");
            assert!(
                roots_agree(&before, &after),
                "{} changed the value on {values:?}",
                rule.id
            );
        }
    }
}

#[test]
fn the_constant_folding_gives_the_value_of_the_semantics() {
    let mut graph = EGraph::new();
    let class_of = |graph: &mut EGraph, value: Value| -> Id {
        let (node, _) = graph.add(rules::node_of_value(value));
        graph.class_of_node(node)
    };
    let mut checks = 0usize;
    for op in [UnOp::INeg, UnOp::BNot, UnOp::B2I, UnOp::Truthy, UnOp::FNeg] {
        for a in values() {
            let Some(expected) = op.eval(a) else {
                continue;
            };
            let operand = class_of(&mut graph, a);
            let (node, _) = graph.add(Node::Unary { op, operand });
            assert_eq!(
                rules::fold(graph.canonical_node(node), &graph),
                Some(expected)
            );
            checks += 1;
        }
    }
    let binary_ops = [
        BinOp::IAdd,
        BinOp::ISub,
        BinOp::IMul,
        BinOp::BAnd,
        BinOp::BOr,
        BinOp::BXor,
        BinOp::BEq,
        BinOp::BNe,
        BinOp::IEq,
        BinOp::INe,
        BinOp::ILt,
        BinOp::ILe,
        BinOp::IGt,
        BinOp::IGe,
        BinOp::IFloorDiv,
        BinOp::IMod,
        BinOp::FAdd,
        BinOp::FSub,
        BinOp::FMul,
        BinOp::FDiv,
        BinOp::FEq,
        BinOp::FNe,
        BinOp::FLt,
        BinOp::FLe,
        BinOp::FGt,
        BinOp::FGe,
    ];
    let mut folded = 0usize;
    for op in binary_ops {
        for a in values() {
            for b in values() {
                let Some(expected) = op.eval(a, b) else {
                    continue;
                };
                let lhs = class_of(&mut graph, a);
                let rhs = class_of(&mut graph, b);
                let (node, _) = graph.add(Node::Binary { op, lhs, rhs });
                assert_eq!(
                    rules::fold(graph.canonical_node(node), &graph),
                    Some(expected)
                );
                folded += 1;
            }
        }
    }
    for a in INTS {
        for exponent in [0u64, 1, 2, 3, 5, 63, 64, 65] {
            let base = class_of(&mut graph, Value::Int(a));
            let (node, _) = graph.add(Node::IPow { base, exponent });
            assert_eq!(
                rules::fold(graph.canonical_node(node), &graph),
                Some(Value::Int(wrapping_pow(a, exponent)))
            );
            checks += 1;
        }
        for count in [0u32, 1, 7, 63] {
            let operand = class_of(&mut graph, Value::Int(a));
            for op in [ShiftOp::Left, ShiftOp::Right] {
                let (node, _) = graph.add(Node::Shift { op, operand, count });
                assert_eq!(
                    rules::fold(graph.canonical_node(node), &graph),
                    op.eval(a, count)
                );
                checks += 1;
            }
        }
    }
    // Three unary opcodes on seven ints, `b2i` on two bools, `fneg` on
    // fifteen floats; the power on seven bases and eight exponents; the two
    // shifts on seven ints and four counts.
    assert_eq!(
        checks,
        3 * 7 + 2 + FLOATS.len() + INTS.len() * 8 + INTS.len() * 8
    );
    // The divisions and remainders by 0 (seven divisors) and the smallest
    // int by -1, and the float divisions by a zero (two), raise: they are
    // never folded. The other rows fold on every pair of their kind.
    let int_pairs = INTS.len() * INTS.len();
    let bool_pairs = BOOLS.len() * BOOLS.len();
    let float_pairs = FLOATS.len() * FLOATS.len();
    assert_eq!(
        folded,
        12 * int_pairs
            + 2 * (int_pairs - INTS.len() - 1)
            + 5 * bool_pairs
            + 9 * float_pairs
            + float_pairs
            - 2 * FLOATS.len()
    );
    graph.check().expect("the graph keeps its invariants");

    let mut graph = EGraph::with_input_types(vec![Ty::Int]);
    let (x, _) = graph.add(Node::Input(0));
    let (node, _) = graph.add(Node::Unary {
        op: UnOp::INeg,
        operand: graph.class_of_node(x),
    });
    assert_eq!(rules::fold(graph.canonical_node(node), &graph), None);
}

#[test]
fn the_power_wraps_like_repeated_multiplication() {
    for a in INTS {
        for exponent in 0u64..=70 {
            let expected = (0..exponent).fold(1i64, |acc, _| acc.wrapping_mul(a));
            assert_eq!(wrapping_pow(a, exponent), expected, "{a} ** {exponent}");
        }
    }
    assert_eq!(wrapping_pow(2, 64), 0);
    assert_eq!(wrapping_pow(0, 0), 1);
    assert_eq!(wrapping_pow(i64::MIN, 1), i64::MIN);
}

#[test]
fn a_forged_fold_is_rejected() {
    let mut graph = EGraph::new();
    let (a, _) = graph.add(Node::ConstInt(20));
    let (b, _) = graph.add(Node::ConstInt(22));
    let (sum, _) = graph.add(Node::Binary {
        op: BinOp::IAdd,
        lhs: graph.class_of_node(a),
        rhs: graph.class_of_node(b),
    });
    let (c, _) = graph.add(Node::ConstInt(42));
    let merged = graph.union(graph.class_of_node(sum), graph.class_of_node(c));
    assert!(merged);
    graph.rebuild();
    let canonical = graph.canonical_node(sum);
    let good = RuleInstance {
        rule: RuleId::ConstantFold,
        matched: vec![canonical],
        built: Some(Node::ConstInt(42)),
    };
    assert_eq!(rules::validate(&good, &graph), Ok(()));
    let forged = RuleInstance {
        rule: RuleId::ConstantFold,
        matched: vec![canonical],
        built: Some(Node::ConstInt(43)),
    };
    assert_eq!(rules::validate(&forged, &graph), Err(Invalid::Built));
}

#[test]
fn a_forged_condition_or_divisor_is_rejected() {
    // `a // 4` made equal to `a >> 1`: the two sides are in one class, but
    // the right side the rule builds on the exponent of 4 is `a >> 2`.
    let mut graph = EGraph::with_input_types(vec![Ty::Int]);
    let (a, _) = graph.add(Node::Input(0));
    let a = graph.class_of_node(a);
    let (four, _) = graph.add(Node::ConstInt(4));
    let (div, _) = graph.add(Node::Binary {
        op: BinOp::IFloorDiv,
        lhs: a,
        rhs: graph.class_of_node(four),
    });
    let (wrong, _) = graph.add(Node::Shift {
        op: ShiftOp::Right,
        operand: a,
        count: 1,
    });
    assert!(graph.union(graph.class_of_node(div), graph.class_of_node(wrong)));
    graph.rebuild();
    let forged = RuleInstance {
        rule: RuleId::FloorDivPow2ToShift,
        matched: vec![graph.canonical_node(div)],
        built: Some(graph.canonical_node(wrong)),
    };
    // The e-node the rule builds is in the graph but not in the class: the
    // instance is refused on its right side.
    let (right, _) = graph.add(Node::Shift {
        op: ShiftOp::Right,
        operand: a,
        count: 2,
    });
    graph.rebuild();
    assert_eq!(rules::validate(&forged, &graph), Err(Invalid::Built));
    assert!(graph.union(graph.class_of_node(div), graph.class_of_node(right)));
    graph.rebuild();
    let good = RuleInstance {
        rule: RuleId::FloorDivPow2ToShift,
        matched: vec![graph.canonical_node(div)],
        built: Some(graph.canonical_node(right)),
    };
    assert_eq!(rules::validate(&good, &graph), Ok(()));
    // I12 by -1: the divisor class holds -1.
    let mut graph = EGraph::with_input_types(vec![Ty::Int]);
    let (a, _) = graph.add(Node::Input(0));
    let (minus_one, _) = graph.add(Node::ConstInt(-1));
    let a = graph.class_of_node(a);
    let divisor = graph.class_of_node(minus_one);
    let (q, _) = graph.add(Node::Binary {
        op: BinOp::IFloorDiv,
        lhs: a,
        rhs: divisor,
    });
    let (r, _) = graph.add(Node::Binary {
        op: BinOp::IMod,
        lhs: a,
        rhs: divisor,
    });
    let (qb, _) = graph.add(Node::Binary {
        op: BinOp::IMul,
        lhs: graph.class_of_node(q),
        rhs: divisor,
    });
    let (sum, _) = graph.add(Node::Binary {
        op: BinOp::IAdd,
        lhs: graph.class_of_node(qb),
        rhs: graph.class_of_node(r),
    });
    graph.union(graph.class_of_node(sum), a);
    graph.rebuild();
    let instance = RuleInstance {
        rule: RuleId::DivModIdentity,
        matched: vec![
            graph.canonical_node(sum),
            graph.canonical_node(qb),
            graph.canonical_node(q),
            graph.canonical_node(r),
        ],
        built: None,
    };
    assert_eq!(rules::validate(&instance, &graph), Err(Invalid::Divisor));
}
