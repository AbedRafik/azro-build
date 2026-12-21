//! Every rule of the table preserves the value of its left side on an
//! exhaustive enumeration of a small domain of its variables, the constant
//! folding gives the value of the semantics of Azro, and the pass applies
//! each rule of the table at least once, with a witness an independent
//! validator accepts.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use azro_egraph::egraph::{EGraph, Id};
use azro_egraph::pass::{Limits, Policy, Statistics, rewrite};
use azro_egraph::rules::{self, Invalid, Pat, RULE_TABLE_VERSION, Rule, RuleId, RuleInstance};
use azro_egraph::term::{BinOp, Instr, Node, Region, Ty, UnOp, Value, wrapping_pow};

const INTS: [i64; 7] = [i64::MIN, -2, -1, 0, 1, 2, i64::MAX];
const BOOLS: [bool; 2] = [false, true];
const SOURCES_OF_THE_SUBSET: [&str; 9] =
    ["I01", "I02", "I03", "I07", "I08", "I09", "I10", "B", "T"];
const SOURCES_HELD_BACK: [&str; 5] = ["I04", "I05", "I06", "I11", "I12"];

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
        BinOp::IAdd | BinOp::ISub | BinOp::IMul => (Ty::Int, Ty::Int),
        BinOp::BAnd | BinOp::BOr | BinOp::BXor if result == Ty::Int => (Ty::Int, Ty::Int),
        BinOp::BAnd | BinOp::BOr | BinOp::BXor => (Ty::Bool, Ty::Bool),
        BinOp::BEq | BinOp::BNe => (Ty::Bool, Ty::Bool),
        BinOp::IEq | BinOp::INe | BinOp::ILt | BinOp::ILe | BinOp::IGt | BinOp::IGe => {
            (Ty::Int, Ty::Int)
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
        Pat::ConstInt(_) => assert_eq!(at, Ty::Int),
        Pat::ConstBool(_) => assert_eq!(at, Ty::Bool),
        Pat::Un(op, operand) => {
            let operand_at = match op {
                UnOp::INeg | UnOp::BNot | UnOp::Truthy => Ty::Int,
                UnOp::B2I => Ty::Bool,
            };
            assert_eq!(op.result_ty(operand_at), Some(at));
            var_types(operand, operand_at, out);
        }
        Pat::Bin(op, lhs, rhs) => {
            let (lhs_at, rhs_at) = operand_types(*op, at);
            var_types(lhs, lhs_at, out);
            var_types(rhs, rhs_at, out);
        }
        Pat::Pow(base, _) => {
            assert_eq!(at, Ty::Int);
            var_types(base, Ty::Int, out);
        }
    }
}

fn emit(pat: &Pat, instrs: &mut Vec<Node<Instr>>, placed: &mut [Option<Instr>]) -> Instr {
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
            let at = fresh(Node::Input(u32::from(*index)), instrs);
            placed[slot] = Some(at);
            at
        }
        Pat::ConstInt(value) => fresh(Node::ConstInt(*value), instrs),
        Pat::ConstBool(value) => fresh(Node::ConstBool(*value), instrs),
        Pat::Un(op, operand) => {
            let operand = emit(operand, instrs, placed);
            fresh(Node::Unary { op: *op, operand }, instrs)
        }
        Pat::Bin(op, lhs, rhs) => {
            let lhs = emit(lhs, instrs, placed);
            let rhs = emit(rhs, instrs, placed);
            fresh(Node::Binary { op: *op, lhs, rhs }, instrs)
        }
        Pat::Pow(base, exponent) => {
            let base = emit(base, instrs, placed);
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

/// The two sides of the rule as two regions over the same inputs, one input
/// per variable of the rule.
fn sides(rule: &Rule) -> (Region, Region) {
    let mut types = Vec::new();
    var_types(&rule.left, rule.ty, &mut types);
    var_types(&rule.right, rule.ty, &mut types);
    let inputs: Vec<Ty> = types
        .iter()
        .map(|ty| ty.expect("a variable of the rule has no type"))
        .collect();
    let region_of = |pat: &Pat| {
        let mut instrs = Vec::new();
        let mut placed = vec![None; inputs.len()];
        let root = emit(pat, &mut instrs, &mut placed);
        Region {
            inputs: inputs.clone(),
            instrs,
            roots: vec![root],
        }
    };
    (region_of(&rule.left), region_of(&rule.right))
}

/// Every assignment of a value of the small domain to each input.
fn assignments(inputs: &[Ty]) -> Vec<Vec<Value>> {
    let mut all = vec![Vec::new()];
    for ty in inputs {
        let domain: Vec<Value> = match ty {
            Ty::Int => INTS.iter().map(|v| Value::Int(*v)).collect(),
            Ty::Bool => BOOLS.iter().map(|b| Value::Bool(*b)).collect(),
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

/// Checks the rule on every assignment of the small domain to its variables:
/// the left side and the right side give the same value. Returns the first
/// assignment on which they differ.
fn check_rule(rule: &Rule) -> Result<(), String> {
    let (left, right) = sides(rule);
    for values in assignments(&left.inputs) {
        let lhs = left.eval_roots(&values).expect("the left side is a region");
        let rhs = right
            .eval_roots(&values)
            .expect("the right side is a region");
        if lhs != rhs {
            return Err(format!(
                "{} ({}): on {values:?} the left side gives {lhs:?} and the right side {rhs:?}",
                rule.id,
                rule.id.statement()
            ));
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

fn values() -> Vec<Value> {
    INTS.iter()
        .map(|v| Value::Int(*v))
        .chain(BOOLS.iter().map(|b| Value::Bool(*b)))
        .collect()
}

#[test]
fn the_table_holds_the_rules_of_the_subset_only() {
    assert_eq!(RULE_TABLE_VERSION, 1);
    let table = rules::table();
    let ids: BTreeSet<RuleId> = table.iter().map(|rule| rule.id).collect();
    assert_eq!(
        ids.len(),
        table.len(),
        "two entries have the same identifier"
    );
    assert_eq!(table.len(), 41);
    let sources: BTreeSet<&str> = table.iter().map(|rule| rule.id.source()).collect();
    assert_eq!(sources, SOURCES_OF_THE_SUBSET.into_iter().collect());
    for held_back in SOURCES_HELD_BACK {
        assert!(
            !sources.contains(held_back),
            "{held_back} uses an instruction outside the subset"
        );
    }
}

#[test]
fn every_rule_preserves_the_value_on_exhaustive_small_inputs() {
    for rule in rules::table() {
        let checked = assignments(&sides(rule).0.inputs).len();
        check_rule(rule).unwrap_or_else(|error| panic!("{error} after {checked} inputs"));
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
        },
        Rule {
            id: RuleId::LtGt,
            ty: Ty::Bool,
            left: bin(BinOp::ILt, var(0), var(1)),
            right: bin(BinOp::ILt, var(1), var(0)),
        },
        Rule {
            id: RuleId::PowSquare,
            ty: Ty::Int,
            left: pow(var(0), 2),
            right: var(0),
        },
        Rule {
            id: RuleId::AddSubCancel,
            ty: Ty::Int,
            left: bin(BinOp::ISub, bin(BinOp::IAdd, var(0), var(1)), int_const(1)),
            right: var(0),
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
fn every_rule_is_applied_and_its_instances_validate() {
    for rule in rules::table() {
        let (left, _) = sides(rule);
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
            assert_eq!(before, after, "{} changed the value", rule.id);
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
    for op in [UnOp::INeg, UnOp::BNot, UnOp::B2I, UnOp::Truthy] {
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
    ];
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
                checks += 1;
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
    }
    // Two unary opcodes on the seven ints, `b2i` on the two bools, `truthy`
    // on the seven ints; three opcodes and six comparisons on 7 x 7 ints,
    // three opcodes on 7 x 7 ints and 2 x 2 bools, two opcodes on 2 x 2
    // bools; the power on seven bases and eight exponents.
    assert_eq!(
        checks,
        2 * 7 + 2 + 7 + 3 * 49 + 6 * 49 + 3 * (49 + 4) + 2 * 4 + INTS.len() * 8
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
