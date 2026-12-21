//! The pass: known rewrites, equivalence on random regions, determinism,
//! the limits and the policy that accepts a candidate.

#![forbid(unsafe_code)]

use std::time::{Duration, Instant};

use azro_egraph::egraph::EGraph;
use azro_egraph::extract::{CostModel, Extraction, Metrics};
use azro_egraph::pass::{Limits, Outcome, PassError, Policy, Statistics, StopReason, rewrite};
use azro_egraph::rules::{self, Abort};
use azro_egraph::term::{BinOp, Instr, Node, Region, RegionError, Ty, UnOp, Value};

const INTS: [i64; 7] = [i64::MIN, -2, -1, 0, 1, 2, i64::MAX];
const BOOLS: [bool; 2] = [false, true];
const INT_UNARY: [UnOp; 3] = [UnOp::INeg, UnOp::BNot, UnOp::Truthy];
const INT_BINARY: [BinOp; 6] = [
    BinOp::IAdd,
    BinOp::ISub,
    BinOp::IMul,
    BinOp::BAnd,
    BinOp::BOr,
    BinOp::BXor,
];
const COMPARE: [BinOp; 6] = [
    BinOp::IEq,
    BinOp::INe,
    BinOp::ILt,
    BinOp::ILe,
    BinOp::IGt,
    BinOp::IGe,
];
const BOOL_BINARY: [BinOp; 5] = [BinOp::BAnd, BinOp::BOr, BinOp::BXor, BinOp::BEq, BinOp::BNe];
const EXPONENTS: [u64; 6] = [0, 1, 2, 3, 5, 7];

fn ci(value: i64) -> Node<Instr> {
    Node::ConstInt(value)
}

fn input(index: u32) -> Node<Instr> {
    Node::Input(index)
}

fn bin(op: BinOp, lhs: Instr, rhs: Instr) -> Node<Instr> {
    Node::Binary { op, lhs, rhs }
}

fn region(inputs: usize, instrs: Vec<Node<Instr>>, roots: Vec<Instr>) -> Region {
    Region {
        inputs: vec![Ty::Int; inputs],
        instrs,
        roots,
    }
}

fn run(region: &Region) -> Outcome {
    rewrite(region, &Limits::PROPOSED, &Policy::PROPOSED).expect("the region is valid")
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

fn assert_same_roots(before: &Region, after: &Region, what: &str) {
    assert_eq!(before.roots.len(), after.roots.len(), "{what}");
    for values in assignments(&before.inputs) {
        let lhs = before.eval_roots(&values).expect("the input is a region");
        let rhs = after
            .eval_roots(&values)
            .unwrap_or_else(|| panic!("{what}: the candidate does not take the same inputs"));
        assert_eq!(lhs, rhs, "{what} changed the value on {values:?}");
    }
}

/// The graph of the last complete round of the pass, rebuilt by running the
/// same number of rounds as the pass did.
fn replay(region: &Region, rounds: u32) -> EGraph {
    let (mut graph, _) = EGraph::from_region(region).expect("the region is valid");
    let mut stats = Statistics::default();
    let mut witness = Vec::new();
    for _ in 0..rounds {
        rules::run_round(
            &mut graph,
            &Limits::PROPOSED,
            None,
            &mut stats,
            &mut witness,
        )
        .expect("no limit is reached on a region of this size");
    }
    graph
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn pick(rng: &mut Rng, tys: &[Ty], ty: Ty) -> Instr {
    let candidates: Vec<Instr> = tys
        .iter()
        .enumerate()
        .filter(|(_, held)| **held == ty)
        .map(|(index, _)| index)
        .collect();
    candidates[rng.below(candidates.len())]
}

/// A random region of the subset over two `int` inputs and one `bool` input.
fn random_region(rng: &mut Rng) -> Region {
    let inputs = vec![Ty::Int, Ty::Int, Ty::Bool];
    let mut instrs: Vec<Node<Instr>> = (0u32..3).map(Node::Input).collect();
    let mut tys = inputs.clone();
    for _ in 0..4 + rng.below(9) {
        let int = |rng: &mut Rng| pick(rng, &tys, Ty::Int);
        let boolean = |rng: &mut Rng| pick(rng, &tys, Ty::Bool);
        let node = match rng.below(8) {
            0 => Node::ConstInt(INTS[rng.below(INTS.len())]),
            1 => Node::ConstBool(rng.below(2) == 1),
            2 => Node::Unary {
                op: INT_UNARY[rng.below(INT_UNARY.len())],
                operand: int(rng),
            },
            3 => Node::Unary {
                op: UnOp::B2I,
                operand: boolean(rng),
            },
            4 => Node::Binary {
                op: INT_BINARY[rng.below(INT_BINARY.len())],
                lhs: int(rng),
                rhs: int(rng),
            },
            5 => Node::Binary {
                op: COMPARE[rng.below(COMPARE.len())],
                lhs: int(rng),
                rhs: int(rng),
            },
            6 => Node::Binary {
                op: BOOL_BINARY[rng.below(BOOL_BINARY.len())],
                lhs: boolean(rng),
                rhs: boolean(rng),
            },
            _ => Node::IPow {
                base: int(rng),
                exponent: EXPONENTS[rng.below(EXPONENTS.len())],
            },
        };
        let ty = node
            .ty(&|operand| Some(tys[operand]), &|index| {
                inputs.get(index as usize).copied()
            })
            .expect("a generated instruction is well typed");
        tys.push(ty);
        instrs.push(node);
    }
    let roots = (0..1 + rng.below(3))
        .map(|_| rng.below(instrs.len()))
        .collect();
    Region {
        inputs,
        instrs,
        roots,
    }
}

#[test]
fn the_proposed_limits_and_policy_are_those_of_the_research() {
    assert_eq!(Limits::PROPOSED.max_nodes, 10_000);
    assert_eq!(Limits::PROPOSED.max_rounds, 3);
    assert_eq!(Limits::PROPOSED.max_memory_bytes, 256 << 20);
    assert_eq!(Limits::PROPOSED.time_limit, None);
    assert_eq!(Policy::PROPOSED.model, CostModel::GENERIC_64);
    assert_eq!(Policy::PROPOSED.max_code_growth_percent, 10);
}

#[test]
fn known_rewrites_give_the_expected_region() {
    let cases = vec![
        (
            "(x + 1) + 2 is x + 3",
            region(
                1,
                vec![
                    input(0),
                    ci(1),
                    ci(2),
                    bin(BinOp::IAdd, 0, 1),
                    bin(BinOp::IAdd, 3, 2),
                ],
                vec![4],
            ),
            region(1, vec![input(0), ci(3), bin(BinOp::IAdd, 0, 1)], vec![2]),
        ),
        (
            "x * 1 is x",
            region(1, vec![input(0), ci(1), bin(BinOp::IMul, 0, 1)], vec![2]),
            region(1, vec![input(0)], vec![0]),
        ),
        (
            "x - x is 0",
            region(1, vec![input(0), bin(BinOp::ISub, 0, 0)], vec![1]),
            region(1, vec![ci(0)], vec![0]),
        ),
        (
            "x ** 2 is x * x",
            region(
                1,
                vec![
                    input(0),
                    Node::IPow {
                        base: 0,
                        exponent: 2,
                    },
                ],
                vec![1],
            ),
            region(1, vec![input(0), bin(BinOp::IMul, 0, 0)], vec![1]),
        ),
        (
            "a * c + b * c is (a + b) * c",
            region(
                3,
                vec![
                    input(0),
                    input(1),
                    input(2),
                    bin(BinOp::IMul, 0, 2),
                    bin(BinOp::IMul, 1, 2),
                    bin(BinOp::IAdd, 3, 4),
                ],
                vec![5],
            ),
            region(
                3,
                vec![
                    input(0),
                    input(1),
                    bin(BinOp::IAdd, 0, 1),
                    input(2),
                    bin(BinOp::IMul, 2, 3),
                ],
                vec![4],
            ),
        ),
        (
            "(a - b) * (a - b) computes a - b once",
            region(
                2,
                vec![
                    input(0),
                    input(1),
                    bin(BinOp::ISub, 0, 1),
                    bin(BinOp::ISub, 0, 1),
                    bin(BinOp::IMul, 2, 3),
                ],
                vec![4],
            ),
            region(
                2,
                vec![
                    input(0),
                    input(1),
                    bin(BinOp::ISub, 0, 1),
                    bin(BinOp::IMul, 2, 2),
                ],
                vec![3],
            ),
        ),
        (
            "(a + b) - b is a",
            region(
                2,
                vec![
                    input(0),
                    input(1),
                    bin(BinOp::IAdd, 0, 1),
                    bin(BinOp::ISub, 2, 1),
                ],
                vec![3],
            ),
            region(2, vec![input(0)], vec![0]),
        ),
        (
            "-(x * -1) is x",
            region(
                1,
                vec![
                    input(0),
                    ci(-1),
                    bin(BinOp::IMul, 0, 1),
                    Node::Unary {
                        op: UnOp::INeg,
                        operand: 2,
                    },
                ],
                vec![3],
            ),
            region(1, vec![input(0)], vec![0]),
        ),
        (
            "x < x is false",
            region(1, vec![input(0), bin(BinOp::ILt, 0, 0)], vec![1]),
            region(1, vec![Node::ConstBool(false)], vec![0]),
        ),
        (
            "(i64::MAX + 1) < i64::MAX is true: the sum wraps to i64::MIN",
            region(
                0,
                vec![
                    ci(i64::MAX),
                    ci(1),
                    bin(BinOp::IAdd, 0, 1),
                    bin(BinOp::ILt, 2, 0),
                ],
                vec![3],
            ),
            region(0, vec![Node::ConstBool(true)], vec![0]),
        ),
    ];
    for (name, input, expected) in &cases {
        let outcome = run(input);
        assert!(
            outcome.rewritten,
            "{name}: the pass kept its input ({:?})",
            outcome.stop
        );
        assert_eq!(&outcome.candidate, expected, "{name}");
        assert_same_roots(input, &outcome.candidate, name);
        outcome
            .candidate
            .check()
            .expect("the candidate is a region");
        if *name == "(a - b) * (a - b) computes a - b once" {
            // Only the hash-consing of I13 rewrote the region: no rule made
            // two classes one, so the witness is empty.
            assert!(outcome.witness.is_empty(), "{name}");
        } else {
            assert!(!outcome.witness.is_empty(), "{name}: no witness");
        }
        let graph = replay(input, outcome.stats.rounds);
        for instance in &outcome.witness {
            rules::validate(instance, &graph).unwrap_or_else(|error| {
                panic!("{name}: the instance {instance:?} is invalid: {error}")
            });
        }
    }
}

#[test]
fn what_has_nothing_better_is_kept() {
    let kept = vec![
        (
            "truthy x",
            Region {
                inputs: vec![Ty::Int],
                instrs: vec![
                    input(0),
                    Node::Unary {
                        op: UnOp::Truthy,
                        operand: 0,
                    },
                ],
                roots: vec![1],
            },
        ),
        (
            "not (a and b)",
            Region {
                inputs: vec![Ty::Bool, Ty::Bool],
                instrs: vec![
                    input(0),
                    input(1),
                    bin(BinOp::BAnd, 0, 1),
                    Node::ConstBool(true),
                    bin(BinOp::BXor, 2, 3),
                ],
                roots: vec![4],
            },
        ),
    ];
    for (name, input) in &kept {
        let outcome = run(input);
        assert!(!outcome.rewritten, "{name}: {:?}", outcome.candidate);
        assert_eq!(&outcome.candidate, input, "{name}");
        assert!(outcome.witness.is_empty(), "{name}");
    }
    let alone = region(1, vec![input(0)], vec![0]);
    let outcome = run(&alone);
    assert_eq!(outcome.stop, StopReason::Saturated { rounds: 0 });
    assert!(!outcome.rewritten);
}

#[test]
fn a_round_folds_the_constants_a_rule_created_at_the_next_round() {
    let source = region(
        1,
        vec![
            input(0),
            ci(1),
            ci(2),
            bin(BinOp::IAdd, 0, 1),
            bin(BinOp::IAdd, 3, 2),
        ],
        vec![4],
    );
    let limits = Limits {
        max_rounds: 1,
        ..Limits::PROPOSED
    };
    let outcome = rewrite(&source, &limits, &Policy::PROPOSED).expect("the region is valid");
    assert_eq!(outcome.stop, StopReason::RoundsExhausted { rounds: 1 });
    assert!(!outcome.rewritten);
    assert_eq!(outcome.candidate, source);
    let limits = Limits {
        max_rounds: 2,
        ..Limits::PROPOSED
    };
    let outcome = rewrite(&source, &limits, &Policy::PROPOSED).expect("the region is valid");
    assert!(outcome.rewritten);
    assert_eq!(
        outcome.candidate,
        region(1, vec![input(0), ci(3), bin(BinOp::IAdd, 0, 1)], vec![2])
    );
    assert!(outcome.stats.rounds <= 2);
}

#[test]
fn random_regions_keep_the_value_of_their_roots() {
    let mut rng = Rng(0x5EED_1234_ABCD_0001);
    let mut rewritten = 0;
    for case in 0..200 {
        let region = random_region(&mut rng);
        region.check().expect("a generated region is valid");
        let outcome = rewrite(&region, &Limits::PROPOSED, &Policy::PROPOSED)
            .expect("a generated region is valid");
        assert_same_roots(&region, &outcome.candidate, &format!("region {case}"));
        assert_eq!(outcome.candidate.inputs, region.inputs);
        outcome.candidate.check().unwrap_or_else(|error| {
            panic!("region {case}: the candidate is not a region: {error}")
        });
        let graph = replay(&region, outcome.stats.rounds);
        if outcome.rewritten {
            rewritten += 1;
            if outcome.witness.is_empty() {
                // Without a rule instance, only the hash-consing of I13 can
                // have made the candidate: it is then smaller than the input.
                assert!(
                    outcome.candidate.instrs.len() < region.instrs.len(),
                    "region {case} was rewritten without a witness"
                );
            }
            assert!(outcome.stats.nodes <= Limits::PROPOSED.max_nodes);
        } else {
            assert!(outcome.witness.is_empty(), "region {case}");
        }
        for instance in &outcome.witness {
            rules::validate(instance, &graph).unwrap_or_else(|error| {
                panic!("region {case}: the instance {instance:?} is invalid: {error}")
            });
        }
        let again = rewrite(&region, &Limits::PROPOSED, &Policy::PROPOSED)
            .expect("a generated region is valid");
        assert_eq!(outcome, again, "region {case} is not deterministic");
    }
    assert!(rewritten > 20, "only {rewritten} regions were rewritten");
}

#[test]
fn a_long_chain_stays_inside_its_limits() {
    let mut instrs = vec![input(0)];
    for k in 0..60i64 {
        let constant = instrs.len();
        instrs.push(ci(k));
        let sum = instrs.len();
        instrs.push(bin(BinOp::IAdd, sum - 2, constant));
        instrs.push(ci(1));
        let product = instrs.len();
        instrs.push(bin(BinOp::IMul, sum, product - 1));
    }
    let root = instrs.len() - 1;
    let chain = region(1, instrs, vec![root]);
    let started = Instant::now();
    let outcome = rewrite(&chain, &Limits::PROPOSED, &Policy::PROPOSED).expect("valid region");
    let elapsed = started.elapsed();
    assert_same_roots(&chain, &outcome.candidate, "the chain");
    assert!(outcome.stats.peak_bytes <= Limits::PROPOSED.max_memory_bytes);
    assert!(outcome.stats.nodes <= Limits::PROPOSED.max_nodes);
    let graph = replay(&chain, outcome.stats.rounds);
    for instance in &outcome.witness {
        rules::validate(instance, &graph).expect("the witness of the chain validates");
    }
    eprintln!(
        "chain of {} instructions: {} e-nodes, {} e-nodes added, {} applications, stop {:?}, rewritten {}, {:?}",
        chain.instrs.len(),
        outcome.stats.nodes,
        outcome.stats.nodes_added,
        outcome.stats.applications,
        outcome.stop,
        outcome.rewritten,
        elapsed
    );
}

#[test]
fn a_limit_that_is_reached_keeps_the_input() {
    let input = region(
        1,
        vec![
            input(0),
            ci(1),
            ci(2),
            bin(BinOp::IAdd, 0, 1),
            bin(BinOp::IAdd, 3, 2),
        ],
        vec![4],
    );
    let cases = vec![
        (
            Limits {
                max_nodes: 1,
                ..Limits::PROPOSED
            },
            Abort::Nodes,
        ),
        (
            Limits {
                max_nodes: 5,
                ..Limits::PROPOSED
            },
            Abort::Nodes,
        ),
        (
            Limits {
                max_memory_bytes: 1,
                ..Limits::PROPOSED
            },
            Abort::Memory,
        ),
        (
            Limits {
                time_limit: Some(Duration::ZERO),
                ..Limits::PROPOSED
            },
            Abort::Time,
        ),
    ];
    for (limits, abort) in cases {
        let outcome = rewrite(&input, &limits, &Policy::PROPOSED).expect("the region is valid");
        assert_eq!(outcome.stop, StopReason::Limit(abort));
        assert!(!outcome.rewritten);
        assert_eq!(outcome.candidate, input);
        assert!(outcome.witness.is_empty());
        assert_eq!(outcome.stats, Statistics::default());
    }
}

#[test]
fn a_limit_that_is_not_above_zero_is_an_error() {
    let input = region(1, vec![input(0)], vec![0]);
    let zero = [
        Limits {
            max_nodes: 0,
            ..Limits::PROPOSED
        },
        Limits {
            max_rounds: 0,
            ..Limits::PROPOSED
        },
        Limits {
            max_memory_bytes: 0,
            ..Limits::PROPOSED
        },
    ];
    let names = ["max_nodes", "max_rounds", "max_memory_bytes"];
    for (limits, name) in zero.into_iter().zip(names) {
        let error = rewrite(&input, &limits, &Policy::PROPOSED).expect_err("a zero limit");
        assert!(
            matches!(error, PassError::ZeroLimit(_)) && error.to_string().contains(name),
            "{error}"
        );
    }
}

#[test]
fn a_region_outside_the_subset_is_an_error() {
    let after_use = region(0, vec![bin(BinOp::IAdd, 1, 0)], vec![0]);
    assert_eq!(
        rewrite(&after_use, &Limits::PROPOSED, &Policy::PROPOSED).unwrap_err(),
        PassError::Region(RegionError::OperandAfterUse {
            instr: 0,
            operand: 1
        })
    );
    let no_root = region(1, vec![input(0)], vec![]);
    assert_eq!(
        rewrite(&no_root, &Limits::PROPOSED, &Policy::PROPOSED).unwrap_err(),
        PassError::Region(RegionError::NoRoot)
    );
    let unknown_input = region(0, vec![input(3)], vec![0]);
    assert_eq!(
        rewrite(&unknown_input, &Limits::PROPOSED, &Policy::PROPOSED).unwrap_err(),
        PassError::Region(RegionError::UnknownInput { instr: 0, input: 3 })
    );
}

#[test]
fn the_policy_compares_the_estimate_then_the_size() {
    let input = Metrics {
        runtime_cost: 10,
        code_size: 10,
        max_live: 1,
    };
    let candidate = |runtime_cost: u32, code_size: usize| Metrics {
        runtime_cost,
        code_size,
        max_live: 1,
    };
    assert!(Policy::PROPOSED.accepts(&candidate(9, 11), &input));
    assert!(!Policy::PROPOSED.accepts(&candidate(9, 12), &input));
    assert!(Policy::PROPOSED.accepts(&candidate(10, 9), &input));
    assert!(!Policy::PROPOSED.accepts(&candidate(10, 10), &input));
    assert!(!Policy::PROPOSED.accepts(&candidate(11, 5), &input));
    let pressure = Metrics {
        runtime_cost: 1,
        code_size: 1,
        max_live: 20,
    };
    assert_eq!(
        pressure.estimate(&CostModel::GENERIC_64),
        1 + 4 * 4,
        "four values beyond sixteen registers cost four spills"
    );
}

#[test]
fn the_extraction_takes_the_e_node_of_least_cost() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int]);
    let (x_node, _) = graph.add(Node::Input(0));
    let x = graph.class_of_node(x_node);
    let (one_node, _) = graph.add(Node::ConstInt(1));
    let (add_node, _) = graph.add(Node::Binary {
        op: BinOp::IAdd,
        lhs: x,
        rhs: graph.class_of_node(one_node),
    });
    assert!(graph.union(x, graph.class_of_node(add_node)));
    graph.rebuild();
    graph.check().expect("the invariants hold");
    let extraction = Extraction::of(&graph, &CostModel::GENERIC_64);
    assert_eq!(extraction.cost_of(x), Some(0));
    assert_eq!(extraction.best(x), Some(x_node));
    assert_eq!(extraction.cost_of(graph.class_of_node(one_node)), Some(0));
}
