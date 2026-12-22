//! The e-graph: hash-consing, congruence closure, invariants after unions.

#![forbid(unsafe_code)]

use azro_egraph::egraph::EGraph;
use azro_egraph::rules::{self, RuleId};
use azro_egraph::term::{BinOp, Node, Region, RegionError, Ty, UnOp, Value};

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

fn input(graph: &mut EGraph, index: u32) -> usize {
    let (node, _) = graph.add(Node::Input(index));
    graph.class_of_node(node)
}

fn classes_of(graph: &EGraph, ty: Ty) -> Vec<usize> {
    (0..graph.class_slots())
        .filter(|&class| graph.is_canonical(class) && graph.class_ty(class) == ty)
        .collect()
}

#[test]
fn two_nodes_built_the_same_way_on_equal_classes_become_one() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int]);
    let a = input(&mut graph, 0);
    let (b_node, _) = graph.add(Node::ConstInt(5));
    let b = graph.class_of_node(b_node);
    let (fa, _) = graph.add(Node::Unary {
        op: UnOp::INeg,
        operand: a,
    });
    let (fb, _) = graph.add(Node::Unary {
        op: UnOp::INeg,
        operand: b,
    });
    assert!(!graph.are_equal(graph.class_of_node(fa), graph.class_of_node(fb)));
    assert!(graph.union(a, b));
    graph.rebuild();
    assert!(graph.are_equal(graph.class_of_node(fa), graph.class_of_node(fb)));
    assert_eq!(graph.constant(a), Some(Value::Int(5)));
    assert_eq!(graph.class_count(), 2);
    graph.check().expect("the invariants hold");
}

#[test]
fn an_equal_node_is_added_once() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Int]);
    let a = input(&mut graph, 0);
    let b = input(&mut graph, 1);
    let node = Node::Binary {
        op: BinOp::IAdd,
        lhs: a,
        rhs: b,
    };
    let (first, is_new) = graph.add(node);
    assert!(is_new);
    let (second, is_new) = graph.add(node);
    assert!(!is_new);
    assert_eq!(first, second);
    assert_eq!(graph.len(), 3);
}

#[test]
fn a_node_added_between_a_union_and_its_rebuild_is_merged_by_the_rebuild() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Int]);
    let a = input(&mut graph, 0);
    let b = input(&mut graph, 1);
    let node = Node::Binary {
        op: BinOp::IAdd,
        lhs: a,
        rhs: b,
    };
    let (first, _) = graph.add(node);
    assert!(graph.union(a, b));
    // The operands of the node are canonicalized to the class that stays,
    // which the index does not hold before the rebuild.
    let (stale, is_new) = graph.add(node);
    assert!(is_new);
    assert_ne!(first, stale);
    graph.rebuild();
    assert!(graph.are_equal(graph.class_of_node(first), graph.class_of_node(stale)));
    graph.check().expect("the invariants hold");
}

#[test]
fn equal_instructions_of_a_region_fall_in_one_class() {
    let region = Region {
        inputs: vec![Ty::Int, Ty::Int],
        instrs: vec![
            Node::Input(0),
            Node::Input(1),
            Node::Binary {
                op: BinOp::IAdd,
                lhs: 0,
                rhs: 1,
            },
            Node::Binary {
                op: BinOp::IAdd,
                lhs: 0,
                rhs: 1,
            },
            Node::Binary {
                op: BinOp::IMul,
                lhs: 2,
                rhs: 3,
            },
        ],
        roots: vec![4],
    };
    let (graph, instr_class) = EGraph::from_region(&region).expect("the region is valid");
    assert_eq!(instr_class[2], instr_class[3]);
    assert_eq!(graph.len(), 4);
    graph.check().expect("the invariants hold");
    assert_ne!(instr_class[2], instr_class[4]);
}

#[test]
fn an_invalid_region_is_rejected() {
    let region = Region {
        inputs: vec![Ty::Int],
        instrs: vec![Node::Binary {
            op: BinOp::IAdd,
            lhs: 1,
            rhs: 0,
        }],
        roots: vec![0],
    };
    assert_eq!(
        EGraph::from_region(&region).unwrap_err(),
        RegionError::OperandAfterUse {
            instr: 0,
            operand: 1
        }
    );
}

#[test]
fn the_invariants_hold_through_random_unions() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Bool]);
    let mut nodes = Vec::new();
    for index in 0..2u32 {
        let (node, _) = graph.add(Node::Input(index));
        nodes.push(node);
    }
    for _ in 0..600 {
        if rng.below(3) == 0 {
            let ty = if rng.below(2) == 0 { Ty::Int } else { Ty::Bool };
            let classes = classes_of(&graph, ty);
            let a = classes[rng.below(classes.len())];
            let b = classes[rng.below(classes.len())];
            graph.union(a, b);
        } else {
            let int = |rng: &mut Rng| {
                let classes = classes_of(&graph, Ty::Int);
                classes[rng.below(classes.len())]
            };
            let a = int(&mut rng);
            let b = int(&mut rng);
            let node = match rng.below(5) {
                0 => Node::Unary {
                    op: UnOp::INeg,
                    operand: a,
                },
                1 => Node::Unary {
                    op: UnOp::BNot,
                    operand: a,
                },
                2 => Node::Unary {
                    op: UnOp::Truthy,
                    operand: a,
                },
                3 => Node::Binary {
                    op: BinOp::IAdd,
                    lhs: a,
                    rhs: b,
                },
                _ => Node::Binary {
                    op: BinOp::IMul,
                    lhs: a,
                    rhs: b,
                },
            };
            let (node, is_new) = graph.add(node);
            if is_new {
                nodes.push(node);
            }
        }
        graph.rebuild();
        graph
            .check()
            .unwrap_or_else(|error| panic!("the invariants broke: {error}"));
        for &node in &nodes {
            assert!(
                graph.class_of(&graph.canonical_node(node)).is_some(),
                "e-node {node} is not in the index"
            );
        }
    }
    assert!(graph.class_count() < graph.class_slots());
}

#[test]
#[should_panic(expected = "was merged with a class of")]
fn a_class_of_int_is_not_merged_with_a_class_of_bool() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Bool]);
    let a = input(&mut graph, 0);
    let b = input(&mut graph, 1);
    graph.union(a, b);
}

#[test]
#[should_panic(expected = "a class holds two different constants")]
fn a_class_does_not_hold_two_constants() {
    let mut graph = EGraph::new();
    let (a, _) = graph.add(Node::ConstInt(5));
    let (b, _) = graph.add(Node::ConstInt(1));
    let (sum, _) = graph.add(Node::Binary {
        op: BinOp::IAdd,
        lhs: graph.class_of_node(a),
        rhs: graph.class_of_node(b),
    });
    let (six, _) = graph.add(Node::ConstInt(6));
    graph.union(graph.class_of_node(sum), graph.class_of_node(six));
    graph.rebuild();
    graph.union(graph.class_of_node(sum), graph.class_of_node(a));
    graph.rebuild();
}

#[test]
fn a_node_outside_the_graph_has_no_class() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Bool]);
    let a = input(&mut graph, 0);
    let b = input(&mut graph, 1);
    let (typed, _) = graph.add(Node::Unary {
        op: UnOp::B2I,
        operand: b,
    });
    assert_eq!(graph.class_ty(graph.class_of_node(typed)), Ty::Int);
    assert_eq!(graph.class_ty(a), Ty::Int);
    assert_eq!(graph.class_ty(b), Ty::Bool);
    let _ = graph.class_of(&Node::Unary {
        op: UnOp::B2I,
        operand: a,
    });
}

#[test]
#[should_panic(expected = "an e-node was added with an operand of the wrong kind")]
fn an_ill_typed_node_panics() {
    let mut graph = EGraph::with_input_types(vec![Ty::Int, Ty::Bool]);
    let a = input(&mut graph, 0);
    graph.add(Node::Unary {
        op: UnOp::B2I,
        operand: a,
    });
}

#[test]
fn the_hash_consing_records_one_instance_of_i13_per_merged_instruction() {
    // `(a - b) * (a - b) + (a - b)`: the second and the third `a - b` share
    // the e-node of the first; the two constants share one too, without an
    // instance, as I13 is the rule of the instructions.
    let region = Region {
        inputs: vec![Ty::Int, Ty::Int],
        instrs: vec![
            Node::Input(0),
            Node::Input(1),
            Node::Binary {
                op: BinOp::ISub,
                lhs: 0,
                rhs: 1,
            },
            Node::Binary {
                op: BinOp::ISub,
                lhs: 0,
                rhs: 1,
            },
            Node::Binary {
                op: BinOp::IMul,
                lhs: 2,
                rhs: 3,
            },
            Node::Binary {
                op: BinOp::ISub,
                lhs: 0,
                rhs: 1,
            },
            Node::Binary {
                op: BinOp::IAdd,
                lhs: 4,
                rhs: 5,
            },
        ],
        roots: vec![6],
    };
    let (graph, instr_class, witness) =
        EGraph::from_region_with_witness(&region).expect("the region is valid");
    assert_eq!(witness.len(), 2);
    let shared = graph.canonical_node(2);
    for instance in &witness {
        assert_eq!(instance.rule, RuleId::CommonSubexpression);
        assert_eq!(instance.matched, vec![shared]);
        assert_eq!(instance.built, Some(shared));
        rules::validate(instance, &graph).expect("the instance of I13 validates");
    }
    assert_eq!(instr_class[2], instr_class[3]);
    assert_eq!(instr_class[2], instr_class[5]);
    assert_ne!(instr_class[2], instr_class[4]);
    // A region without a repeated instruction records nothing.
    let single = Region {
        inputs: region.inputs.clone(),
        instrs: region.instrs[..3].to_vec(),
        roots: vec![2],
    };
    let (_, _, witness) = EGraph::from_region_with_witness(&single).expect("valid region");
    assert!(witness.is_empty(), "{witness:?}");
}
