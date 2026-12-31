//! Tests of the checker, of the recognition of a nest in the Typed IR and of
//! the emission of a rewritten nest.
//!
//! The functions of the Typed IR are built in the canonical shape that
//! [`crate::recognize`] reads, with one name per value as the verifier of the
//! Typed IR requires. A nest is recognized, transformed, checked and emitted;
//! the emitted function then runs beside the original one on a small
//! evaluator of the control flow and of the arithmetic the nest uses.

use std::collections::HashMap;

use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, UnaryOp, ValueId,
};

use crate::check::{Certificate, Verdict, check};
use crate::emit::{EmissionRefused, emit};
use crate::nest::{Elem, Expr, FloatOp, IntOp, Nest};
use crate::recognize::{ParamValue, Reason, Root, recognize};
use crate::tests::{
    LIMITS, accumulate, base, c, copy_nest, i, lp, n, nest, plus, read, shift_nest, stmt, sum_nest,
    trapezoid_nest, wave_nest,
};
use crate::{
    AliasPolicy, Dependence, Guard, IndexBound, Rewritten, Transformation, analyze, interchange,
    skew, split, tile,
};

// The functions of the Typed IR.

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn param(name: &str, ty: Type) -> Param {
    Param { name: v(name), ty }
}

fn int(name: &str) -> Param {
    param(name, Type::Int)
}

fn at(line: u32) -> SourceLoc {
    SourceLoc::new(line, 1)
}

fn ins(result: &str, op: Op, line: u32) -> Instruction {
    Instruction {
        result: Some(v(result)),
        ty: None,
        op,
        loc: at(line),
    }
}

fn bin(result: &str, op: BinaryOp, lhs: &str, rhs: &str, line: u32) -> Instruction {
    ins(
        result,
        Op::Binary {
            op,
            lhs: v(lhs),
            rhs: v(rhs),
        },
        line,
    )
}

fn vals(names: &[&str]) -> Vec<ValueId> {
    names.iter().map(|name| v(name)).collect()
}

fn jump(target: &str, args: &[&str], line: u32) -> Terminator {
    Terminator::Jump {
        target: Label::from(target),
        args: vals(args),
        loc: at(line),
    }
}

fn br(
    cond: &str,
    then_label: &str,
    then_args: &[&str],
    else_label: &str,
    else_args: &[&str],
    line: u32,
) -> Terminator {
    Terminator::Br {
        cond: v(cond),
        then_edge: Edge {
            target: Label::from(then_label),
            args: vals(then_args),
        },
        else_edge: Edge {
            target: Label::from(else_label),
            args: vals(else_args),
        },
        loc: at(line),
    }
}

fn ret(value: &str, line: u32) -> Terminator {
    Terminator::Ret {
        value: Some(v(value)),
        loc: at(line),
    }
}

fn block(label: &str, params: Vec<Param>, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::from(label),
        params,
        instrs,
        term,
    }
}

fn function(name: &str, params: Vec<Param>, result: Type, blocks: Vec<Block>) -> Function {
    Function {
        name: FnName::from(name),
        params,
        result,
        loc: Some(at(1)),
        slots: Vec::new(),
        blocks,
    }
}

fn module(function: Function) -> Module {
    Module {
        classes: Vec::new(),
        name: "loopnest".to_owned(),
        slots: Vec::new(),
        functions: vec![function],
    }
}

/// `fn @sum(n: int) -> int`: `s = 0; for i in 0..n { s = s + i }; s`.
fn sum_function() -> Function {
    function(
        "sum",
        vec![int("n")],
        Type::Int,
        vec![
            block(
                "entry",
                vec![],
                vec![ins("zero", Op::ConstInt(0), 2)],
                jump("loop", &["zero", "zero"], 3),
            ),
            block(
                "loop",
                vec![int("i0"), int("s0")],
                vec![bin("c", BinaryOp::ILt, "i0", "n", 4)],
                br("c", "body", &["i0", "s0"], "exit", &["s0"], 4),
            ),
            block(
                "body",
                vec![int("i1"), int("s1")],
                vec![
                    bin("t", BinaryOp::IAdd, "s1", "i1", 5),
                    ins("one", Op::ConstInt(1), 4),
                    bin("i2", BinaryOp::IAdd, "i1", "one", 4),
                ],
                jump("loop", &["i2", "t"], 4),
            ),
            block("exit", vec![int("s2")], vec![], ret("s2", 6)),
        ],
    )
}

/// `fn @sum2(n: int) -> int`: `s = 0; for i in 0..n { for j in 0..n { s = s + j } }; s`.
fn sum2_function() -> Function {
    function(
        "sum2",
        vec![int("n")],
        Type::Int,
        vec![
            block(
                "entry",
                vec![],
                vec![ins("zero", Op::ConstInt(0), 2)],
                jump("loop0", &["zero", "zero"], 3),
            ),
            block(
                "loop0",
                vec![int("i0"), int("s0")],
                vec![bin("c0", BinaryOp::ILt, "i0", "n", 4)],
                br("c0", "loop1", &["zero", "i0", "s0"], "exit", &["s0"], 4),
            ),
            block(
                "loop1",
                vec![int("j1"), int("i1"), int("s1")],
                vec![bin("c1", BinaryOp::ILt, "j1", "n", 5)],
                br(
                    "c1",
                    "body",
                    &["j1", "i1", "s1"],
                    "latch0",
                    &["i1", "s1"],
                    5,
                ),
            ),
            block(
                "body",
                vec![int("j2"), int("i2"), int("s2")],
                vec![
                    bin("t", BinaryOp::IAdd, "s2", "j2", 6),
                    ins("one", Op::ConstInt(1), 5),
                    bin("j3", BinaryOp::IAdd, "j2", "one", 5),
                ],
                jump("loop1", &["j3", "i2", "t"], 5),
            ),
            block(
                "latch0",
                vec![int("i3"), int("s3")],
                vec![
                    ins("one0", Op::ConstInt(1), 4),
                    bin("i4", BinaryOp::IAdd, "i3", "one0", 4),
                ],
                jump("loop0", &["i4", "s3"], 4),
            ),
            block("exit", vec![int("s4")], vec![], ret("s4", 7)),
        ],
    )
}

/// `fn @two(n: int) -> int`: `s = 0; t = 0; for i in 0..n { s = s + i; t = t + 2 * i }; s + t`.
fn two_function() -> Function {
    function(
        "two",
        vec![int("n")],
        Type::Int,
        vec![
            block(
                "entry",
                vec![],
                vec![ins("zero", Op::ConstInt(0), 2)],
                jump("loop", &["zero", "zero", "zero"], 3),
            ),
            block(
                "loop",
                vec![int("i0"), int("s0"), int("t0")],
                vec![bin("c", BinaryOp::ILt, "i0", "n", 4)],
                br("c", "body", &["i0", "s0", "t0"], "exit", &["s0", "t0"], 4),
            ),
            block(
                "body",
                vec![int("i1"), int("s1"), int("t1")],
                vec![
                    bin("ts", BinaryOp::IAdd, "s1", "i1", 5),
                    ins("two", Op::ConstInt(2), 6),
                    bin("d", BinaryOp::IMul, "i1", "two", 6),
                    bin("tt", BinaryOp::IAdd, "t1", "d", 6),
                    ins("one", Op::ConstInt(1), 4),
                    bin("i2", BinaryOp::IAdd, "i1", "one", 4),
                ],
                jump("loop", &["i2", "ts", "tt"], 4),
            ),
            block(
                "exit",
                vec![int("s2"), int("t2")],
                vec![bin("r", BinaryOp::IAdd, "s2", "t2", 7)],
                ret("r", 7),
            ),
        ],
    )
}

/// `fn @fscale(n: int) -> float`: `s = 1.0; for i in 0..n { s = s * 1.5 }; s`.
fn fscale_function() -> Function {
    let float = |name: &str| param(name, Type::Float);
    function(
        "fscale",
        vec![int("n")],
        Type::Float,
        vec![
            block(
                "entry",
                vec![],
                vec![
                    ins("zero", Op::ConstInt(0), 2),
                    ins("f1", Op::ConstFloat(1.0), 3),
                ],
                jump("loop", &["zero", "f1"], 4),
            ),
            block(
                "loop",
                vec![int("i0"), float("s0")],
                vec![bin("c", BinaryOp::ILt, "i0", "n", 5)],
                br("c", "body", &["i0", "s0"], "exit", &["s0"], 5),
            ),
            block(
                "body",
                vec![int("i1"), float("s1")],
                vec![
                    ins("scale", Op::ConstFloat(1.5), 6),
                    bin("t", BinaryOp::FMul, "s1", "scale", 6),
                    ins("one", Op::ConstInt(1), 5),
                    bin("i2", BinaryOp::IAdd, "i1", "one", 5),
                ],
                jump("loop", &["i2", "t"], 5),
            ),
            block("exit", vec![float("s2")], vec![], ret("s2", 7)),
        ],
    )
}

// A small evaluator of the functions above: their control flow and the
// arithmetic of the nest, with the wrapping integers and the floats of Rust.

#[derive(Debug, Clone, Copy, PartialEq)]
enum Val {
    Int(i64),
    Float(f64),
    Bool(bool),
}

fn eval_op(op: &Op, values: &HashMap<String, Val>) -> Val {
    let get = |name: &ValueId| values[name.as_str()];
    match op {
        Op::ConstInt(k) => Val::Int(*k),
        Op::ConstFloat(x) => Val::Float(*x),
        Op::Unary {
            op: UnaryOp::INeg,
            operand,
        } => match get(operand) {
            Val::Int(k) => Val::Int(k.wrapping_neg()),
            other => panic!("ineg on {other:?}"),
        },
        Op::Binary { op, lhs, rhs } => {
            let (l, r) = (get(lhs), get(rhs));
            if let (Val::Int(a), Val::Int(b)) = (l, r) {
                return match op {
                    BinaryOp::IAdd => Val::Int(a.wrapping_add(b)),
                    BinaryOp::ISub => Val::Int(a.wrapping_sub(b)),
                    BinaryOp::IMul => Val::Int(a.wrapping_mul(b)),
                    BinaryOp::ILt => Val::Bool(a < b),
                    BinaryOp::ILe => Val::Bool(a <= b),
                    BinaryOp::IGt => Val::Bool(a > b),
                    BinaryOp::IGe => Val::Bool(a >= b),
                    other => panic!("the evaluator runs the arithmetic of the nest only: {other}"),
                };
            }
            if let (Val::Float(a), Val::Float(b)) = (l, r) {
                return match op {
                    BinaryOp::FAdd => Val::Float(a + b),
                    BinaryOp::FSub => Val::Float(a - b),
                    BinaryOp::FMul => Val::Float(a * b),
                    other => panic!("the evaluator runs the arithmetic of the nest only: {other}"),
                };
            }
            panic!("an operation mixes the types: {l:?} {op} {r:?}");
        }
        other => panic!("the evaluator runs the arithmetic of the nest only: {other:?}"),
    }
}

/// Runs `function` on `args` and returns its result.
fn run_function(function: &Function, args: &[Val]) -> Val {
    let index: HashMap<&str, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(b, block)| (block.label.as_str(), b))
        .collect();
    let mut values: HashMap<String, Val> = function
        .params
        .iter()
        .zip(args)
        .map(|(p, a)| (p.name.as_str().to_owned(), *a))
        .collect();
    let mut block = &function.blocks[0];
    let mut incoming: Vec<Val> = Vec::new();
    for _ in 0..1_000_000 {
        for (p, value) in block.params.iter().zip(&incoming) {
            values.insert(p.name.as_str().to_owned(), *value);
        }
        for instr in &block.instrs {
            if let Some(result) = &instr.result {
                values.insert(result.as_str().to_owned(), eval_op(&instr.op, &values));
            }
        }
        let (target, args) = match &block.term {
            Terminator::Jump { target, args, .. } => (target, args),
            Terminator::Br {
                cond,
                then_edge,
                else_edge,
                ..
            } => {
                if values[cond.as_str()] == Val::Bool(true) {
                    (&then_edge.target, &then_edge.args)
                } else {
                    (&else_edge.target, &else_edge.args)
                }
            }
            Terminator::Ret {
                value: Some(value), ..
            } => return values[value.as_str()],
            other => panic!("the test functions end with a ret, not {other:?}"),
        };
        incoming = args.iter().map(|a| values[a.as_str()]).collect();
        let next = index[target.as_str()];
        block = &function.blocks[next];
    }
    panic!("the function does not stop");
}

// The recognition.

/// The nest of [`sum_function`]: `s` is a list of one element whose length
/// is the second parameter, the constant 1. The nest has two parameters:
/// `n` and that constant.
fn scalar_sum_nest() -> Nest {
    Nest {
        params: 2,
        ..nest(
            vec![base(Elem::Int, 1, 0)],
            vec![lp(c(0), n(0))],
            vec![stmt(
                0,
                c(0),
                Expr::int(IntOp::Add, read(0, c(0)), Expr::Counter(0)),
            )],
        )
    }
}

fn recognized(function: &Function) -> crate::recognize::Recognized {
    let mut found = recognize(function, &LIMITS);
    assert_eq!(found.len(), 1, "one outermost loop nest: {found:?}");
    match found.remove(0) {
        Ok(recognized) => recognized,
        Err(refusal) => panic!("the nest has the canonical shape: {refusal:?}"),
    }
}

fn refusal(function: &Function) -> Reason {
    let found = recognize(function, &LIMITS);
    assert_eq!(found.len(), 1, "one outermost loop nest: {found:?}");
    match &found[0] {
        Ok(recognized) => panic!("recognized: {recognized:?}"),
        Err(refusal) => refusal.reason.clone(),
    }
}

#[test]
fn recognize_builds_the_nest_of_a_scalar_sum() {
    let function = sum_function();
    assert_eq!(
        verify_module(&module(function.clone())),
        Ok(()),
        "the test function is valid Typed IR"
    );
    let recognized = recognized(&function);
    assert_eq!(recognized.header, Label::from("loop"));
    assert_eq!(recognized.preheader, Label::from("entry"));
    assert_eq!(recognized.exit, Label::from("exit"));
    assert_eq!(
        recognized.blocks,
        vec![Label::from("loop"), Label::from("body")]
    );
    assert_eq!(
        recognized.roots,
        vec![Root::Counter { level: 0 }, Root::Scalar { base: 0 }]
    );
    assert_eq!(recognized.init, vec![v("zero"), v("zero")]);
    assert_eq!(recognized.exit_args, vec![v("s0")]);
    assert_eq!(
        recognized.params,
        vec![ParamValue::Ir(v("n")), ParamValue::Const(1)]
    );
    assert_eq!(recognized.header_loc, at(4));
    assert_eq!(recognized.body_loc, at(4));
    assert_eq!(recognized.nest, scalar_sum_nest());
    assert_eq!(recognized.nest.params, 2);
    // The analysis sees the integer reduction: the nest keeps no dependence.
    let analysis = analyze(&recognized.nest, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(analysis.reductions, vec![0]);
    assert!(analysis.dependences.is_empty());
    assert!(analysis.guard_pairs.is_empty());
}

#[test]
fn recognize_threads_a_counter_of_an_inner_loop() {
    let function = sum2_function();
    assert_eq!(verify_module(&module(function.clone())), Ok(()));
    let recognized = recognized(&function);
    assert_eq!(recognized.header, Label::from("loop0"));
    assert_eq!(
        recognized.blocks,
        vec![
            Label::from("loop0"),
            Label::from("loop1"),
            Label::from("body"),
            Label::from("latch0")
        ]
    );
    // The roots are the parameters of the outermost header; the counter of
    // the inner loop starts at its own header.
    assert_eq!(
        recognized.roots,
        vec![Root::Counter { level: 0 }, Root::Scalar { base: 0 }]
    );
    assert_eq!(recognized.init, vec![v("zero"), v("zero")]);
    assert_eq!(
        recognized.nest,
        Nest {
            params: 2,
            ..nest(
                vec![base(Elem::Int, 1, 0)],
                vec![lp(c(0), n(0)), lp(c(0), n(0))],
                vec![stmt(
                    0,
                    c(0),
                    Expr::int(IntOp::Add, read(0, c(0)), Expr::Counter(1))
                )],
            )
        }
    );
}

#[test]
fn recognize_builds_a_float_scalar_and_two_scalars() {
    let function = fscale_function();
    assert_eq!(verify_module(&module(function.clone())), Ok(()));
    let scaled = recognized(&function);
    assert_eq!(
        scaled.roots,
        vec![Root::Counter { level: 0 }, Root::Scalar { base: 0 }]
    );
    assert_eq!(scaled.init, vec![v("zero"), v("f1")]);
    assert_eq!(scaled.exit_args, vec![v("s0")]);
    assert_eq!(
        scaled.nest,
        Nest {
            params: 2,
            ..nest(
                vec![base(Elem::Float, 1, 0)],
                vec![lp(c(0), n(0))],
                vec![stmt(
                    0,
                    c(0),
                    Expr::float(FloatOp::Mul, read(0, c(0)), Expr::ConstFloat(1.5))
                )],
            )
        }
    );
    // A float accumulator keeps its order: it is not a reduction.
    let analysis = analyze(&scaled.nest, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert!(analysis.reductions.is_empty());
    assert_eq!(analysis.dependences.len(), 1);

    let two = recognized(&two_function());
    assert_eq!(
        two.roots,
        vec![
            Root::Counter { level: 0 },
            Root::Scalar { base: 0 },
            Root::Scalar { base: 1 }
        ]
    );
    assert_eq!(two.exit_args, vec![v("s0"), v("t0")]);
    assert_eq!(
        two.nest.bases,
        vec![base(Elem::Int, 1, 0), base(Elem::Int, 1, 1)]
    );
    assert_eq!(two.nest.proven_distinct, vec![(0, 1)]);
    assert_eq!(
        two.nest.body,
        vec![
            stmt(
                0,
                c(0),
                Expr::int(IntOp::Add, read(0, c(0)), Expr::Counter(0))
            ),
            stmt(
                1,
                c(0),
                Expr::int(
                    IntOp::Add,
                    read(1, c(0)),
                    Expr::int(IntOp::Mul, Expr::Counter(0), Expr::ConstInt(2))
                )
            ),
        ]
    );
    // Two scalars are two objects: no pair of lists reaches the guard.
    assert!(
        analyze(&two.nest, &LIMITS, AliasPolicy::GuardIdentity)
            .unwrap()
            .guard_pairs
            .is_empty()
    );
}

#[test]
fn recognize_follows_a_chain_of_body_blocks() {
    // The body is two blocks: the arithmetic, then the latch.
    let mut function = sum_function();
    function.blocks[2] = block(
        "body",
        vec![int("i1"), int("s1")],
        vec![bin("t", BinaryOp::IAdd, "s1", "i1", 5)],
        jump("latch", &["i1", "t"], 5),
    );
    function.blocks.insert(
        3,
        block(
            "latch",
            vec![int("i3"), int("s3")],
            vec![
                ins("one", Op::ConstInt(1), 4),
                bin("i4", BinaryOp::IAdd, "i3", "one", 4),
            ],
            jump("loop", &["i4", "s3"], 4),
        ),
    );
    assert_eq!(verify_module(&module(function.clone())), Ok(()));
    let recognized = recognized(&function);
    assert_eq!(
        recognized.blocks,
        vec![
            Label::from("loop"),
            Label::from("body"),
            Label::from("latch")
        ]
    );
    assert_eq!(recognized.nest, scalar_sum_nest());
    assert_eq!(recognized.body_loc, at(4));
}

#[test]
fn recognize_refuses_what_the_subset_does_not_admit() {
    // A print, a call, a division and a box in the nest.
    let mut function = sum_function();
    function.blocks[2]
        .instrs
        .push(ins("p", Op::Print { operand: v("t") }, 6));
    assert_eq!(
        refusal(&function),
        Reason::Print {
            block: Label::from("body"),
            index: 3
        }
    );

    let mut function = sum_function();
    function.blocks[2].instrs.push(ins(
        "k",
        Op::Call {
            callee: FnName::from("f"),
            args: vec![v("i1")],
            catch: None,
        },
        6,
    ));
    assert_eq!(
        refusal(&function),
        Reason::Call {
            block: Label::from("body"),
            index: 3
        }
    );

    let mut function = sum_function();
    function.blocks[2]
        .instrs
        .push(bin("q", BinaryOp::IFloorDiv, "i1", "one", 6));
    assert_eq!(
        refusal(&function),
        Reason::MayRaise {
            block: Label::from("body"),
            index: 3
        }
    );

    let mut function = sum_function();
    function.blocks[2]
        .instrs
        .push(ins("b", Op::Box { operand: v("i1") }, 6));
    assert_eq!(
        refusal(&function),
        Reason::Dynamic {
            block: Label::from("body"),
            index: 3
        }
    );

    // The step of the counter is not a constant: the refusal names the
    // counter of the header, whose latch would add `n`.
    let mut function = sum_function();
    function.blocks[2].instrs[2] = bin("i2", BinaryOp::IAdd, "i1", "n", 4);
    assert_eq!(
        refusal(&function),
        Reason::Step {
            block: Label::from("body"),
            value: v("i0")
        }
    );

    // A scalar that the latch increments by a constant is a scalar, not the
    // counter: the condition of the header names the counter.
    let mut function = sum_function();
    let body = &mut function.blocks[2];
    body.instrs[0] = bin("t", BinaryOp::IAdd, "s1", "one", 5);
    body.instrs.swap(0, 1);
    let recognized = recognized(&function);
    assert_eq!(
        recognized.nest.body,
        vec![stmt(
            0,
            c(0),
            Expr::int(IntOp::Add, read(0, c(0)), Expr::ConstInt(1))
        )]
    );
    let rewritten = tile(&recognized.nest, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    let fast = emitted(&function, &rewritten);
    assert_eq!(run_function(&fast, &[Val::Int(10)]), Val::Int(10));
    assert_eq!(run_function(&fast, &[Val::Int(0)]), Val::Int(0));

    // The condition compares the scalar, not the counter.
    let mut function = sum_function();
    function.blocks[1].instrs[0] = bin("c", BinaryOp::ILt, "s0", "n", 4);
    assert_eq!(
        refusal(&function),
        Reason::Condition {
            block: Label::from("loop")
        }
    );

    // A branch in the body: the blocks do not have the canonical shape.
    let mut function = sum_function();
    function.blocks[2]
        .instrs
        .push(bin("c", BinaryOp::ILt, "t", "n", 5));
    function.blocks[2].term = br("c", "loop", &["i2", "t"], "exit", &["t"], 5);
    assert_eq!(
        refusal(&function),
        Reason::Shape {
            block: Label::from("body")
        }
    );

    // A scalar that the latch of the outer loop updates too: two latches
    // update it.
    let mut function = sum2_function();
    let latch = &mut function.blocks[4];
    latch.instrs.push(bin("t0", BinaryOp::IAdd, "s3", "i3", 4));
    latch.term = jump("loop0", &["i4", "t0"], 4);
    assert_eq!(
        refusal(&function),
        Reason::Carried {
            block: Label::from("loop0"),
            value: v("s0")
        }
    );

    // A scalar that only the latch of the outer loop updates: the loops are
    // not perfectly nested.
    let mut function = sum2_function();
    function.blocks[3].term = jump("loop1", &["j3", "i2", "s2"], 5);
    let latch = &mut function.blocks[4];
    latch.instrs.push(bin("t0", BinaryOp::IAdd, "s3", "i3", 4));
    latch.term = jump("loop0", &["i4", "t0"], 4);
    assert_eq!(
        refusal(&function),
        Reason::OuterUpdate {
            block: Label::from("latch0")
        }
    );

    // An edge of the nest to a label that no block has: the recognition
    // refuses the shape instead of failing; a latch that no longer reaches
    // its header leaves no loop to recognize.
    let mut function = sum_function();
    function.blocks[1].term = br("c", "body", &["i0", "s0"], "nowhere", &["s0"], 4);
    assert_eq!(
        refusal(&function),
        Reason::Shape {
            block: Label::from("loop")
        }
    );

    let mut function = sum_function();
    function.blocks[2].term = jump("nowhere", &["i2", "t"], 4);
    assert!(recognize(&function, &LIMITS).is_empty());
}

// The checker.

fn certificate(rewritten: &Rewritten, policy: AliasPolicy) -> Certificate {
    Certificate {
        transformation: rewritten.transformation.clone(),
        counter_map: rewritten.counter_map.clone(),
        dependences: rewritten.dependences.clone(),
        guard: rewritten.guard.clone(),
        policy,
    }
}

/// Two accumulations `s = s + x[i]` fused into one loop.
fn fused_accumulations() -> Rewritten {
    crate::fuse(
        &accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1),
        &accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1),
        &LIMITS,
        AliasPolicy::GuardIdentity,
    )
    .unwrap()
}

/// `for i in 0..n - 1: c[i] = a[i + 1]; a[i] = b[i]`: the first statement
/// reads the `a` of before the second one, so the fission is legal.
fn fission_nest() -> Nest {
    nest(
        vec![
            base(Elem::Int, 0, 0),
            base(Elem::Int, 0, 1),
            base(Elem::Int, 0, 2),
        ],
        vec![lp(c(0), plus(n(0), c(-1)))],
        vec![
            stmt(2, i(0), read(0, plus(i(0), c(1)))),
            stmt(0, i(0), read(1, i(0))),
        ],
    )
}

#[test]
fn checker_accepts_the_certificates_of_the_pass() {
    let cases: Vec<(Nest, Rewritten, AliasPolicy)> = vec![
        (
            sum_nest(),
            interchange(&sum_nest(), 0, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap(),
            AliasPolicy::GuardIdentity,
        ),
        (
            sum_nest(),
            skew(&sum_nest(), 0, 1, 2, &LIMITS, AliasPolicy::Conservative).unwrap(),
            AliasPolicy::Conservative,
        ),
        (
            trapezoid_nest(),
            skew(
                &trapezoid_nest(),
                0,
                1,
                1,
                &LIMITS,
                AliasPolicy::Conservative,
            )
            .unwrap(),
            AliasPolicy::Conservative,
        ),
        (
            fission_nest(),
            split(&fission_nest(), 1, &LIMITS, AliasPolicy::Conservative).unwrap(),
            AliasPolicy::Conservative,
        ),
    ];
    for (before, rewritten, policy) in &cases {
        let verdict = check(
            &certificate(rewritten, *policy),
            before,
            &rewritten.nest,
            rewritten.second.as_ref(),
        );
        assert_eq!(
            verdict,
            Verdict::Pass,
            "{:?} on {before:?}",
            rewritten.transformation
        );
    }
    // The certificate of a fission of a nest the recognition builds.
    let two = recognized(&two_function());
    let fission = split(&two.nest, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(fission.transformation, Transformation::Split { at: 1 });
    let verdict = check(
        &certificate(&fission, AliasPolicy::GuardIdentity),
        &two.nest,
        &fission.nest,
        fission.second.as_ref(),
    );
    assert_eq!(verdict, Verdict::Pass);
}

#[test]
fn checker_is_inconclusive_where_it_does_not_replay() {
    let original = shift_nest();
    let tiled = tile(&original, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        check(
            &certificate(&tiled, AliasPolicy::Conservative),
            &original,
            &tiled.nest,
            None
        ),
        Verdict::Inconclusive("the checker does not replay a tiling".to_owned())
    );
    let sum = recognized(&sum_function());
    let tiled = tile(&sum.nest, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        check(
            &certificate(&tiled, AliasPolicy::Conservative),
            &sum.nest,
            &tiled.nest,
            None
        ),
        Verdict::Inconclusive("the checker does not replay a tiling".to_owned())
    );

    // Two accumulations fuse into one loop; the checker does not replay that.
    let fused = fused_accumulations();
    assert_eq!(
        check(
            &certificate(&fused, AliasPolicy::GuardIdentity),
            &accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1),
            &fused.nest,
            None
        ),
        Verdict::Inconclusive(
            "the checker does not replay a fusion: it needs the two nests before it".to_owned()
        )
    );

    // A divisor is outside the subset of the checker.
    let mut divided = copy_nest();
    divided.body[0].index = i(0).divided_by(2);
    let cert = Certificate {
        transformation: Transformation::Split { at: 0 },
        counter_map: vec![],
        dependences: vec![],
        guard: Guard {
            param_limit: 1,
            index_bounds: Vec::new(),
            distinct: Vec::new(),
        },
        policy: AliasPolicy::Conservative,
    };
    assert_eq!(
        check(&cert, &divided, &divided, None),
        Verdict::Inconclusive("a divisor is outside the subset of the checker".to_owned())
    );
}

#[test]
fn checker_rejects_a_certificate_that_does_not_match() {
    let original = sum_nest();
    let rewritten = interchange(&original, 0, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    let good = certificate(&rewritten, AliasPolicy::GuardIdentity);
    assert_eq!(
        check(&good, &original, &rewritten.nest, None),
        Verdict::Pass
    );

    // A dependence the certificate adds.
    let mut claimed = good.clone();
    claimed.dependences.push(Dependence {
        from: 0,
        to: 1,
        from_stmt: 0,
        to_stmt: 0,
        alpha: vec![0, 0],
        delta: 0,
    });
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail(
            "the dependences of the certificate differ from the ones the checker computes"
                .to_owned()
        )
    );

    // The guard no longer finds the two lists distinct.
    let mut claimed = good.clone();
    claimed.guard.distinct.clear();
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail("the pairs of lists the guard must find distinct differ from the ones the checker computes".to_owned())
    );

    // The conservative policy sees a dependence between the two lists.
    let conservative = certificate(&rewritten, AliasPolicy::Conservative);
    assert_eq!(
        check(&conservative, &original, &rewritten.nest, None),
        Verdict::Fail(
            "the dependences of the certificate differ from the ones the checker computes"
                .to_owned()
        )
    );

    // A candidate other than the one the interchange builds.
    let mut candidate = rewritten.nest.clone();
    candidate.loops[0].uppers = vec![c(3)];
    assert_eq!(
        check(&good, &original, &candidate, None),
        Verdict::Fail("the nest the checker rebuilds differs from the candidate".to_owned())
    );

    // Another map of the counters.
    let mut claimed = good.clone();
    claimed.counter_map = vec![i(0), i(1)];
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail(
            "the map of the counters differs from the one the checker rebuilds".to_owned()
        )
    );

    // Another transformation.
    let mut claimed = good.clone();
    claimed.transformation = Transformation::Skew {
        p: 0,
        q: 1,
        factor: 1,
    };
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail("the nest the checker rebuilds differs from the candidate".to_owned())
    );

    // A fission at the boundary of the body.
    let mut claimed = good.clone();
    claimed.transformation = Transformation::Split { at: 0 };
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail("the fission is not inside the body".to_owned())
    );

    // A bound of the guard that does not name a list of the nest.
    let mut claimed = good.clone();
    claimed.guard.index_bounds.push(IndexBound {
        base: 9,
        lower: Vec::new(),
        upper: Vec::new(),
        len: 0,
    });
    assert_eq!(
        check(&claimed, &original, &rewritten.nest, None),
        Verdict::Fail("a bound of the guard does not name its list".to_owned())
    );

    // A skew whose map of the counters is not the one the skew builds.
    let trapezoid = trapezoid_nest();
    let skewed = skew(&trapezoid, 0, 1, 1, &LIMITS, AliasPolicy::Conservative).unwrap();
    let mut claimed = certificate(&skewed, AliasPolicy::Conservative);
    claimed.counter_map = vec![i(0), i(1)];
    assert_eq!(
        check(&claimed, &trapezoid, &skewed.nest, None),
        Verdict::Fail(
            "the map of the counters differs from the one the checker rebuilds".to_owned()
        )
    );
}

#[test]
fn checker_rejects_an_interchange_that_reverses_a_dependence() {
    // The pass refuses the interchange of this nest; the checker refuses it
    // too when a certificate claims it. The loops are equal and the index
    // `i + j` does not change: the candidate is the nest itself.
    let before = wave_nest();
    let claimed = Certificate {
        transformation: Transformation::Interchange { p: 0, q: 1 },
        counter_map: vec![i(1), i(0)],
        dependences: vec![Dependence {
            from: 0,
            to: 1,
            from_stmt: 0,
            to_stmt: 0,
            alpha: vec![1, 1],
            delta: 1,
        }],
        guard: Guard {
            param_limit: 1 << 40,
            index_bounds: Vec::new(),
            distinct: Vec::new(),
        },
        policy: AliasPolicy::Conservative,
    };
    let verdict = check(&claimed, &before, &before, None);
    assert!(
        matches!(
            &verdict,
            Verdict::Fail(message) if message.starts_with("the interchange reverses the difference [1, -1] of the accesses 0 and 1")
        ),
        "{verdict:?}"
    );
    assert!(matches!(
        interchange(&before, 0, 1, &LIMITS, AliasPolicy::Conservative).unwrap_err(),
        crate::Refused::Violated { .. }
    ));

    // The same certificate on a read that follows its write is refused too.
    let mut behind = before.clone();
    behind.body[0] = stmt(0, plus(i(0), i(1)), read(0, plus(plus(i(0), i(1)), c(-1))));
    let claimed = Certificate {
        dependences: vec![Dependence {
            from: 0,
            to: 1,
            from_stmt: 0,
            to_stmt: 0,
            alpha: vec![1, 1],
            delta: -1,
        }],
        ..claimed
    };
    let verdict = check(&claimed, &behind, &behind, None);
    assert!(
        matches!(&verdict, Verdict::Fail(message) if message.starts_with("the interchange reverses the difference")),
        "{verdict:?}"
    );

    // A fission that lets the second half read what the first half wrote:
    // the candidate is the fission the certificate names, and the checker
    // still refuses it.
    let mut before = fission_nest();
    before.loops = vec![lp(c(1), n(0))];
    before.body[0] = stmt(2, i(0), read(0, plus(i(0), c(-1))));
    assert!(matches!(
        split(&before, 1, &LIMITS, AliasPolicy::Conservative),
        Err(crate::Refused::Violated { .. })
    ));
    let analysis = analyze(&before, &LIMITS, AliasPolicy::Conservative).unwrap();
    let claimed = Certificate {
        transformation: Transformation::Split { at: 1 },
        counter_map: vec![i(0)],
        dependences: analysis.dependences,
        guard: Guard {
            param_limit: 1 << 40,
            index_bounds: Vec::new(),
            distinct: Vec::new(),
        },
        policy: AliasPolicy::Conservative,
    };
    let first = Nest {
        body: before.body[..1].to_vec(),
        ..before.clone()
    };
    let second = Nest {
        body: before.body[1..].to_vec(),
        ..before.clone()
    };
    let verdict = check(&claimed, &before, &first, Some(&second));
    assert!(
        matches!(&verdict, Verdict::Fail(message) if message.starts_with("the fission reverses the difference")),
        "{verdict:?}"
    );
}

// The emission.

fn emitted(function: &Function, rewritten: &Rewritten) -> Function {
    let module = emit(
        &module(function.clone()),
        &function.name,
        &recognized(function),
        rewritten,
    )
    .expect("the emission produces a verified module");
    assert_eq!(verify_module(&module), Ok(()));
    let Module { mut functions, .. } = module;
    functions.remove(0)
}

fn sum_of(size: i64) -> Val {
    Val::Int((0..size).sum())
}

#[test]
fn emit_keeps_the_result_of_a_tiled_sum() {
    let function = sum_function();
    let sum = recognized(&function);
    let rewritten = tile(&sum.nest, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(rewritten.nest.depth(), 2);
    let fast = emitted(&function, &rewritten);
    // The original blocks are kept for the fallback.
    for original in &function.blocks {
        assert!(
            fast.blocks.iter().any(|b| b.label == original.label),
            "{} is kept",
            original.label
        );
    }
    // The preheader enters the guard, whose false edge is the original header
    // with the original arguments.
    let Terminator::Jump { target, args, .. } = &fast.blocks[0].term else {
        panic!("the preheader jumps to the guard")
    };
    assert!(args.is_empty());
    let guard = fast.blocks.iter().position(|b| b.label == *target).unwrap();
    let Terminator::Br { else_edge, .. } = &fast.blocks[guard].term else {
        panic!("the guard branches")
    };
    assert_eq!(else_edge.target, Label::from("loop"));
    assert_eq!(else_edge.args, vec![v("zero"), v("zero")]);
    // The fast path is a nest of two loops whose outer loop steps by the
    // size of the tile, a constant the original function does not use, and
    // the guard compares the parameter with the limit of the rewriting.
    assert_eq!(rewritten.nest.loops[0].step, 2);
    assert!(
        !function
            .blocks
            .iter()
            .flat_map(|b| b.instrs.iter())
            .any(|instr| matches!(instr.op, Op::ConstInt(2)))
    );
    assert!(
        fast.blocks
            .iter()
            .flat_map(|b| b.instrs.iter())
            .any(|instr| matches!(instr.op, Op::ConstInt(2)))
    );
    let limit = rewritten.guard.param_limit;
    assert!(limit > 12, "the differential runs below the limit: {limit}");
    assert!(
        fast.blocks[guard]
            .instrs
            .iter()
            .any(|instr| matches!(instr.op, Op::ConstInt(k) if k == limit + 1 || k == -limit))
    );
    for size in 0..=12 {
        assert_eq!(run_function(&function, &[Val::Int(size)]), sum_of(size));
        assert_eq!(
            run_function(&fast, &[Val::Int(size)]),
            sum_of(size),
            "n = {size}"
        );
    }
    // A parameter above the limit of the guard takes the fallback: the nest
    // before the transformation.
    let mut narrow = rewritten;
    narrow.guard.param_limit = 3;
    let fallback = emitted(&function, &narrow);
    for size in [0, 3, 4, 12] {
        assert_eq!(
            run_function(&fallback, &[Val::Int(size)]),
            sum_of(size),
            "n = {size}"
        );
    }
}

#[test]
fn emit_keeps_the_result_of_an_interchanged_and_of_a_skewed_nest() {
    let function = sum2_function();
    let sum = recognized(&function);
    let rewritten = interchange(&sum.nest, 0, 1, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        check(
            &certificate(&rewritten, AliasPolicy::Conservative),
            &sum.nest,
            &rewritten.nest,
            None
        ),
        Verdict::Pass
    );
    let fast = emitted(&function, &rewritten);
    for size in 0..=7 {
        let expected = Val::Int((0..size).map(|_| (0..size).sum::<i64>()).sum());
        assert_eq!(run_function(&function, &[Val::Int(size)]), expected);
        assert_eq!(
            run_function(&fast, &[Val::Int(size)]),
            expected,
            "n = {size}"
        );
    }
    // The skew of the same nest: the inner counter becomes `j - i`.
    let rewritten = skew(&sum.nest, 0, 1, 1, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(rewritten.counter_map[1], i(1).sub(&i(0)).unwrap());
    let fast = emitted(&function, &rewritten);
    for size in 0..=7 {
        let expected = Val::Int((0..size).map(|_| (0..size).sum::<i64>()).sum());
        assert_eq!(
            run_function(&fast, &[Val::Int(size)]),
            expected,
            "n = {size}"
        );
    }
}

#[test]
fn emit_runs_the_two_nests_of_a_fission_and_the_floats() {
    let function = two_function();
    let two = recognized(&function);
    let rewritten = split(&two.nest, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    let fast = emitted(&function, &rewritten);
    for size in 0..=12 {
        let expected = Val::Int(3 * (0..size).sum::<i64>());
        assert_eq!(run_function(&function, &[Val::Int(size)]), expected);
        assert_eq!(
            run_function(&fast, &[Val::Int(size)]),
            expected,
            "n = {size}"
        );
    }

    let function = fscale_function();
    let scaled = recognized(&function);
    let rewritten = tile(&scaled.nest, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    let fast = emitted(&function, &rewritten);
    for size in 0..=12 {
        let expected = Val::Float((0..size).fold(1.0, |s, _| s * 1.5));
        assert_eq!(run_function(&function, &[Val::Int(size)]), expected);
        assert_eq!(
            run_function(&fast, &[Val::Int(size)]),
            expected,
            "n = {size}"
        );
    }
}

#[test]
fn emit_refuses_what_it_cannot_express() {
    let function = sum_function();
    let sum = recognized(&function);
    let rewritten = tile(&sum.nest, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        emit(
            &module(function.clone()),
            &FnName::from("other"),
            &sum,
            &rewritten
        ),
        Err(EmissionRefused::UnknownFunction)
    );

    // A counter that leaves the nest has no value in the fast path.
    let mut function = sum_function();
    function.blocks[1].term = br("c", "body", &["i0", "s0"], "exit", &["i0"], 4);
    function.blocks[3] = block("exit", vec![int("i9")], vec![], ret("i9", 6));
    let sum = recognized(&function);
    assert_eq!(sum.exit_args, vec![v("i0")]);
    assert_eq!(
        emit(&module(function), &FnName::from("sum"), &sum, &rewritten),
        Err(EmissionRefused::LiveOut {
            block: Label::from("exit"),
            value: v("i0")
        })
    );

    // A value of the nest that a block outside it uses.
    let mut function = sum_function();
    function.blocks[0]
        .instrs
        .push(bin("u", BinaryOp::IAdd, "zero", "t", 9));
    let sum = recognized(&function);
    assert_eq!(
        emit(&module(function), &FnName::from("sum"), &sum, &rewritten),
        Err(EmissionRefused::LiveOut {
            block: Label::from("entry"),
            value: v("t")
        })
    );

    // A fusion needs two recognized nests.
    let function = sum_function();
    let sum = recognized(&function);
    assert_eq!(
        emit(
            &module(function),
            &FnName::from("sum"),
            &sum,
            &fused_accumulations()
        ),
        Err(EmissionRefused::Fusion)
    );

    // A guard that needs two lists to be distinct: the Typed IR has no
    // identity comparison.
    let mut claimed = rewritten;
    claimed.guard.distinct.push((0, 1));
    let function = sum_function();
    let sum = recognized(&function);
    assert_eq!(
        emit(&module(function), &FnName::from("sum"), &sum, &claimed),
        Err(EmissionRefused::IdentityGuard)
    );

    // A rewritten nest with other lists.
    let function = sum_function();
    let sum = recognized(&function);
    let other = tile(&shift_nest(), &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        emit(&module(function), &FnName::from("sum"), &sum, &other),
        Err(EmissionRefused::Mismatch)
    );
}
