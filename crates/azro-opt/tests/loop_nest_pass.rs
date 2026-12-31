//! The loop-nest pass behind the gate of the Verified Optimization Layer: its
//! contract is bound to its bytes (CT-09), an ineligible nest comes back
//! unchanged, a legal interchange is accepted and keeps the result of the
//! program, a forged claim is refused and a limit stops without installing.
//!
//! No evaluator of `azro_ir::Module` can be used by a test of this crate: the
//! one of `azro-loopnest` is private to its own tests, and no other crate of
//! the workspace holds one. The equivalence of the installed candidate is
//! bound by a helper local to this file (a small evaluator of the control flow
//! and of the arithmetic the fixtures use) and by the bounded comparison of
//! `azro-loopnest` on small inputs. Both are evidence on these inputs, not a
//! proof of equivalence.

use std::collections::HashMap;
use std::path::PathBuf;

use azro_ir::printer::{print_function, print_module};
use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, UnaryOp, ValueId,
};
use azro_loopnest::emit::emit;
use azro_loopnest::recognize::{ParamValue, Recognized, recognize};
use azro_loopnest::{
    Affine, AliasPolicy, Base, Elem, Expr, Guard, Input, Limits as NestLimits, Loop, Nest, Refused,
    Rewritten, Stmt, Transformation, Word, analyze, interchange, validate_bounded,
};
use azro_opt::contract::{Context, Contract, Limits};
use azro_opt::evidence::{Outcome, RunKind};
use azro_opt::gate::{EnvironmentInput, Gate, Transaction};
use azro_opt::json::Json;
use azro_opt::passes::loop_nest::{
    CONTRACT, INTERCHANGE, LoopNest, WITNESS_VERSION, certificate, witness,
};
use azro_opt::passes::{Pass, PassOutput};
use azro_opt::sha256::sha256_hex;
use azro_opt::snapshot::Snapshot;

/// The digest of the bytes of `contracts/loop-nest.json` (CT-09).
const CONTRACT_DIGEST: &str = "bd8280f3bac9a192874687f6f544d708f100827a3e89b948221c4d104ec6b8c0";

// The Typed IR of the fixtures.

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn param(name: &str, ty: Type) -> Param {
    Param { name: v(name), ty }
}

fn at(line: u32) -> SourceLoc {
    SourceLoc::new(line, 1)
}

fn ins(result: Option<&str>, op: Op, line: u32) -> Instruction {
    Instruction {
        result: result.map(v),
        ty: None,
        op,
        loc: at(line),
    }
}

fn bin(result: &str, op: BinaryOp, lhs: &str, rhs: &str, line: u32) -> Instruction {
    ins(
        Some(result),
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

fn refs(names: &[String]) -> Vec<&str> {
    names.iter().map(String::as_str).collect()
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

/// What a loop of a fixture compares its counter with.
#[derive(Debug, Clone, Copy)]
enum Upper {
    /// A parameter of the function.
    Param(&'static str),
    /// The counter of the outer loop.
    Outer,
}

/// The type of the single scalar of the nest.
#[derive(Debug, Clone, Copy)]
enum Scalar {
    Int,
    Float,
}

impl Scalar {
    fn ty(self) -> Type {
        match self {
            Scalar::Int => Type::Int,
            Scalar::Float => Type::Float,
        }
    }

    /// The name and the first value of the scalar.
    fn init(self) -> (&'static str, Op) {
        match self {
            Scalar::Int => ("init", Op::ConstInt(0)),
            Scalar::Float => ("init", Op::ConstFloat(1.0)),
        }
    }
}

/// What the body of the nest computes.
#[derive(Debug, Clone, Copy)]
enum Body {
    /// `s = i * 10 + j`: the last value depends on both counters and nothing
    /// is read.
    Last,
    /// `s = s + j`: an integer reduction.
    Sum,
    /// `s = s * 1.5`: a float accumulator, which keeps its order.
    Product,
}

/// Builds `fn @name(params: int...) -> scalar`: `s = init; [u = init;] for i in
/// 0..u0 { ... for j in 0..u1 { body } }; s`, in the canonical shape that
/// `recognize` reads, with one name per value as the verifier of the Typed IR
/// requires. `scalars` holds one or two accumulators, each with the body that
/// updates it. Every accumulator is a list of one element for the nest, so two
/// accumulators make two lists; the function returns the first.
fn nested(name: &str, params: &[&str], uppers: &[Upper], scalars: &[(Scalar, Body)]) -> Module {
    assert!(
        !scalars.is_empty() && scalars.len() <= 2,
        "one or two scalars"
    );
    let depth = uppers.len();
    assert!(depth >= 2, "the fixtures hold two loops at least");
    let inner = depth - 1;
    let line = 10;
    // The name of the scalar `j` in the block `place` of loop `k`: `s` and
    // `u` (`h0_s`, `b_s`, `l0_s`, `x_s`, then the same with `u`).
    let last = |j: usize| if j == 0 { "s" } else { "u" };
    let scalar = |place: &str, k: usize, j: usize| match place {
        "b" | "x" => format!("{place}_{}", last(j)),
        _ => format!("{place}{k}_{}", last(j)),
    };
    let mut entry = vec![ins(Some("zero"), Op::ConstInt(0), line)];
    let mut args = vec!["zero".to_owned()];
    for (j, (kind, _)) in scalars.iter().enumerate() {
        let (init, init_op) = kind.init();
        let init = if j == 0 {
            init.to_owned()
        } else {
            format!("{init}{j}")
        };
        entry.push(ins(Some(&init), init_op, line));
        args.push(init);
    }
    let mut blocks = vec![block(
        "entry",
        Vec::new(),
        entry,
        jump("h0", &refs(&args), line),
    )];
    // The headers: `h{k}` tests `h{k}_c{k} < upper`; the true edge enters the
    // next header or the body, the false edge leaves to the latch of loop
    // `k - 1` or to the exit.
    for (k, bound) in uppers.iter().copied().enumerate() {
        let c = |place: &str, t: usize| format!("{place}{k}_c{t}");
        let mut inputs = vec![param(&c("h", k), Type::Int)];
        for t in 0..k {
            inputs.push(param(&c("h", t), Type::Int));
        }
        for (j, (kind, _)) in scalars.iter().enumerate() {
            inputs.push(param(&scalar("h", k, j), kind.ty()));
        }
        let upper = match bound {
            Upper::Param(name) => name.to_owned(),
            Upper::Outer => c("h", 0),
        };
        let cond = format!("h{k}_cond");
        let instrs = vec![bin(&cond, BinaryOp::ILt, &c("h", k), &upper, line)];
        // The first value of the counter of the next header enters with the
        // true edge; the body takes the counters and the scalars only.
        let mut then = Vec::new();
        if k < inner {
            then.push("zero".to_owned());
        }
        // The body takes the inner counter first, then the outer counters.
        for t in (0..=k).rev() {
            then.push(c("h", t));
        }
        for j in 0..scalars.len() {
            then.push(scalar("h", k, j));
        }
        let mut else_args = Vec::new();
        for t in 0..k {
            else_args.push(c("h", t));
        }
        for j in 0..scalars.len() {
            else_args.push(scalar("h", k, j));
        }
        let else_label = if k > 0 {
            format!("l{}", k - 1)
        } else {
            "exit".to_owned()
        };
        let then_label = if k < inner {
            format!("h{}", k + 1)
        } else {
            "body".to_owned()
        };
        blocks.push(block(
            &format!("h{k}"),
            inputs,
            instrs,
            br(
                &cond,
                &then_label,
                &refs(&then),
                &else_label,
                &refs(&else_args),
                line,
            ),
        ));
    }
    // The body: the statements of every scalar, then the step of the innermost
    // counter.
    let mut inputs = vec![param(&format!("b_c{inner}"), Type::Int)];
    for t in 0..inner {
        inputs.push(param(&format!("b_c{t}"), Type::Int));
    }
    for (j, (kind, _)) in scalars.iter().enumerate() {
        inputs.push(param(&scalar("b", 0, j), kind.ty()));
    }
    let mut instrs = Vec::new();
    let mut updated = Vec::new();
    for (j, (_, body)) in scalars.iter().enumerate() {
        let own = scalar("b", 0, j);
        // The temporaries of the first scalar are `b_t*` and `b_f`, those of
        // the second `b_v*` and `b_vf`.
        let (t, f) = if j == 0 { ("t", "f") } else { ("v", "vf") };
        let (statements, value) = match body {
            Body::Last => (
                vec![
                    ins(Some(&format!("b_{t}en")), Op::ConstInt(10), line),
                    bin(
                        &format!("b_{t}0"),
                        BinaryOp::IMul,
                        "b_c0",
                        &format!("b_{t}en"),
                        line,
                    ),
                    bin(
                        &format!("b_{t}1"),
                        BinaryOp::IAdd,
                        &format!("b_{t}0"),
                        "b_c1",
                        line,
                    ),
                ],
                format!("b_{t}1"),
            ),
            Body::Sum => (
                vec![bin(&format!("b_{t}0"), BinaryOp::IAdd, &own, "b_c1", line)],
                format!("b_{t}0"),
            ),
            Body::Product => (
                vec![
                    ins(Some(&format!("b_{f}")), Op::ConstFloat(1.5), line),
                    bin(
                        &format!("b_{t}0"),
                        BinaryOp::FMul,
                        &own,
                        &format!("b_{f}"),
                        line,
                    ),
                ],
                format!("b_{t}0"),
            ),
        };
        instrs.extend(statements);
        updated.push(value);
    }
    instrs.push(ins(Some("b_one"), Op::ConstInt(1), line));
    instrs.push(bin(
        "b_next",
        BinaryOp::IAdd,
        &format!("b_c{inner}"),
        "b_one",
        line,
    ));
    let mut args = vec!["b_next".to_owned()];
    for t in 0..inner {
        args.push(format!("b_c{t}"));
    }
    args.extend(updated);
    blocks.push(block(
        "body",
        inputs,
        instrs,
        jump(&format!("h{inner}"), &refs(&args), line),
    ));
    // The latches: `l{j}` steps the counter `j` and returns to its header.
    for j in 0..inner {
        let mut inputs = Vec::new();
        for t in 0..=j {
            inputs.push(param(&format!("l{j}_c{t}"), Type::Int));
        }
        for (s, (kind, _)) in scalars.iter().enumerate() {
            inputs.push(param(&scalar("l", j, s), kind.ty()));
        }
        let instrs = vec![
            ins(Some(&format!("l{j}_one")), Op::ConstInt(1), line),
            bin(
                &format!("l{j}_next"),
                BinaryOp::IAdd,
                &format!("l{j}_c{j}"),
                &format!("l{j}_one"),
                line,
            ),
        ];
        let mut args = vec![format!("l{j}_next")];
        for t in 0..j {
            args.push(format!("l{j}_c{t}"));
        }
        for s in 0..scalars.len() {
            args.push(scalar("l", j, s));
        }
        blocks.push(block(
            &format!("l{j}"),
            inputs,
            instrs,
            jump(&format!("h{j}"), &refs(&args), line),
        ));
    }
    let mut exit = Vec::new();
    for (j, (kind, _)) in scalars.iter().enumerate() {
        exit.push(param(&scalar("x", 0, j), kind.ty()));
    }
    blocks.push(block("exit", exit, Vec::new(), ret("x_s", line)));
    let function = Function {
        name: FnName::from(name),
        params: params.iter().map(|name| param(name, Type::Int)).collect(),
        result: scalars[0].0.ty(),
        loc: Some(at(line)),
        slots: Vec::new(),
        blocks,
    };
    Module {
        classes: Vec::new(),
        name: name.to_owned(),
        slots: Vec::new(),
        functions: vec![function],
    }
}

/// Builds the nest with one accumulator.
fn canonical(name: &str, params: &[&str], uppers: &[Upper], scalar: Scalar, body: Body) -> Module {
    nested(name, params, uppers, &[(scalar, body)])
}

/// `fn @last(n: int, m: int) -> int`: `s = 0; for i in 0..n { for j in 0..m {
/// s = i * 10 + j } }; s`.
fn last() -> Module {
    canonical(
        "last",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        Scalar::Int,
        Body::Last,
    )
}

/// `fn @sum(n: int, m: int) -> int`: `s = 0; for i in 0..n { for j in 0..m {
/// s = s + j } }; s`.
fn sum() -> Module {
    canonical(
        "sum",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        Scalar::Int,
        Body::Sum,
    )
}

/// `fn @fprod(n: int, m: int) -> float`: `s = 1.0; for i in 0..n { for j in
/// 0..m { s = s * 1.5 } }; s`.
fn fprod() -> Module {
    canonical(
        "fprod",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        Scalar::Float,
        Body::Product,
    )
}

/// `fn @triangle(n: int) -> int`: `s = 0; for i in 0..n { for j in 0..i {
/// s = i * 10 + j } }; s`.
fn triangle() -> Module {
    canonical(
        "triangle",
        &["n"],
        &[Upper::Param("n"), Upper::Outer],
        Scalar::Int,
        Body::Last,
    )
}

/// `@last` with a print in its body.
fn printed() -> Module {
    let mut module = last();
    module.functions[0].blocks[3].instrs.push(Instruction {
        result: None,
        ty: None,
        op: Op::Print { operand: v("b_t1") },
        loc: at(11),
    });
    module
}

/// `@last` and, in the same module, the same nest as `fn @other`: two
/// functions, two nests; the pass rewrites the first one only.
fn two_nests() -> Module {
    let mut module = last();
    let mut other = canonical(
        "other",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        Scalar::Int,
        Body::Last,
    );
    module
        .functions
        .push(other.functions.pop().expect("one function"));
    module
}

/// `fn @two_lists(n: int, m: int) -> int`: `s = 0; u = 1.0; for i in 0..n {
/// for j in 0..m { s = i * 10 + j; u = u * 1.5 } }; s`. Two lists in one nest;
/// the float one depends on its own value.
fn two_lists() -> Module {
    nested(
        "two_lists",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        &[(Scalar::Int, Body::Last), (Scalar::Float, Body::Product)],
    )
}

/// `@two_lists` where both lists take the value of the counters: two lists,
/// no dependence.
fn two_copies() -> Module {
    nested(
        "two_copies",
        &["n", "m"],
        &[Upper::Param("n"), Upper::Param("m")],
        &[(Scalar::Int, Body::Last), (Scalar::Int, Body::Last)],
    )
}

/// `for i in 0..n { for j in 0..n { a[i + 1] = 7; b[i] = a[i] } }` on two
/// lists that are two different objects, built by hand: the write of
/// `a[i + 1]` and the read of `a[i]` touch the same element one iteration
/// of `i` apart, so their dependence has a non-zero distance.
fn shifted() -> Nest {
    let next = Affine::counter(0)
        .add(&Affine::constant(1))
        .expect("i + 1 is a bounded affine expression");
    Nest {
        params: 1,
        bases: vec![
            Base {
                elem: Elem::Int,
                len: 0,
                class: 0,
            },
            Base {
                elem: Elem::Int,
                len: 0,
                class: 1,
            },
        ],
        loops: vec![Loop::new(Affine::constant(0), Affine::param(0)); 2],
        body: vec![
            Stmt::new(0, next, Expr::ConstInt(7)),
            Stmt::new(1, Affine::counter(0), Expr::read(0, Affine::counter(0))),
        ],
        proven_distinct: vec![(0, 1)],
    }
}

// A small evaluator of the fixtures and of their emitted rewriting: the
// control flow and the arithmetic of the nest, with the wrapping integers
// and the floats of Rust.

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

/// The result of `@last` on `(n, m)`: the last value of `i * 10 + j`, or the
/// first value of the scalar when a loop does not run.
fn last_of(n: i64, m: i64) -> Val {
    Val::Int(if n == 0 || m == 0 {
        0
    } else {
        10 * (n - 1) + (m - 1)
    })
}

// The nest.

fn recognized(function: &Function) -> Recognized {
    let mut found = recognize(function, &NestLimits::default());
    assert_eq!(found.len(), 1, "one outermost loop nest: {found:?}");
    match found.pop() {
        Some(Ok(recognized)) => recognized,
        Some(Err(refusal)) => panic!("the nest has the canonical shape: {refusal:?}"),
        None => unreachable!("one nest is recognized"),
    }
}

/// An input of the nest of `recognized`: the IR parameters named by `values`,
/// the constants of the nest, one object, and the scalar starting at `start`.
fn starting_at(recognized: &Recognized, values: &[(&str, i64)], start: i64) -> Input {
    let params: Vec<i64> = recognized
        .params
        .iter()
        .map(|p| match p {
            ParamValue::Ir(name) => values
                .iter()
                .find(|(key, _)| name.as_str() == *key)
                .map_or(0, |(_, value)| *value),
            ParamValue::Const(k) => *k,
        })
        .collect();
    let mut input = Input::zeros(&recognized.nest, &params, &[0]);
    input.memory.objects[0][0] = Word::Int(start);
    input
}

/// The module of an interchange of loops 0 and 1 of the nest of the first
/// function of `input`, built by hand and emitted by the crate. `map` gives,
/// for each counter of the body, the counter of the new nest that feeds it:
/// `[1, 0]` is the permutation the crate builds, `[0, 1]` keeps the counters
/// and swaps the bounds.
fn hand_interchanged(input: &Module, map: [usize; 2]) -> Module {
    let function = &input.functions[0];
    let recognized = recognized(function);
    let mut nest = recognized.nest.clone();
    nest.loops.swap(0, 1);
    let rewritten = Rewritten {
        transformation: Transformation::Interchange { p: 0, q: 1 },
        nest,
        second: None,
        original_second: None,
        counter_map: map.iter().map(|k| Affine::counter(*k)).collect(),
        dependences: analyze(
            &recognized.nest,
            &NestLimits::default(),
            AliasPolicy::Conservative,
        )
        .expect("the dependence test decides the nest")
        .dependences,
        guard: Guard {
            param_limit: 1 << 40,
            index_bounds: Vec::new(),
            distinct: Vec::new(),
        },
    };
    let module = emit(input, &function.name, &recognized, &rewritten).expect("the nest is emitted");
    assert_eq!(verify_module(&module), Ok(()));
    module
}

/// A pass that declares the interchange of loops 0 and 1 of the first nest
/// and hands a candidate of its own to the gate.
struct Forged<'module>(&'module Module, [usize; 2]);

impl Pass for Forged<'_> {
    fn run(&self, _input: &Module, context: &Context, _limits: &Limits) -> PassOutput {
        let function = &self.0.functions[0];
        PassOutput {
            candidate: hand_interchanged(self.0, self.1),
            claims: certificate(context.digest(), witness(function.name.as_str(), 0, 0, 1)),
        }
    }

    fn contract_bytes(&self) -> &[u8] {
        CONTRACT.as_bytes()
    }
}

/// A pass that hands a candidate and claims of its own to the gate: the
/// candidate is accepted or refused for its claims alone.
struct Given<'module>(&'module Module, Json);

impl Pass for Given<'_> {
    fn run(&self, _input: &Module, _context: &Context, _limits: &Limits) -> PassOutput {
        PassOutput {
            candidate: self.0.clone(),
            claims: self.1.clone(),
        }
    }

    fn contract_bytes(&self) -> &[u8] {
        CONTRACT.as_bytes()
    }
}

/// One claim of a loop-nest certificate.
fn claim(function: &str, nest: i64, p: i64, q: i64) -> Json {
    Json::object(vec![
        ("function", Json::string(function)),
        ("nest", Json::Int(nest)),
        ("p", Json::Int(p)),
        ("q", Json::Int(q)),
    ])
}

/// A loop-nest witness of the given claims.
fn witness_of(claims: Vec<Json>) -> Json {
    Json::object(vec![
        ("version", Json::string(WITNESS_VERSION)),
        ("claims", Json::Array(claims)),
    ])
}

/// The target of the tests: the fixture of the unit tests of the crate,
/// the triple with its data layout.
#[path = "../src/test_support/target.rs"]
mod target;

fn context() -> Context {
    Context::new(
        target::TARGET.triple.to_owned(),
        target::TARGET.data_layout.to_owned(),
        "none".to_owned(),
        "azro_abi_version_1".to_owned(),
        "azro-object-model/1".to_owned(),
        [
            "not-linked".to_owned(),
            "none".to_owned(),
            "none".to_owned(),
        ],
    )
    .expect("a context")
}

fn environment() -> EnvironmentInput {
    EnvironmentInput {
        commit: "0000000000000000000000000000000000000000".to_owned(),
        os: "linux".to_owned(),
        cpu: "test-cpu".to_owned(),
        ram: "0".to_owned(),
        compiler_version: "0.1.0".to_owned(),
        runtime_version: "azro-runtime/1".to_owned(),
        llvm_patch: "23.1.0".to_owned(),
        inkwell_version: "0.11.0".to_owned(),
        inkwell_features: vec!["llvm23-1".to_owned()],
        flags: Vec::new(),
        exact_command: "cargo test -p azro-opt".to_owned(),
    }
}

fn tmp(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("loop-nest-pass")
        .join(name);
    std::fs::create_dir_all(&dir).expect("the directory of the records");
    dir
}

fn str_of<'a>(json: &'a Json, name: &str) -> Option<&'a str> {
    json.get(name).and_then(Json::as_str)
}

fn count_of(json: &Json, name: &str) -> Option<i64> {
    json.get(name).and_then(Json::as_int)
}

fn claims_of(claims: &Json) -> &[Json] {
    claims
        .get("witness")
        .and_then(|witness| witness.get("claims"))
        .and_then(Json::as_array)
        .expect("the list of claims of the witness")
}

/// Runs `pass` behind the gate on `input`: the snapshot and the transaction.
fn gated(
    name: &str,
    input: &Module,
    contract: &Contract,
    pass: &dyn Pass,
) -> (Snapshot, Transaction) {
    let snapshot = Snapshot::from_frontend(input.clone()).expect("a module of the subset");
    let gate = Gate::new(context(), tmp(name), RunKind::Validation, environment());
    let transaction = gate.run(&snapshot, contract, pass).expect("the gate runs");
    eprintln!(
        "gate {name}: {:?}, reason {:?}",
        transaction.verdict, transaction.reason
    );
    (snapshot, transaction)
}

/// The semantic check of the record of the transaction.
fn semantic_of(transaction: &Transaction) -> String {
    let check = transaction
        .evidence
        .checks
        .iter()
        .find(|check| check.kind == "semantic")
        .expect("a semantic check in the record");
    eprintln!(
        "semantic: {:?}, reason {:?}, diagnostic {}",
        check.outcome, check.reason, check.diagnostic
    );
    assert_eq!(check.outcome, transaction.verdict);
    assert_eq!(
        check.reason, transaction.reason,
        "the verdict names the reason of its check"
    );
    check.diagnostic.clone()
}

#[test]
fn the_contract_digest_is_bound() {
    let pass = LoopNest::new();
    let bytes = pass.contract_bytes();
    assert_eq!(sha256_hex(bytes), CONTRACT_DIGEST);
    assert_eq!(pass.contract().digest(), CONTRACT_DIGEST);
    assert_eq!(
        Contract::from_bytes(bytes)
            .expect("a valid contract")
            .digest(),
        CONTRACT_DIGEST
    );
    assert!(
        !bytes.contains(&b'\r'),
        "the contract file has LF endings only"
    );
    // The contract carries the analyses the replay runs again and its notes
    // on what it refuses: a nest with an integer reduction, a guard pair.
    let contract_json = azro_opt::json::parse(CONTRACT).expect("the contract is JSON");
    let analyses = contract_json
        .get("analyses")
        .and_then(Json::as_array)
        .expect("the analyses of the contract");
    let notes = analyses.iter().filter_map(Json::as_str).collect::<Vec<_>>();
    assert_eq!(analyses.len(), 3);
    assert!(notes.iter().all(|note| note.starts_with("azro-loopnest/")));
    assert!(notes[1].contains("integer reduction"), "{notes:?}");
    assert!(notes[2].contains("guard pair"), "{notes:?}");
    // The contract is bound to what the pass applies.
    let contract = pass.contract();
    assert_eq!(contract.id(), "azro.loop-nest");
    assert_eq!(INTERCHANGE, (0, 1));
    let (family, revision) = contract.version().rsplit_once('.').expect("a revision");
    assert_eq!(family, "1.0.0+azro-loop-nest-interchange");
    assert_eq!(WITNESS_VERSION.rsplit('/').next(), Some(revision));
}

#[test]
fn an_ineligible_module_is_returned_unchanged() {
    let pass = LoopNest::new();
    let contract = pass.contract();
    // A bound of the inner loop that reads the outer counter, a float
    // accumulator that keeps its order, a print in the body: the crate and
    // the recognition refuse the three nests.
    for input in [triangle(), fprod(), printed()] {
        let before = print_module(&input);
        let output = pass.run(&input, &context(), &contract.limits());
        assert_eq!(print_module(&output.candidate), before);
        assert!(
            claims_of(&output.claims).is_empty(),
            "no claim: {:?}",
            output.claims
        );
        assert_eq!(
            str_of(output.claims.get("witness").expect("a witness"), "version"),
            Some(WITNESS_VERSION)
        );
    }
    // The gate keeps the module of the snapshot.
    let input = triangle();
    let (snapshot, transaction) = gated("unchanged", &input, &contract, &pass);
    let kept = transaction
        .accepted
        .as_ref()
        .map_or(snapshot.module(), |accepted| accepted.module());
    assert_eq!(print_module(kept), print_module(&input));
}

#[test]
fn a_legal_interchange_is_accepted_and_keeps_the_result() {
    let pass = LoopNest::new();
    let contract = pass.contract();
    let input = last();
    assert_eq!(verify_module(&input), Ok(()));
    // The pass proposes the interchange of the two loops of its only nest.
    let output = pass.run(&input, &context(), &contract.limits());
    assert_eq!(str_of(&output.claims, "strategy"), Some("certificate"));
    assert_eq!(
        str_of(output.claims.get("witness").expect("a witness"), "version"),
        Some(WITNESS_VERSION)
    );
    let claims = claims_of(&output.claims);
    assert_eq!(claims.len(), 1);
    assert_eq!(str_of(&claims[0], "function"), Some("last"));
    assert_eq!(count_of(&claims[0], "nest"), Some(0));
    assert_eq!(count_of(&claims[0], "p"), Some(INTERCHANGE.0 as i64));
    assert_eq!(count_of(&claims[0], "q"), Some(INTERCHANGE.1 as i64));
    assert_eq!(
        str_of(&output.claims, "context_digest"),
        Some(context().digest())
    );
    assert!(
        !output
            .claims
            .contains_any_string(&["PASS", "FAIL", "INCONCLUSIVE"])
    );
    let candidate = print_module(&output.candidate);
    assert_ne!(candidate, print_module(&input));
    // The gate accepts the candidate and installs exactly it.
    let (_snapshot, transaction) = gated("accepted", &input, &contract, &pass);
    assert!(matches!(transaction.verdict, Outcome::Pass));
    assert_eq!(transaction.reason, None);
    assert!(transaction.is_accepted());
    let installed = transaction
        .accepted
        .as_ref()
        .expect("the candidate is installed");
    assert_eq!(print_module(installed.module()), candidate);
    // The record carries the digest of the contract.
    assert_eq!(transaction.evidence.contract_digest, CONTRACT_DIGEST);
    let record = std::fs::read_to_string(&transaction.record_path).expect("the record");
    assert!(
        record.contains(CONTRACT_DIGEST),
        "the record names the digest of the contract"
    );
    // The equivalence of the installed candidate on the module, with the
    // helper of this file.
    let original = &input.functions[0];
    let installed_function = &installed.module().functions[0];
    for n in 0..=6 {
        for m in 0..=6 {
            let args = [Val::Int(n), Val::Int(m)];
            assert_eq!(run_function(original, &args), last_of(n, m));
            assert_eq!(
                run_function(installed_function, &args),
                last_of(n, m),
                "n = {n}, m = {m}"
            );
        }
    }
    // The equivalence on the nest, with the bounded comparison of the crate.
    let recognized = recognized(&input.functions[0]);
    let rewritten = interchange(
        &recognized.nest,
        INTERCHANGE.0,
        INTERCHANGE.1,
        &NestLimits::default(),
        AliasPolicy::Conservative,
    )
    .expect("the interchange is legal");
    assert_eq!(
        rewritten.transformation,
        Transformation::Interchange {
            p: INTERCHANGE.0,
            q: INTERCHANGE.1
        }
    );
    assert_eq!(
        rewritten.counter_map,
        vec![Affine::counter(1), Affine::counter(0)]
    );
    let mut inputs = Vec::new();
    for n in 0..=4 {
        for m in 0..=4 {
            for start in [0, 3, -7] {
                inputs.push(starting_at(&recognized, &[("n", n), ("m", m)], start));
            }
        }
    }
    let report = validate_bounded(&recognized.nest, &rewritten, &inputs);
    assert_eq!(report.inputs, 75);
    assert_eq!(report.fallbacks, 0);
    assert_eq!(report.mismatches, Vec::<usize>::new());
    assert_eq!(report.equivalent, report.inputs);
    // A parameter above the limit of the guard takes the fallback, which is
    // the nest before the transformation.
    let mut narrow = rewritten;
    narrow.guard.param_limit = 3;
    let fallback =
        emit(&input, &FnName::from("last"), &recognized, &narrow).expect("the fallback is emitted");
    assert_eq!(verify_module(&fallback), Ok(()));
    let slow = &fallback.functions[0];
    for (n, m) in [(0, 0), (3, 4), (4, 3), (6, 6)] {
        let args = [Val::Int(n), Val::Int(m)];
        assert_eq!(run_function(slow, &args), last_of(n, m), "n = {n}, m = {m}");
    }
}

#[test]
fn a_reordering_that_rests_on_a_reduction_installs_nothing() {
    let pass = LoopNest::new();
    let contract = pass.contract();
    let input = sum();
    assert_eq!(verify_module(&input), Ok(()));
    // The dependence test of the crate reports no dependence of an integer
    // reduction, so the pass proposes the interchange.
    let recognized = recognized(&input.functions[0]);
    let analysis = analyze(
        &recognized.nest,
        &NestLimits::default(),
        AliasPolicy::Conservative,
    )
    .expect("the dependence test decides the nest");
    assert_eq!(analysis.reductions, vec![0]);
    assert!(analysis.dependences.is_empty());
    let output = pass.run(&input, &context(), &contract.limits());
    assert_eq!(claims_of(&output.claims).len(), 1);
    assert_ne!(print_module(&output.candidate), print_module(&input));
    // The checker refuses it: the fact the reordering rests on is not in the
    // kernel (D-13), and the previous module is kept.
    let (snapshot, transaction) = gated("reduction", &input, &contract, &pass);
    assert!(matches!(transaction.verdict, Outcome::Inconclusive));
    assert_eq!(transaction.reason.as_deref(), Some("missing-semantic-rule"));
    assert!(!transaction.is_accepted());
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert!(diagnostic.contains("reduction"), "{diagnostic}");
    assert_eq!(print_module(snapshot.module()), print_module(&input));
}

#[test]
fn an_illegal_interchange_presented_as_legal_is_refused() {
    // A float accumulator keeps its dependences: the crate refuses the
    // interchange, and the honest pass claims nothing.
    let input = fprod();
    assert_eq!(verify_module(&input), Ok(()));
    let pass = LoopNest::new();
    let contract = pass.contract();
    let honest = pass.run(&input, &context(), &contract.limits());
    assert!(claims_of(&honest.claims).is_empty());
    assert_eq!(print_module(&honest.candidate), print_module(&input));
    let recognized = recognized(&input.functions[0]);
    let refused = interchange(
        &recognized.nest,
        0,
        1,
        &NestLimits::default(),
        AliasPolicy::Conservative,
    )
    .expect_err("the interchange reverses a dependence");
    assert!(
        format!("{refused:?}").starts_with("Violated"),
        "{refused:?}"
    );
    // The forged pass claims the interchange anyway: the replay computes the
    // dependences again and refuses.
    let forged = Forged(&input, [1, 0]);
    let (snapshot, transaction) = gated("illegal", &input, &contract, &forged);
    assert!(matches!(transaction.verdict, Outcome::Fail));
    assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
    assert!(!transaction.is_accepted());
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert!(
        diagnostic.contains("not legal for the dependences recomputed from the input"),
        "{diagnostic}"
    );
    assert_eq!(print_module(snapshot.module()), print_module(&input));
}

#[test]
fn a_candidate_that_is_not_the_declared_rewriting_is_refused() {
    // The loops are swapped and the counters keep their names: the body
    // reads the counters of the other loops. On (5, 2) the program below
    // answers 14 where the program before answers 41.
    let input = last();
    let other = hand_interchanged(&input, [0, 1]);
    assert_eq!(
        run_function(&other.functions[0], &[Val::Int(5), Val::Int(2)]),
        Val::Int(14)
    );
    assert_eq!(
        run_function(&input.functions[0], &[Val::Int(5), Val::Int(2)]),
        last_of(5, 2)
    );
    // The declaration is the one the honest pass writes; the candidate is
    // not the rewriting it names.
    let pass = LoopNest::new();
    let contract = pass.contract();
    let honest = pass.run(&input, &context(), &contract.limits());
    let forged = Forged(&input, [0, 1]);
    let (_snapshot, transaction) = gated("other", &input, &contract, &forged);
    assert!(claims_of(&forged.run(&input, &context(), &contract.limits()).claims).len() == 1);
    assert!(matches!(transaction.verdict, Outcome::Fail));
    assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
    assert!(!transaction.is_accepted());
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert!(
        diagnostic.contains("is not the rewriting of the declared interchange"),
        "{diagnostic}"
    );
    let _ = honest;
}

#[test]
fn a_limit_stops_and_nothing_is_installed() {
    // The pass is bounded by the limits of the subset: a nest of two loops
    // is outside a bound of one loop.
    let input = last();
    let narrow_pass = LoopNest::with_limits(NestLimits {
        max_depth: 1,
        ..NestLimits::default()
    });
    let contract = narrow_pass.contract();
    let output = narrow_pass.run(&input, &context(), &contract.limits());
    assert_eq!(print_module(&output.candidate), print_module(&input));
    assert!(claims_of(&output.claims).is_empty());
    // The limit of the gate: a depth of recursion of the checker below the
    // depth of the claims of the pass.
    let narrowed = CONTRACT.replace(
        "\"checker_recursion_depth\": 64",
        "\"checker_recursion_depth\": 2",
    );
    assert_ne!(
        narrowed, CONTRACT,
        "the contract of the file holds the limit"
    );
    let narrow = Contract::from_bytes(narrowed.as_bytes()).expect("a valid contract");
    assert_ne!(narrow.digest(), CONTRACT_DIGEST);
    let pass = LoopNest::new();
    let honest = pass.run(&input, &context(), &narrow.limits());
    assert_eq!(claims_of(&honest.claims).len(), 1);
    let snapshot = Snapshot::from_frontend(input.clone()).expect("a module of the subset");
    let gate = Gate::new(context(), tmp("limit"), RunKind::Validation, environment());
    match gate.run(&snapshot, &narrow, &pass) {
        Ok(transaction) => {
            eprintln!(
                "gate limit: {:?}, reason {:?}",
                transaction.verdict, transaction.reason
            );
            assert!(!matches!(transaction.verdict, Outcome::Pass));
            assert_eq!(transaction.reason.as_deref(), Some("resource-limit"));
            assert!(!transaction.is_accepted());
            assert!(transaction.accepted.is_none());
        }
        Err(error) => {
            eprintln!("gate limit: the gate refuses to run: {error:?}");
            assert!(
                format!("{error:?}").to_lowercase().contains("limit"),
                "{error:?}"
            );
        }
    }
    assert_eq!(print_module(snapshot.module()), print_module(&input));
}

// The refusals of the replay that no test above reached (BACKEND-38, after
// VERIFY-09). The replay (`src/loop_nest_replay.rs`) is a private module: every
// test goes through the gate and `checker::check`, and names the line of the
// replay or the function of `azro-loopnest` it reaches.

/// Reaches `loop_nest_replay::replay` at its first refusal, the number of
/// claims, through `checker::check`: a certificate holds at most one claim.
/// The candidate is the honest rewriting of the first claim, so only the
/// number of claims can refuse it; the second claim names an interchange that
/// the candidate does not hold (the mutant M6 of VERIFY-09).
#[test]
fn replay_refuses_a_certificate_of_two_claims() {
    let input = two_nests();
    assert_eq!(verify_module(&input), Ok(()));
    let pass = LoopNest::new();
    let contract = pass.contract();
    let honest = pass.run(&input, &context(), &contract.limits());
    let claims = claims_of(&honest.claims);
    assert_eq!(claims.len(), 1);
    assert_eq!(str_of(&claims[0], "function"), Some("last"));
    assert_eq!(
        print_function(&honest.candidate.functions[1]),
        print_function(&input.functions[1]),
        "the nest of @other is not rewritten"
    );
    let context = context();
    let digest = context.digest();
    // The candidate is accepted with the one honest claim.
    let one = certificate(digest, witness_of(vec![claim("last", 0, 0, 1)]));
    let (_, control) = gated(
        "two-claims-one",
        &input,
        &contract,
        &Given(&honest.candidate, one),
    );
    assert!(matches!(control.verdict, Outcome::Pass));
    // The same candidate with two claims is refused and nothing is installed:
    // the second claim would not be looked at.
    let two = certificate(
        digest,
        witness_of(vec![claim("last", 0, 0, 1), claim("other", 0, 0, 1)]),
    );
    let (snapshot, transaction) = gated(
        "two-claims",
        &input,
        &contract,
        &Given(&honest.candidate, two),
    );
    assert!(matches!(transaction.verdict, Outcome::Fail));
    assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
    assert!(!transaction.is_accepted());
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert_eq!(
        diagnostic,
        "the replay admits at most one transformation per module"
    );
    assert_eq!(print_module(snapshot.module()), print_module(&input));
}

/// Reaches `loop_nest_replay::replay` at the refusal of the pair through
/// `checker::check`: the two loops of a claim are two distinct loops of the
/// claimed nest, the first above the second. The candidate is the honest
/// rewriting, so that only the declared pair can refuse it (the mutant M10 of
/// VERIFY-09). A nest of two loops holds one pair with `p < q`, the declared
/// pair, and it is admitted.
#[test]
fn replay_refuses_a_pair_that_is_not_two_loops_in_order() {
    let input = last();
    let pass = LoopNest::new();
    let contract = pass.contract();
    let honest = pass.run(&input, &context(), &contract.limits());
    let nest = recognized(&input.functions[0]);
    assert_eq!(nest.nest.depth(), 2);
    let context = context();
    let digest = context.digest();
    let declared = certificate(digest, witness_of(vec![claim("last", 0, 0, 1)]));
    let (_, control) = gated(
        "pair-declared",
        &input,
        &contract,
        &Given(&honest.candidate, declared),
    );
    assert!(matches!(control.verdict, Outcome::Pass));
    // `p >= q` and `q >= depth` are refused before any rewriting is rebuilt.
    for (p, q) in [(1, 0), (1, 1), (0, 2)] {
        let claims = certificate(digest, witness_of(vec![claim("last", 0, p, q)]));
        let (snapshot, transaction) = gated(
            &format!("pair-{p}-{q}"),
            &input,
            &contract,
            &Given(&honest.candidate, claims),
        );
        assert!(matches!(transaction.verdict, Outcome::Fail), "({p}, {q})");
        assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
        assert!(!transaction.is_accepted());
        assert!(transaction.accepted.is_none());
        let diagnostic = semantic_of(&transaction);
        assert_eq!(
            diagnostic,
            format!("loops {p} and {q} are not two loops of the claimed nest, of depth 2")
        );
        assert_eq!(print_module(snapshot.module()), print_module(&input));
    }
}

/// Reaches `loop_nest_replay::replay` where it recomputes the dependences of
/// a nest of two lists and asks the legality of the interchange, through
/// `checker::check`. No module of the Typed IR reaches the refusal of a guard
/// pair of the replay (the mutant M7 of VERIFY-09 survives here): the
/// recognition gives every accumulator a class of its own and proves every
/// pair of lists distinct, and the replay asks a conservative analysis, which
/// reports no guard pair. What a module reaches is bound: the two lists are
/// analysed together, and the dependence of one of them refuses the
/// interchange; two lists without a dependence are interchanged and installed.
#[test]
fn replay_refuses_an_interchange_that_reverses_one_of_two_lists() {
    let input = two_lists();
    assert_eq!(verify_module(&input), Ok(()));
    let nest = recognized(&input.functions[0]);
    assert_eq!(nest.nest.bases.len(), 2);
    assert_eq!(nest.nest.proven_distinct, vec![(0, 1)]);
    let limits = NestLimits::default();
    for policy in [AliasPolicy::Conservative, AliasPolicy::GuardIdentity] {
        let analysis = analyze(&nest.nest, &limits, policy).expect("the test decides the nest");
        assert!(
            analysis.reductions.is_empty() && analysis.guard_pairs.is_empty(),
            "{analysis:?}"
        );
        assert_eq!(analysis.dependences.len(), 1, "{analysis:?}");
    }
    let analysis =
        analyze(&nest.nest, &limits, AliasPolicy::Conservative).expect("the test decides the nest");
    let dependence = &analysis.dependences[0];
    let accesses = nest.nest.accesses();
    assert_eq!(accesses[dependence.from].base, accesses[dependence.to].base);
    assert_eq!(
        nest.nest.bases[accesses[dependence.from].base].elem,
        Elem::Float
    );
    assert_eq!(dependence.alpha, Vec::<i64>::new());
    assert_eq!(dependence.delta, 0);
    // The honest pass claims nothing.
    let pass = LoopNest::new();
    let contract = pass.contract();
    let honest = pass.run(&input, &context(), &contract.limits());
    assert!(claims_of(&honest.claims).is_empty());
    assert_eq!(print_module(&honest.candidate), print_module(&input));
    // The forged pass claims the interchange anyway: the replay recomputes the
    // dependence of the float list and refuses.
    let forged = Forged(&input, [1, 0]);
    let (snapshot, transaction) = gated("two-lists", &input, &contract, &forged);
    assert!(matches!(transaction.verdict, Outcome::Fail));
    assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
    assert!(!transaction.is_accepted());
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert_eq!(
        diagnostic,
        "the interchange of loops 0 and 1 is not legal for the dependences recomputed from the input: Violated { first: 1, second: 1, distance: [1, -1] }"
    );
    assert_eq!(print_module(snapshot.module()), print_module(&input));
    // Two lists without a dependence: the interchange is legal and installed,
    // and the first list keeps the result of the program.
    let clean = two_copies();
    assert_eq!(verify_module(&clean), Ok(()));
    let clean_nest = recognized(&clean.functions[0]);
    let clean_analysis = analyze(&clean_nest.nest, &limits, AliasPolicy::GuardIdentity)
        .expect("the test decides the nest");
    assert!(clean_analysis.dependences.is_empty() && clean_analysis.guard_pairs.is_empty());
    let output = pass.run(&clean, &context(), &contract.limits());
    assert_eq!(claims_of(&output.claims).len(), 1);
    let (_, transaction) = gated("two-copies", &clean, &contract, &pass);
    assert!(matches!(transaction.verdict, Outcome::Pass));
    let installed_function = &transaction
        .accepted
        .as_ref()
        .expect("the candidate is installed")
        .module()
        .functions[0];
    for n in 0..=5 {
        for m in 0..=5 {
            assert_eq!(
                run_function(installed_function, &[Val::Int(n), Val::Int(m)]),
                last_of(n, m),
                "n = {n}, m = {m}"
            );
        }
    }
}

/// Reaches `analyze` and `interchange` of `azro-loopnest`, the functions the
/// replay calls to recompute the dependences and to ask the legality, on a
/// nest whose dependence has a non-zero distance (the mutant D3 of the
/// dependence analysis, which no module reaches: the recognition gives every
/// accumulator one element at the index 0, so every dependence of a module has
/// the distance 0). The replay itself is reached with the distance it
/// recomputes on a float accumulator, and the diagnostic names that distance.
#[test]
fn analyze_and_interchange_bind_a_non_zero_distance_that_the_replay_recomputes() {
    let nest = shifted();
    let limits = NestLimits::default();
    let analysis =
        analyze(&nest, &limits, AliasPolicy::Conservative).expect("the test decides the nest");
    // One dependence, from the write of `a[i + 1]` to the read of `a[i]`: the
    // points that touch the same element are one iteration of `i` apart.
    assert!(analysis.reductions.is_empty() && analysis.guard_pairs.is_empty());
    assert_eq!(analysis.dependences.len(), 1);
    let dependence = &analysis.dependences[0];
    assert_eq!(
        (
            dependence.from,
            dependence.to,
            dependence.from_stmt,
            dependence.to_stmt
        ),
        (0, 1, 0, 1)
    );
    // Only the counters the index functions use are listed: a difference has
    // one coordinate per listed counter, and the legality completes it with
    // zeros up to the depth of the nest.
    assert_eq!(dependence.alpha, vec![1]);
    assert_eq!(dependence.delta, 1);
    assert!(dependence.contains(&[1]));
    assert!(!dependence.contains(&[0]) && !dependence.contains(&[2]));
    // The interchange of loops 0 and 1 reverses that dependence: once `j` is
    // the outer loop, the point (i + 1, j - 1) comes before (i, j).
    let refused = interchange(&nest, 0, 1, &limits, AliasPolicy::Conservative)
        .expect_err("the interchange reverses a dependence");
    assert_eq!(
        refused,
        Refused::Violated {
            first: 0,
            second: 1,
            distance: vec![1, -1]
        }
    );
    // The reverse pair is no pair at all: the crate refuses it before any
    // dependence is read.
    assert_eq!(
        interchange(&nest, 1, 0, &limits, AliasPolicy::Conservative),
        Err(Refused::NotALoopPair)
    );
    // The replay on a module: the dependence of the float accumulator (no
    // counter, distance 0) is reversed, and the refusal names the distance
    // the replay computed again from the input.
    let input = fprod();
    let forged = Forged(&input, [1, 0]);
    let contract = LoopNest::new().contract();
    let (snapshot, transaction) = gated("distance", &input, &contract, &forged);
    assert!(matches!(transaction.verdict, Outcome::Fail));
    assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
    assert!(transaction.accepted.is_none());
    let diagnostic = semantic_of(&transaction);
    assert_eq!(
        diagnostic,
        "the interchange of loops 0 and 1 is not legal for the dependences recomputed from the input: Violated { first: 0, second: 0, distance: [1, -1] }"
    );
    assert_eq!(print_module(snapshot.module()), print_module(&input));
}

/// Reaches `checker::replay` at the refusal of the version of the witness: a
/// witness of a version this checker does not replay is refused, and the
/// diagnostic names the version found and the two versions replayed.
#[test]
fn checker_names_the_versions_of_a_witness_it_cannot_replay() {
    let input = last();
    let contract = LoopNest::new().contract();
    for (tag, found) in [
        ("next", "azro-loop-nest-certificate/2"),
        ("fold", "azro-const-fold-certificate/0"),
    ] {
        let witness = Json::object(vec![("version", Json::string(found))]);
        let claims = certificate(context().digest(), witness);
        let (snapshot, transaction) = gated(
            &format!("version-{tag}"),
            &input,
            &contract,
            &Given(&input, claims),
        );
        assert!(matches!(transaction.verdict, Outcome::Fail), "{found}");
        assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
        assert!(transaction.accepted.is_none());
        assert_eq!(
            semantic_of(&transaction),
            format!(
                "the version of the witness is `{found}`, not `azro-const-fold-certificate/1` nor `azro-loop-nest-certificate/1`: this checker replays a const-fold witness of the first version or a loop-nest witness of the second with at most one claim"
            )
        );
        assert_eq!(print_module(snapshot.module()), print_module(&input));
    }
}
