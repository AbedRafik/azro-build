//! The loop-nest pass behind the gate of the Verified Optimization Layer: its
//! contract is bound to its bytes (CT-09), an ineligible nest comes back
//! unchanged, a legal interchange is accepted and keeps the result of the
//! program, a forged claim is refused and a limit stops without installing.
//!
//! No evaluator of `azro_ir::Module` can be used by a test of this crate: the
//! one of `azro-loopnest` is private to its own tests, and `azro-interpreter`
//! would add a dependency edge. The equivalence of the installed candidate is
//! bound by a helper local to this file (a small evaluator of the control flow
//! and of the arithmetic the fixtures use) and by the bounded comparison of
//! `azro-loopnest` on small inputs. Both are evidence on these inputs, not a
//! proof of equivalence.

use std::collections::HashMap;
use std::path::PathBuf;

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, UnaryOp, ValueId,
};
use azro_loopnest::emit::emit;
use azro_loopnest::recognize::{ParamValue, Recognized, recognize};
use azro_loopnest::{
    Affine, AliasPolicy, Guard, Input, Limits as NestLimits, Rewritten, Transformation, Word,
    analyze, interchange, validate_bounded,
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
const CONTRACT_DIGEST: &str = "1cd6c297908f99031251f68f2beea46bfe0211fa77bcc4c7eb6c3e9005656f68";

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

/// Builds `fn @name(params: int...) -> scalar`: `s = init; for i in 0..u0 { ...
/// for j in 0..u1 { body } }; s`, in the canonical shape that `recognize`
/// reads, with one name per value as the verifier of the Typed IR requires.
fn canonical(name: &str, params: &[&str], uppers: &[Upper], scalar: Scalar, body: Body) -> Module {
    let depth = uppers.len();
    assert!(depth >= 2, "the fixtures hold two loops at least");
    let inner = depth - 1;
    let line = 10;
    let (init, init_op) = scalar.init();
    let mut blocks = vec![block(
        "entry",
        Vec::new(),
        vec![
            ins(Some("zero"), Op::ConstInt(0), line),
            ins(Some(init), init_op, line),
        ],
        jump("h0", &["zero", init], line),
    )];
    // The headers: `h{k}` tests `h{k}_c{k} < upper`; the true edge enters the
    // next header or the body, the false edge leaves to the latch of loop
    // `k - 1` or to the exit.
    for (k, bound) in uppers.iter().copied().enumerate() {
        let c = |place: &str, t: usize| format!("{place}{k}_c{t}");
        let s = format!("h{k}_s");
        let mut inputs = vec![param(&c("h", k), Type::Int)];
        for t in 0..k {
            inputs.push(param(&c("h", t), Type::Int));
        }
        inputs.push(param(&s, scalar.ty()));
        let upper = match bound {
            Upper::Param(name) => name.to_owned(),
            Upper::Outer => c("h", 0),
        };
        let cond = format!("h{k}_cond");
        let instrs = vec![bin(&cond, BinaryOp::ILt, &c("h", k), &upper, line)];
        // The first value of the counter of the next header enters with the
        // true edge; the body takes the counters and the scalar only.
        let mut then = Vec::new();
        if k < inner {
            then.push("zero".to_owned());
        }
        // The body takes the inner counter first, then the outer counters.
        for t in (0..=k).rev() {
            then.push(c("h", t));
        }
        then.push(s.clone());
        let mut else_args = Vec::new();
        for t in 0..k {
            else_args.push(c("h", t));
        }
        else_args.push(s);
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
    // The body: the statements of the nest, then the step of the innermost
    // counter.
    let mut inputs = vec![param(&format!("b_c{inner}"), Type::Int)];
    for t in 0..inner {
        inputs.push(param(&format!("b_c{t}"), Type::Int));
    }
    inputs.push(param("b_s", scalar.ty()));
    let (mut instrs, updated) = match body {
        Body::Last => (
            vec![
                ins(Some("b_ten"), Op::ConstInt(10), line),
                bin("b_t0", BinaryOp::IMul, "b_c0", "b_ten", line),
                bin("b_t1", BinaryOp::IAdd, "b_t0", "b_c1", line),
            ],
            "b_t1",
        ),
        Body::Sum => (
            vec![bin("b_t0", BinaryOp::IAdd, "b_s", "b_c1", line)],
            "b_t0",
        ),
        Body::Product => (
            vec![
                ins(Some("b_f"), Op::ConstFloat(1.5), line),
                bin("b_t0", BinaryOp::FMul, "b_s", "b_f", line),
            ],
            "b_t0",
        ),
    };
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
    args.push(updated.to_owned());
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
        inputs.push(param(&format!("l{j}_s"), scalar.ty()));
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
        args.push(format!("l{j}_s"));
        blocks.push(block(
            &format!("l{j}"),
            inputs,
            instrs,
            jump(&format!("h{j}"), &refs(&args), line),
        ));
    }
    blocks.push(block(
        "exit",
        vec![param("x_s", scalar.ty())],
        Vec::new(),
        ret("x_s", line),
    ));
    let function = Function {
        name: FnName::from(name),
        params: params.iter().map(|name| param(name, Type::Int)).collect(),
        result: scalar.ty(),
        loc: Some(at(line)),
        slots: Vec::new(),
        blocks,
    };
    Module {
        name: name.to_owned(),
        slots: Vec::new(),
        functions: vec![function],
    }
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

// The gate.

fn context() -> Context {
    Context::new(
        "x86_64-unknown-linux-gnu".to_owned(),
        "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            .to_owned(),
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
