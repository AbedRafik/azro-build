//! Independent probes of the structural verifier of the Typed IR (review
//! VERIFY-04 of task AZ-0022), written against `docs/architecture/TYPED_IR.md`
//! (fifth version: sections 3 to 5, 7 and 7.1) and not against the tests of
//! the author.
//!
//! Every probe is named by the invariant or the rule it probes. A probe whose
//! name starts with `finding_` or `observed_` asserts what the verifier did
//! on 2026-12-19 where the specification asks another judgement, or says
//! nothing: the review
//! `docs/architecture/REVIEW_TYPED_IR_VERIFIER_2026-12-19.md` gives each one
//! its program, its report and the line of the specification. The fix of a
//! finding inverts the assertion of its probe.
//!
//! V3 and V8 cannot fail with the structures of the crate: one probe each
//! states it.

use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, Edge, ErrorCode, FnName, Function, Instruction, Kind, KwArg, Label, Module,
    Op, OperatorCode, Param, SlotDecl, SlotId, SourceLoc, Terminator, Type, UnaryOp, ValueId,
};

macro_rules! accept {
    () => {
        Expect::Accepts
    };
}

/// The report starts with `typed-ir error <id> (<name>) at <at>: ` and its
/// message contains `<has>` when it is given.
macro_rules! reject {
    ($id:expr, $name:expr, $at:expr) => {
        Expect::Rejects {
            id: $id,
            name: $name,
            at: $at.to_owned(),
            has: None,
        }
    };
    ($id:expr, $name:expr, $at:expr, $has:expr) => {
        Expect::Rejects {
            id: $id,
            name: $name,
            at: $at.to_owned(),
            has: Some($has.to_owned()),
        }
    };
}

macro_rules! probe {
    ($name:expr, $module:expr, $expect:expr) => {
        Probe {
            name: $name.to_owned(),
            module: $module,
            expect: $expect,
        }
    };
}

enum Expect {
    Accepts,
    Rejects {
        id: &'static str,
        name: &'static str,
        at: String,
        has: Option<String>,
    },
}

struct Probe {
    name: String,
    module: Module,
    expect: Expect,
}

fn run(probes: Vec<Probe>) {
    for probe in probes {
        let actual = match verify_module(&probe.module) {
            Ok(()) => "accepted".to_owned(),
            Err(error) => error.to_string(),
        };
        match &probe.expect {
            Expect::Accepts => {
                assert_eq!(actual, "accepted", "{}", probe.name);
            }
            Expect::Rejects { id, name, at, has } => {
                let prefix = format!("typed-ir error {id} ({name}) at {at}: ");
                assert!(
                    actual.starts_with(&prefix),
                    "{}: expected a report that starts with `{prefix}`, got `{actual}`",
                    probe.name
                );
                if let Some(has) = has {
                    assert!(
                        actual.contains(has.as_str()),
                        "{}: expected `{has}` in the report, got `{actual}`",
                        probe.name
                    );
                }
            }
        }
    }
}

// The builders, in the style of the helpers of `tests/verifier.rs`.

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn s(name: &str) -> SlotId {
    SlotId::from(name)
}

fn at(line: u32, column: u32) -> SourceLoc {
    SourceLoc::new(line, column)
}

fn i(result: Option<&str>, ty: Option<Type>, op: Op, line: u32, column: u32) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(line, column),
    }
}

/// One instruction at `@1:1`.
fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    i(result, ty, op, 1, 1)
}

fn ci(name: &str, n: i64) -> Instruction {
    ins(Some(name), None, Op::ConstInt(n))
}

fn cf(name: &str, x: f64) -> Instruction {
    ins(Some(name), None, Op::ConstFloat(x))
}

fn cb(name: &str, value: bool) -> Instruction {
    ins(Some(name), None, Op::ConstBool(value))
}

fn cs(name: &str, text: &str) -> Instruction {
    ins(Some(name), None, Op::ConstStr(text.to_owned()))
}

fn cn(name: &str) -> Instruction {
    ins(Some(name), None, Op::ConstNone)
}

fn un(result: &str, op: UnaryOp, operand: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::Unary {
            op,
            operand: v(operand),
        },
    )
}

fn bin(result: &str, op: BinaryOp, lhs: &str, rhs: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::Binary {
            op,
            lhs: v(lhs),
            rhs: v(rhs),
        },
    )
}

/// The same instruction with a written result type.
fn typed(mut instr: Instruction, ty: Type) -> Instruction {
    instr.ty = Some(ty);
    instr
}

fn boxed(result: &str, operand: &str, ty: Type) -> Instruction {
    ins(
        Some(result),
        Some(ty),
        Op::Box {
            operand: v(operand),
        },
    )
}

fn unboxed(result: &str, operand: &str, member: Type) -> Instruction {
    ins(
        Some(result),
        Some(member),
        Op::Unbox {
            operand: v(operand),
        },
    )
}

fn kind_test(result: &str, operand: &str, kind: Kind) -> Instruction {
    ins(
        Some(result),
        None,
        Op::KindTest {
            operand: v(operand),
            kind,
        },
    )
}

fn store(slot: &str, operand: &str) -> Instruction {
    ins(
        None,
        None,
        Op::StoreBox {
            slot: s(slot),
            operand: v(operand),
        },
    )
}

fn load_global(result: &str, slot: &str) -> Instruction {
    ins(Some(result), None, Op::LoadGlobal { slot: s(slot) })
}

fn load_local(result: &str, slot: &str, name: &str, module_slot: Option<&str>) -> Instruction {
    ins(
        Some(result),
        None,
        Op::LoadLocal {
            slot: s(slot),
            name: name.to_owned(),
            module_slot: module_slot.map(s),
        },
    )
}

fn truthy(result: &str, operand: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::Truthy {
            operand: v(operand),
        },
    )
}

fn dyn_truthy(result: &str, operand: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::DynTruthy {
            operand: v(operand),
        },
    )
}

fn call(result: &str, callee: &str, args: &[&str], ty: Type) -> Instruction {
    ins(
        Some(result),
        Some(ty),
        Op::Call {
            callee: FnName::from(callee),
            args: args.iter().map(|arg| v(arg)).collect(),
            catch: None,
        },
    )
}

fn dyn_call(result: &str, callee: &str, args: &[&str], kwargs: &[(&str, &str)]) -> Instruction {
    ins(
        Some(result),
        None,
        Op::DynCall {
            callee: v(callee),
            args: args.iter().map(|arg| v(arg)).collect(),
            kwargs: kwargs
                .iter()
                .map(|(name, value)| KwArg {
                    name: (*name).to_owned(),
                    value: v(value),
                })
                .collect(),
        },
    )
}

fn print(operand: &str) -> Instruction {
    ins(
        None,
        None,
        Op::Print {
            operand: v(operand),
        },
    )
}

fn dyn_binop(result: &str, op: OperatorCode, lhs: &str, rhs: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::DynBinop {
            op,
            lhs: v(lhs),
            rhs: v(rhs),
        },
    )
}

fn dyn_unop(result: &str, op: OperatorCode, operand: &str) -> Instruction {
    ins(
        Some(result),
        None,
        Op::DynUnop {
            op,
            operand: v(operand),
        },
    )
}

fn union(members: &[Type]) -> Type {
    Type::Union(members.to_vec())
}

fn ret(value: Option<&str>) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(1, 1),
    }
}

fn ret_at(value: Option<&str>, loc: SourceLoc) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc,
    }
}

fn jump(target: &str, args: &[&str]) -> Terminator {
    Terminator::Jump {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
        loc: at(1, 1),
    }
}

fn jump_at(target: &str, args: &[&str], loc: SourceLoc) -> Terminator {
    Terminator::Jump {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
        loc,
    }
}

fn edge(target: &str, args: &[&str]) -> Edge {
    Edge {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
    }
}

fn br(
    cond: &str,
    then_target: &str,
    then_args: &[&str],
    else_target: &str,
    else_args: &[&str],
) -> Terminator {
    Terminator::Br {
        cond: v(cond),
        then_edge: edge(then_target, then_args),
        else_edge: edge(else_target, else_args),
        loc: at(1, 1),
    }
}

fn raise() -> Terminator {
    raise_at(at(1, 1))
}

fn raise_at(loc: SourceLoc) -> Terminator {
    Terminator::Raise {
        code: ErrorCode::Value,
        loc,
    }
}

fn raise_type(lhs: &str, rhs: Option<&str>) -> Terminator {
    raise_type_op(OperatorCode::Add, lhs, rhs)
}

fn raise_type_op(op: OperatorCode, lhs: &str, rhs: Option<&str>) -> Terminator {
    Terminator::RaiseType {
        op,
        lhs: v(lhs),
        rhs: rhs.map(v),
        loc: at(1, 1),
    }
}

fn raise_undefined(name: &str) -> Terminator {
    Terminator::RaiseUndefined {
        name: name.to_owned(),
        loc: at(1, 1),
    }
}

fn params(list: &[(&str, Type)]) -> Vec<Param> {
    list.iter()
        .map(|(name, ty)| Param {
            name: v(name),
            ty: ty.clone(),
        })
        .collect()
}

fn block(label: &str, params: Vec<Param>, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::from(label),
        params,
        instrs,
        term,
    }
}

fn err() -> Block {
    block("err", vec![], vec![], Terminator::RetErr)
}

fn decl(name: &str) -> SlotDecl {
    SlotDecl {
        name: s(name),
        comment: None,
    }
}

fn function(
    name: &str,
    params: Vec<Param>,
    result: Type,
    slots: Vec<SlotDecl>,
    blocks: Vec<Block>,
) -> Function {
    function_at(name, params, result, slots, blocks, Some(at(1, 1)))
}

fn function_at(
    name: &str,
    params: Vec<Param>,
    result: Type,
    slots: Vec<SlotDecl>,
    blocks: Vec<Block>,
    loc: Option<SourceLoc>,
) -> Function {
    Function {
        name: FnName::from(name),
        params,
        result,
        loc,
        slots,
        blocks,
    }
}

/// A function with an `entry` block and an `err` block.
fn simple(name: &str, result: Type, instrs: Vec<Instruction>, term: Terminator) -> Function {
    let entry = block("entry", vec![], instrs, term);
    function(name, vec![], result, vec![], vec![entry, err()])
}

/// A function with an `entry` block, local slots and an `err` block.
fn local(
    name: &str,
    result: Type,
    slots: Vec<SlotDecl>,
    instrs: Vec<Instruction>,
    term: Terminator,
) -> Function {
    let entry = block("entry", vec![], instrs, term);
    function(name, vec![], result, slots, vec![entry, err()])
}

/// A function with an `entry` block and no `err` block.
fn plain(name: &str, result: Type, instrs: Vec<Instruction>, term: Terminator) -> Function {
    let entry = block("entry", vec![], instrs, term);
    function(name, vec![], result, vec![], vec![entry])
}

fn module_of(functions: Vec<Function>) -> Module {
    with_slots(vec![], functions)
}

fn with_slots(slots: Vec<SlotDecl>, functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "review".to_owned(),
        slots,
        functions,
    }
}

/// `@g(%p: int) -> int`, the callee of the probes on `call`.
fn callee() -> Function {
    function(
        "g",
        params(&[("p", Type::Int)]),
        Type::Int,
        vec![],
        vec![block("entry", vec![], vec![], ret(Some("p")))],
    )
}

/// Every raising instruction of `raises` (`verify.rs`), last in a block that
/// defines its operands; `ret` alone ends the function.
fn raising_instructions() -> Vec<(&'static str, Vec<Instruction>)> {
    use BinaryOp::*;
    vec![
        (
            "unbox",
            vec![
                ci("a", 1),
                boxed("u", "a", union(&[Type::Int, Type::Float])),
                unboxed("r", "u", Type::Int),
            ],
        ),
        ("load.global", vec![load_global("r", "m")]),
        ("load.local", vec![load_local("r", "l", "x", None)]),
        (
            "dyn.truthy",
            vec![
                ci("a", 1),
                boxed("d", "a", Type::Dynamic),
                dyn_truthy("r", "d"),
            ],
        ),
        ("call", vec![ci("a", 1), call("r", "g", &["a"], Type::Int)]),
        (
            "dyn.call",
            vec![
                ci("a", 1),
                boxed("d", "a", Type::Dynamic),
                dyn_call("r", "d", &["d"], &[]),
            ],
        ),
        (
            "print",
            vec![ci("a", 1), boxed("d", "a", Type::Dynamic), print("d")],
        ),
        (
            "dyn.binop",
            vec![
                ci("a", 1),
                boxed("d", "a", Type::Dynamic),
                dyn_binop("r", OperatorCode::Add, "d", "d"),
            ],
        ),
        (
            "dyn.unop",
            vec![
                ci("a", 1),
                boxed("d", "a", Type::Dynamic),
                dyn_unop("r", OperatorCode::Neg, "d"),
            ],
        ),
        (
            "ishl",
            vec![ci("a", 1), ci("b", 2), bin("r", IShl, "a", "b")],
        ),
        (
            "ishr",
            vec![ci("a", 1), ci("b", 2), bin("r", IShr, "a", "b")],
        ),
        (
            "itrue_div",
            vec![ci("a", 1), ci("b", 2), bin("r", ITrueDiv, "a", "b")],
        ),
        (
            "ifloor_div",
            vec![ci("a", 1), ci("b", 2), bin("r", IFloorDiv, "a", "b")],
        ),
        (
            "imod",
            vec![ci("a", 1), ci("b", 2), bin("r", IMod, "a", "b")],
        ),
        (
            "fdiv",
            vec![cf("a", 1.0), cf("b", 2.0), bin("r", FDiv, "a", "b")],
        ),
        (
            "ffloor_div",
            vec![cf("a", 1.0), cf("b", 2.0), bin("r", FFloorDiv, "a", "b")],
        ),
        (
            "fmod",
            vec![cf("a", 1.0), cf("b", 2.0), bin("r", FMod, "a", "b")],
        ),
    ]
}

/// The three `raise` terminators of 4.12.
fn raising_terminators() -> Vec<(&'static str, Vec<Instruction>, Terminator)> {
    vec![
        ("raise", vec![], raise()),
        (
            "raise.type",
            vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
            raise_type("d", Some("d")),
        ),
        ("raise.undefined", vec![], raise_undefined("x")),
    ]
}

/// A module whose function `@f` holds `instrs` and the slots that `op` needs,
/// with an `err` block or without one.
fn raising_module(op: &str, instrs: Vec<Instruction>, with_err: bool) -> Module {
    let slots = if op == "load.local" {
        vec![decl("l")]
    } else {
        vec![]
    };
    let entry = block("entry", vec![], instrs, ret(None));
    let mut blocks = vec![entry];
    if with_err {
        blocks.push(err());
    }
    let mut functions = vec![function("f", vec![], Type::None, slots, blocks)];
    if op == "call" {
        functions.push(callee());
    }
    let slots = if op == "load.global" {
        vec![decl("m")]
    } else {
        vec![]
    };
    with_slots(slots, functions)
}

/// The eight listings of section 7 that the structures can build.
#[test]
fn listings_of_section_7() {
    run(vec![
        probe!(
            "listing_v1",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![bin("a", BinaryOp::IAdd, "b", "b"), ci("b", 1)],
                ret(Some("a"))
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/entry/0",
                "operand %b of iadd is used before its definition at @f/entry/1"
            )
        ),
        probe!(
            "listing_v2",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    cf("b", 2.5),
                    typed(bin("c", BinaryOp::IAdd, "a", "b"), Type::Int)
                ],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "iadd needs int for operand 2 and got float"
            )
        ),
        probe!(
            "listing_v4",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), ci("a", 2)],
                ret(Some("a"))
            )]),
            reject!(
                "V4",
                "unique labels",
                "@f/entry/1",
                "value %a is defined a second time in @f, after its definition at @f/entry/0"
            )
        ),
        probe!(
            "listing_v5",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block("b1", params(&[("x", Type::Float)]), vec![], ret(Some("x"))),
                    err()
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "argument 1 of the jump has type int and block b1 takes float"
            )
        ),
        probe!(
            "listing_v6",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1), boxed("ab", "a", Type::Dynamic), print("ab")],
                ret(Some("a"))
            )]),
            reject!(
                "V6",
                "error block",
                "@f/entry/2",
                "@f has a raising instruction, print and no err block"
            )
        ),
        probe!(
            "listing_v7",
            module_of(vec![simple(
                "g",
                Type::Int,
                vec![cs("s", "one")],
                ret(Some("s"))
            )]),
            reject!(
                "V7",
                "return and entry",
                "@g/entry/1",
                "ret returns str and @g returns int"
            )
        ),
        probe!(
            "listing_v9",
            with_slots(
                vec![decl("x")],
                vec![simple(
                    "f",
                    Type::None,
                    vec![
                        ci("a", 1),
                        boxed("ab", "a", Type::Dynamic),
                        store("y", "ab")
                    ],
                    ret(None)
                )]
            ),
            reject!(
                "V9",
                "slots",
                "@f/entry/2",
                "store.box names $y, which is not a slot declared before @f"
            )
        ),
        probe!(
            "listing_v10",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    ci("e", -1),
                    typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V10",
                "power with an int result",
                "@f/entry/2",
                "ipow returns int with the exponent %e = const.int -1; use union(int, float)"
            )
        ),
    ]);
}

#[test]
fn v1_definition_before_use() {
    run(vec![
        probe!(
            "v1_undefined_value",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![bin("a", BinaryOp::IAdd, "b", "b")],
                ret(Some("a"))
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/entry/0",
                "operand %b of iadd is not defined in @f"
            )
        ),
        probe!(
            "v1_instruction_reads_its_own_result",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![bin("a", BinaryOp::IAdd, "a", "a")],
                ret(Some("a"))
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/entry/0",
                "operand %a of iadd is used before its definition at @f/entry/0"
            )
        ),
        probe!(
            "v1_sibling_block_does_not_dominate_the_use",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        br("c", "b1", &[], "b2", &[])
                    ),
                    block("b1", vec![], vec![ci("x", 2)], jump("end", &[])),
                    block("b2", vec![], vec![ci("y", 3)], jump("end", &[])),
                    block("end", vec![], vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/end/0",
                "the returned value %x of ret is used before its definition at @f/b1/0"
            )
        ),
        probe!(
            "v1_loop_body_does_not_dominate_the_exit",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("head", &[])),
                    block(
                        "head",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "body", &[], "exit", &[])
                    ),
                    block("body", vec![], vec![ci("x", 2)], jump("head", &[])),
                    block("exit", vec![], vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/exit/0",
                "the returned value %x of ret is used before its definition at @f/body/0"
            )
        ),
        probe!(
            "v1_block_parameter_used_outside_its_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        br("c", "b1", &["a"], "b2", &[])
                    ),
                    block("b1", params(&[("x", Type::Int)]), vec![], jump("end", &[])),
                    block("b2", vec![], vec![], jump("end", &[])),
                    block("end", vec![], vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/end/0",
                "the returned value %x of ret is used before its definition at @f/b1"
            )
        ),
        probe!(
            "v1_br_condition_defined_in_a_sibling_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "b1", &[], "b2", &[])
                    ),
                    block("b1", vec![], vec![cb("d", false)], jump("end", &[])),
                    block("b2", vec![], vec![], jump("end", &[])),
                    block("end", vec![], vec![], br("d", "b1", &[], "b2", &[]))
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/end/0",
                "the condition %d of br is used before its definition at @f/b1/0"
            )
        ),
        probe!(
            "v1_value_of_another_function",
            module_of(vec![
                plain("g", Type::Int, vec![ci("b", 1)], ret(Some("b"))),
                simple(
                    "f",
                    Type::Int,
                    vec![bin("a", BinaryOp::IAdd, "b", "b")],
                    ret(Some("a"))
                )
            ]),
            reject!(
                "V1",
                "definition before use",
                "@f/entry/0",
                "operand %b of iadd is not defined in @f"
            )
        ),
        probe!(
            "v1_definition_of_an_unreachable_block_used_in_reachable_code",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![bin("a", BinaryOp::IAdd, "x", "x")],
                        ret(Some("a"))
                    ),
                    block("dead", vec![], vec![ci("x", 2)], ret(Some("x")))
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/entry/0",
                "operand %x of iadd is used before its definition at @f/dead/0"
            )
        ),
        // Section 7.1, last reading: an unreachable block is dominated by
        // every block, so a definition of any block is earlier there.
        probe!(
            "v1_unreachable_block_reads_a_definition_of_a_later_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], ret(Some("a"))),
                    block(
                        "dead",
                        vec![],
                        vec![bin("r", BinaryOp::IAdd, "x", "x")],
                        ret(Some("r"))
                    ),
                    block("later", vec![], vec![ci("x", 2)], ret(Some("x")))
                ]
            )]),
            accept!()
        ),
        // The same reading says "a definition in any block": the verifier
        // keeps the textual order inside the unreachable block itself.
        probe!(
            "observed_unreachable_block_reads_a_later_definition_of_its_own_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], ret(Some("a"))),
                    block(
                        "dead",
                        vec![],
                        vec![bin("r", BinaryOp::IAdd, "x", "x"), ci("x", 2)],
                        ret(Some("r"))
                    )
                ]
            )]),
            reject!(
                "V1",
                "definition before use",
                "@f/dead/0",
                "operand %x of iadd is used before its definition at @f/dead/1"
            )
        ),
        probe!(
            "v1_accepts_a_definition_that_dominates_a_loop_and_a_join",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        jump("head", &[])
                    ),
                    block("head", vec![], vec![], br("c", "body", &[], "exit", &[])),
                    block(
                        "body",
                        vec![],
                        vec![bin("r", BinaryOp::IAdd, "a", "a")],
                        jump("head", &[])
                    ),
                    block(
                        "exit",
                        vec![],
                        vec![bin("s", BinaryOp::IAdd, "a", "a")],
                        ret(Some("s"))
                    )
                ]
            )]),
            accept!()
        ),
        probe!(
            "v1_accepts_block_parameters_in_their_block_and_in_dominated_blocks",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block(
                        "b1",
                        params(&[("x", Type::Int)]),
                        vec![bin("r", BinaryOp::IAdd, "x", "x"), cb("c", true)],
                        br("c", "b2", &["r"], "b3", &[])
                    ),
                    block(
                        "b2",
                        params(&[("y", Type::Int)]),
                        vec![bin("t", BinaryOp::IAdd, "y", "x")],
                        jump("end", &["t"])
                    ),
                    block("b3", vec![], vec![], jump("end", &["x"])),
                    block("end", params(&[("z", Type::Int)]), vec![], ret(Some("z")))
                ]
            )]),
            accept!()
        ),
        probe!(
            "v1_accepts_a_function_parameter",
            module_of(vec![function(
                "f",
                params(&[("n", Type::Int)]),
                Type::Int,
                vec![],
                vec![block(
                    "entry",
                    vec![],
                    vec![bin("r", BinaryOp::IAdd, "n", "n")],
                    ret(Some("r"))
                )]
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn v2_operand_types() {
    run(vec![
        probe!(
            "v2_fadd_with_an_int_operand",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![ci("a", 1), cf("b", 2.0), bin("c", BinaryOp::FAdd, "a", "b")],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "fadd needs float for operand 1 and got int"
            )
        ),
        probe!(
            "v2_seq_with_an_int_operand",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![ci("a", 1), ci("b", 2), bin("c", BinaryOp::SEq, "a", "b")],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "seq needs str or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "v2_beq_with_an_int_operand",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![ci("a", 1), ci("b", 2), bin("c", BinaryOp::BEq, "a", "b")],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "beq needs bool for operand 1 and got int"
            )
        ),
        probe!(
            "v2_ineg_of_a_float",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![cf("a", 1.0), un("r", UnaryOp::INeg, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "ineg needs int for operand 1 and got float"
            )
        ),
        probe!(
            "v2_b2i_of_an_int",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), un("r", UnaryOp::B2I, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "b2i needs bool for operand 1 and got int"
            )
        ),
        probe!(
            "v2_i2f_of_a_float",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![cf("a", 1.0), un("r", UnaryOp::I2F, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "i2f needs int for operand 1 and got float"
            )
        ),
        probe!(
            "v2_fneg_of_an_int",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![ci("a", 1), un("r", UnaryOp::FNeg, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "fneg needs float for operand 1 and got int"
            )
        ),
        // AZ-0121: `fsqrt`, the square root of a `float` (4.7), has the row
        // of `fneg`: a `float` operand, a `float` result. It raises nothing:
        // a function without an `err` block holding one is admitted.
        probe!(
            "v2_fsqrt_of_a_float",
            module_of(vec![plain(
                "f",
                Type::Float,
                vec![cf("a", 4.0), un("r", UnaryOp::FSqrt, "a")],
                ret(Some("r"))
            )]),
            accept!()
        ),
        probe!(
            "v2_fsqrt_of_an_int",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![ci("a", 1), un("r", UnaryOp::FSqrt, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "fsqrt needs float for operand 1 and got int"
            )
        ),
        probe!(
            "v2_ishl_with_a_float_count",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), cf("b", 2.0), bin("r", BinaryOp::IShl, "a", "b")],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "ishl needs int for operand 2 and got float"
            )
        ),
        probe!(
            "v2_ipow_with_a_float_exponent",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    ci("a", 2),
                    cf("e", 2.0),
                    typed(
                        bin("r", BinaryOp::IPow, "a", "e"),
                        union(&[Type::Int, Type::Float])
                    )
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "ipow needs int for operand 2 and got float"
            )
        ),
        probe!(
            "v2_typed_operation_consumes_a_dynamic_value",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    bin("c", BinaryOp::IAdd, "d", "d")
                ],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "iadd needs int for operand 1 and got dynamic"
            )
        ),
        probe!(
            "v2_typed_operation_consumes_a_union_value",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    bin("c", BinaryOp::IAdd, "u", "u")
                ],
                ret(Some("c"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "iadd needs int for operand 1 and got union(int, float)"
            )
        ),
        probe!(
            "v2_slot_receives_a_scalar",
            with_slots(
                vec![decl("m")],
                vec![plain(
                    "f",
                    Type::Int,
                    vec![ci("a", 1), store("m", "a")],
                    ret(Some("a"))
                )]
            ),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "store.box stores %a of type int into $m and a slot receives a box"
            )
        ),
        probe!(
            "v2_box_into_a_union_without_the_operand_type",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    cf("f", 2.0),
                    boxed("u", "f", union(&[Type::Int, Type::Bool]))
                ],
                ret(Some("f"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "box of %f of type float into union(int, bool), which has no member float"
            )
        ),
        probe!(
            "v2_unbox_to_a_member_outside_the_union",
            module_of(vec![simple(
                "f",
                Type::Str,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    unboxed("r", "u", Type::Str)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "unbox of %u of type union(int, float) into str, which is not a member of the union"
            )
        ),
        probe!(
            "v2_unbox_of_a_dynamic_value_to_a_string",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    unboxed("r", "d", Type::Str)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/2",
                "unbox needs a union with the member str for operand 1 and got dynamic"
            )
        ),
        probe!(
            "v2_call_with_an_argument_of_another_type",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::Int,
                    vec![cf("f", 1.0), call("r", "g", &["f"], Type::Int)],
                    ret(Some("r"))
                )
            ]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "call needs int for argument 1 and got float"
            )
        ),
        probe!(
            "v2_call_with_too_few_arguments",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::Int,
                    vec![ci("a", 1), call("r", "g", &[], Type::Int)],
                    ret(Some("r"))
                )
            ]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "call passes 0 argument(s) and @g takes 1 parameter(s)"
            )
        ),
        probe!(
            "v2_call_with_a_written_result_of_another_type",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::Float,
                    vec![ci("a", 1), call("r", "g", &["a"], Type::Float)],
                    ret(Some("r"))
                )
            ]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "call declares the result type float and @g returns int"
            )
        ),
        probe!(
            "v2_call_of_an_unknown_function",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), call("r", "h", &[], Type::Int)],
                ret(Some("r"))
            )]),
            reject!(
                "V2",
                "operand types",
                "@f/entry/1",
                "call names @h, which is not a function of the module"
            )
        ),
        probe!(
            "v2_accepts_a_dynamic_value_stored_in_a_slot",
            with_slots(
                vec![decl("m")],
                vec![plain(
                    "f",
                    Type::Int,
                    vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("m", "d")],
                    ret(Some("a"))
                )]
            ),
            accept!()
        ),
        probe!(
            "v2_accepts_an_int_argument_for_a_union_parameter",
            module_of(vec![
                function(
                    "g",
                    params(&[("p", union(&[Type::Int, Type::Float]))]),
                    union(&[Type::Int, Type::Float]),
                    vec![],
                    vec![block("entry", vec![], vec![], ret(Some("p")))]
                ),
                simple(
                    "f",
                    Type::Int,
                    vec![
                        ci("a", 1),
                        call("r", "g", &["a"], union(&[Type::Int, Type::Float]))
                    ],
                    ret(Some("a"))
                )
            ]),
            accept!()
        ),
    ]);
}

/// The six comparisons of strings admit a box of a string on either operand
/// (AZ-0140): a `str` value, a `dynamic` (the box the producer asserts to be
/// a string box), and the four combinations, with the result `bool`; any
/// other type is refused on either operand, alone and beside a `str`.
#[test]
fn v2_the_comparisons_of_strings_admit_a_box_of_a_string_on_either_operand() {
    use BinaryOp::*;
    for (op, name) in [
        (SEq, "seq"),
        (SNe, "sne"),
        (SLt, "slt"),
        (SLe, "sle"),
        (SGt, "sgt"),
        (SGe, "sge"),
    ] {
        // Two `str` values (`s`, `t`), two boxes (`b`, `c`): the row keeps
        // its two `str` and admits a box on either operand, or on both.
        for (a, b) in [("s", "t"), ("s", "b"), ("b", "s"), ("b", "c")] {
            run(vec![probe!(
                format!("v2_{name}_accepts_{a}_{b}"),
                module_of(vec![plain(
                    "f",
                    Type::Bool,
                    vec![
                        cs("s", "a"),
                        cs("t", "b"),
                        boxed("b", "s", Type::Dynamic),
                        boxed("c", "t", Type::Dynamic),
                        bin("r", op, a, b),
                    ],
                    ret(Some("r"))
                )]),
                accept!()
            )]);
        }
        // Any other type, on either operand and beside a `str`, is refused.
        for (other, definition, ty) in [
            ("i", ci("i", 1), "int"),
            ("x", cf("x", 1.0), "float"),
            ("t", cb("t", true), "bool"),
            ("n", cn("n"), "none"),
        ] {
            for (operands, which) in [((other, "s"), 1), (("s", other), 2), ((other, other), 1)] {
                run(vec![probe!(
                    format!("v2_{name}_refuses_{ty}_{which}_{}", operands.1),
                    module_of(vec![plain(
                        "f",
                        Type::Bool,
                        vec![
                            cs("s", "a"),
                            definition.clone(),
                            bin("r", op, operands.0, operands.1),
                        ],
                        ret(Some("r"))
                    )]),
                    reject!(
                        "V2",
                        "operand types",
                        "@f/entry/2",
                        format!("{name} needs str or dynamic for operand {which} and got {ty}")
                    )
                )]);
            }
        }
    }
}

/// A `dynamic` operand of the six comparisons of strings is admitted only
/// when the string analysis of the function proves it a string box on every
/// edge (AZ-0140; `strings::string_plan`): the result of a concatenation and
/// a block parameter every edge into whose block passes a string box are
/// admitted; the box of an integer, a parameter of the function and a block
/// parameter with a mixed edge are refused, with the value, its definition
/// and the rule.
#[test]
fn v2_a_dynamic_operand_of_a_comparison_of_strings_must_be_a_string_box_on_every_edge() {
    use BinaryOp::*;
    let rule = "a dynamic operand of a comparison of strings must be a string box on every edge";
    for (op, name) in [
        (SEq, "seq"),
        (SNe, "sne"),
        (SLt, "slt"),
        (SLe, "sle"),
        (SGt, "sgt"),
        (SGe, "sge"),
    ] {
        // A concatenation result, and a block parameter every edge passes a
        // string box (two boxes, or a box and a `str` value the edge boxes).
        run(vec![
            probe!(
                format!("v2_{name}_accepts_a_concatenation_result"),
                module_of(vec![simple(
                    "f",
                    Type::Bool,
                    vec![
                        cs("s", "a"),
                        boxed("b", "s", Type::Dynamic),
                        dyn_binop("c", OperatorCode::Add, "b", "b"),
                        bin("r", op, "c", "s"),
                    ],
                    ret(Some("r"))
                )]),
                accept!()
            ),
            probe!(
                format!("v2_{name}_accepts_a_block_parameter_every_edge_proves"),
                module_of(vec![function(
                    "f",
                    vec![],
                    Type::Bool,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![cs("s", "a"), boxed("b", "s", Type::Dynamic), cb("c", true),],
                            br("c", "then", &[], "else", &[])
                        ),
                        block("then", vec![], vec![], jump("merge", &["b"])),
                        block("else", vec![], vec![], jump("merge", &["s"])),
                        block(
                            "merge",
                            params(&[("m", Type::Dynamic)]),
                            vec![bin("r", op, "m", "s")],
                            ret(Some("r"))
                        ),
                    ]
                )]),
                accept!()
            ),
            // The counterexample of VERIFY-27: the box of an integer.
            probe!(
                format!("v2_{name}_refuses_a_box_of_an_integer"),
                module_of(vec![simple(
                    "f",
                    Type::Bool,
                    vec![
                        ci("one", 1),
                        boxed("i", "one", Type::Dynamic),
                        cs("s", "a"),
                        bin("r", op, "i", "s"),
                    ],
                    ret(Some("r"))
                )]),
                reject!(
                    "V2",
                    "operand types",
                    "@f/entry/3",
                    format!(
                        "needs a string box for operand 1: i is dynamic, defined by `box` at @f/entry/1; {rule}"
                    )
                )
            ),
            // The same box on the right (VERIFY-37, Q5: the refusal of a
            // `dynamic` operand on the right was bound by no test): the gate
            // reads operand 2 as it reads operand 1.
            probe!(
                format!("v2_{name}_refuses_a_box_of_an_integer_on_the_right"),
                module_of(vec![simple(
                    "f",
                    Type::Bool,
                    vec![
                        ci("one", 1),
                        boxed("i", "one", Type::Dynamic),
                        cs("s", "a"),
                        bin("r", op, "s", "i"),
                    ],
                    ret(Some("r"))
                )]),
                reject!(
                    "V2",
                    "operand types",
                    "@f/entry/3",
                    format!(
                        "needs a string box for operand 2: i is dynamic, defined by `box` at @f/entry/1; {rule}"
                    )
                )
            ),
            // A parameter of the function: nothing in the function proves
            // what a caller passes.
            probe!(
                format!("v2_{name}_refuses_a_parameter_of_the_function"),
                module_of(vec![function(
                    "f",
                    params(&[("x", Type::Dynamic)]),
                    Type::Bool,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![cs("s", "a"), bin("r", op, "x", "s")],
                            ret(Some("r"))
                        ),
                        err(),
                    ]
                )]),
                reject!(
                    "V2",
                    "operand types",
                    "@f/entry/1",
                    format!("defined by a parameter of @f; {rule}")
                )
            ),
            // A block parameter with a mixed edge: one edge passes a string
            // box, the other the box of an integer.
            probe!(
                format!("v2_{name}_refuses_a_block_parameter_with_a_mixed_edge"),
                module_of(vec![function(
                    "f",
                    vec![],
                    Type::Bool,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![
                                cs("s", "a"),
                                boxed("b", "s", Type::Dynamic),
                                ci("one", 1),
                                boxed("i", "one", Type::Dynamic),
                                cb("c", true),
                            ],
                            br("c", "then", &[], "else", &[])
                        ),
                        block("then", vec![], vec![], jump("merge", &["b"])),
                        block("else", vec![], vec![], jump("merge", &["i"])),
                        block(
                            "merge",
                            params(&[("m", Type::Dynamic)]),
                            vec![bin("r", op, "m", "s")],
                            ret(Some("r"))
                        ),
                        err(),
                    ]
                )]),
                reject!(
                    "V2",
                    "operand types",
                    "@f/merge/0",
                    format!(
                        "defined by the parameter of block merge, which an edge from block else reaches with a \
                         value that is not a string box; {rule}"
                    )
                )
            ),
        ]);
    }
}

#[test]
fn v3_and_v8_cannot_fail_with_the_structures() {
    run(vec![
        // A `Block` keeps its terminator in a field that follows its
        // instructions: no instruction can follow a terminator.
        probe!(
            "v3_the_terminator_is_a_field_apart_from_the_instructions",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            accept!()
        ),
        // `Type` has no `error` and no `never`.
        probe!(
            "v8_no_type_of_the_structures_is_an_analysis_type",
            module_of(vec![plain(
                "f",
                Type::Dynamic,
                vec![cn("n")],
                ret(Some("n"))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn v4_unique_labels() {
    run(vec![
        probe!(
            "v4_block_label_declared_twice",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &[])),
                    block("b1", vec![], vec![], jump("end", &[])),
                    block("b1", vec![], vec![], ret(Some("a"))),
                    block("end", vec![], vec![], ret(Some("a")))
                ]
            )]),
            reject!(
                "V4",
                "unique labels",
                "@f/b1",
                "block label b1 is declared twice in @f"
            )
        ),
        probe!(
            "v4_function_declared_twice",
            module_of(vec![
                plain("f", Type::Int, vec![ci("a", 1)], ret(Some("a"))),
                plain("f", Type::Int, vec![ci("a", 2)], ret(Some("a")))
            ]),
            reject!(
                "V4",
                "unique labels",
                "@f",
                "function @f is declared twice in the module"
            )
        ),
        probe!(
            "v4_module_slot_declared_twice",
            with_slots(
                vec![decl("x"), decl("x")],
                vec![plain("f", Type::Int, vec![ci("a", 1)], ret(Some("a")))]
            ),
            reject!(
                "V4",
                "unique labels",
                "@$x",
                "slot $x is declared twice in the module"
            )
        ),
        probe!(
            "v4_function_parameter_defined_again_by_an_instruction",
            module_of(vec![function(
                "f",
                params(&[("n", Type::Int)]),
                Type::Int,
                vec![],
                vec![block("entry", vec![], vec![ci("n", 1)], ret(Some("n")))]
            )]),
            reject!(
                "V4",
                "unique labels",
                "@f/entry/0",
                "value %n is defined a second time in @f, after its definition at @f/entry"
            )
        ),
        probe!(
            "v4_block_parameter_defined_again_by_an_instruction",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block(
                        "b1",
                        params(&[("x", Type::Int)]),
                        vec![ci("x", 2)],
                        ret(Some("x"))
                    )
                ]
            )]),
            reject!(
                "V4",
                "unique labels",
                "@f/b1/0",
                "value %x is defined a second time in @f, after its definition at @f/b1"
            )
        ),
        probe!(
            "v4_accepts_one_value_name_in_each_of_two_functions",
            module_of(vec![
                plain("g", Type::Int, vec![ci("a", 1)], ret(Some("a"))),
                plain("f", Type::Int, vec![ci("a", 2)], ret(Some("a")))
            ]),
            accept!()
        ),
    ]);
}

#[test]
fn v5_valid_control_flow() {
    run(vec![
        probe!(
            "v5_jump_to_an_unknown_block",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                jump("nowhere", &[])
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the jump targets nowhere, which is not a block of @f"
            )
        ),
        probe!(
            "v5_jump_to_the_entry_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &[])),
                    block("b1", vec![], vec![], jump("entry", &[]))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/b1/0",
                "the jump targets entry, the entry block of @f"
            )
        ),
        probe!(
            "v5_jump_to_the_err_block",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                jump("err", &[])
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the jump targets the err block: only the implicit error edges go to err"
            )
        ),
        probe!(
            "v5_br_edge_to_the_err_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "err", &[], "b1", &[])
                    ),
                    block("b1", vec![], vec![ci("a", 1)], ret(Some("a"))),
                    err()
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the first edge of the br targets the err block: only the implicit error edges go to err"
            )
        ),
        probe!(
            "v5_br_with_two_edges_to_one_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "b1", &[], "b1", &[])
                    ),
                    block("b1", vec![], vec![ci("a", 1)], ret(Some("a")))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the two edges of the br go to the same block b1"
            )
        ),
        probe!(
            "v5_edge_with_too_few_arguments",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &[])),
                    block("b1", params(&[("x", Type::Int)]), vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the jump passes 0 argument(s) and block b1 takes 1 parameter(s)"
            )
        ),
        probe!(
            "v5_edge_with_too_many_arguments",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a", "a"])),
                    block("b1", vec![], vec![], ret(Some("a")))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/1",
                "the jump passes 2 argument(s) and block b1 takes 0 parameter(s)"
            )
        ),
        probe!(
            "v5_dynamic_argument_for_an_int_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                        jump("b1", &["d"])
                    ),
                    block("b1", params(&[("x", Type::Int)]), vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/2",
                "argument 1 of the jump has type dynamic and block b1 takes int"
            )
        ),
        probe!(
            "v5_union_argument_for_a_member_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![
                            ci("a", 1),
                            boxed("u", "a", union(&[Type::Int, Type::Float]))
                        ],
                        jump("b1", &["u"])
                    ),
                    block("b1", params(&[("x", Type::Int)]), vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "V5",
                "valid control flow",
                "@f/entry/2",
                "argument 1 of the jump has type union(int, float) and block b1 takes int"
            )
        ),
        probe!(
            "v5_accepts_an_int_argument_for_a_union_parameter",
            module_of(vec![function(
                "f",
                vec![],
                union(&[Type::Int, Type::Float]),
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block(
                        "b1",
                        params(&[("x", union(&[Type::Int, Type::Float]))]),
                        vec![],
                        ret(Some("x"))
                    )
                ]
            )]),
            accept!()
        ),
        probe!(
            "v5_accepts_an_int_argument_for_a_dynamic_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Dynamic,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        br("c", "b1", &["a"], "b2", &[])
                    ),
                    block(
                        "b1",
                        params(&[("x", Type::Dynamic)]),
                        vec![],
                        ret(Some("x"))
                    ),
                    block("b2", vec![], vec![], jump("b1", &["a"]))
                ]
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn v6_error_block() {
    let mut probes = vec![
        probe!(
            "v6_dyn_truthy_counts_as_a_raising_instruction",
            module_of(vec![plain(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_truthy("r", "d")
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V6",
                "error block",
                "@f/entry/2",
                "@f has a raising instruction, dyn.truthy and no err block"
            )
        ),
        probe!(
            "v6_err_block_with_a_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic), print("d")],
                        ret(Some("a"))
                    ),
                    block(
                        "err",
                        params(&[("x", Type::Int)]),
                        vec![],
                        Terminator::RetErr
                    )
                ]
            )]),
            reject!(
                "V6",
                "error block",
                "@f/err",
                "the err block of @f declares 1 parameter(s) and must hold only ret_err"
            )
        ),
        probe!(
            "v6_err_block_with_an_instruction",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic), print("d")],
                        ret(Some("a"))
                    ),
                    block("err", vec![], vec![ci("x", 0)], Terminator::RetErr)
                ]
            )]),
            reject!(
                "V6",
                "error block",
                "@f/err",
                "the err block of @f holds const.int and must hold only ret_err"
            )
        ),
        probe!(
            "v6_err_block_with_another_terminator",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic), print("d")],
                        ret(Some("a"))
                    ),
                    block("err", vec![], vec![], ret(None))
                ]
            )]),
            reject!(
                "V6",
                "error block",
                "@f/err",
                "the err block of @f ends with ret and must hold only ret_err"
            )
        ),
    ];
    for (op, instrs) in raising_instructions() {
        let index = instrs.len() - 1;
        probes.push(probe!(
            format!("v6_{op}_without_an_err_block"),
            raising_module(op, instrs.clone(), false),
            reject!(
                "V6",
                "error block",
                format!("@f/entry/{index}"),
                format!("@f has a raising instruction, {op} and no err block")
            )
        ));
        probes.push(probe!(
            format!("v6_{op}_with_an_err_block"),
            raising_module(op, instrs, true),
            accept!()
        ));
    }
    for (name, instrs, term) in raising_terminators() {
        let index = instrs.len();
        probes.push(probe!(
            format!("v6_{name}_without_an_err_block"),
            module_of(vec![plain("f", Type::None, instrs, term)]),
            reject!(
                "V6",
                "error block",
                format!("@f/entry/{index}"),
                "@f has a raise terminator and no err block"
            )
        ));
    }
    // Every operation outside `raises`, in a function without an `err`
    // block: the verifier must accept each one.
    use BinaryOp::*;
    let quiet = vec![
        ci("a", 1),
        cf("b", 2.0),
        cb("c", true),
        cs("s", "one"),
        cn("n"),
        boxed("u", "a", Type::Dynamic),
        kind_test("k", "u", Kind::Int),
        truthy("t", "a"),
        bin("x1", IAdd, "a", "a"),
        bin("x2", ISub, "a", "a"),
        bin("x3", IMul, "a", "a"),
        un("x4", UnaryOp::INeg, "a"),
        un("x5", UnaryOp::BNot, "a"),
        bin("x6", BAnd, "a", "a"),
        bin("x7", BOr, "a", "a"),
        bin("x8", BXor, "a", "a"),
        typed(bin("x9", IPow, "a", "a"), Type::Int),
        typed(bin("x10", IPow, "a", "a"), union(&[Type::Int, Type::Float])),
        un("x11", UnaryOp::I2F, "a"),
        un("x12", UnaryOp::B2I, "c"),
        bin("x13", BEq, "c", "c"),
        bin("x14", BNe, "c", "c"),
        bin("x15", BAnd, "c", "c"),
        bin("x16", FAdd, "b", "b"),
        bin("x17", FSub, "b", "b"),
        bin("x18", FMul, "b", "b"),
        bin("x19", FPow, "b", "b"),
        un("x20", UnaryOp::FNeg, "b"),
        bin("x21", IEq, "a", "a"),
        bin("x22", INe, "a", "a"),
        bin("x23", ILt, "a", "a"),
        bin("x24", ILe, "a", "a"),
        bin("x25", IGt, "a", "a"),
        bin("x26", IGe, "a", "a"),
        bin("x27", FEq, "b", "b"),
        bin("x28", FNe, "b", "b"),
        bin("x29", FLt, "b", "b"),
        bin("x30", FLe, "b", "b"),
        bin("x31", FGt, "b", "b"),
        bin("x32", FGe, "b", "b"),
        bin("x33", SEq, "s", "s"),
        bin("x34", SNe, "s", "s"),
        bin("x35", SLt, "s", "s"),
        bin("x36", SLe, "s", "s"),
        bin("x37", SGt, "s", "s"),
        bin("x38", SGe, "s", "s"),
    ];
    probes.push(probe!(
        "v6_no_operation_outside_the_raises_column_needs_an_err_block",
        with_slots(
            vec![decl("m")],
            vec![plain("f", Type::Bool, quiet, ret(Some("x38")))]
        ),
        accept!()
    ));
    run(probes);
}

#[test]
fn v7_return_and_entry() {
    run(vec![
        probe!(
            "v7_ret_without_a_value_in_a_function_with_a_result",
            module_of(vec![plain("f", Type::Int, vec![], ret(None))]),
            reject!(
                "V7",
                "return and entry",
                "@f/entry/0",
                "ret returns no value and @f returns int"
            )
        ),
        probe!(
            "v7_ret_with_a_value_in_a_function_that_returns_none",
            module_of(vec![plain(
                "f",
                Type::None,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            reject!(
                "V7",
                "return and entry",
                "@f/entry/1",
                "ret returns a value in @f, which returns none"
            )
        ),
        probe!(
            "v7_entry_block_declares_its_own_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block(
                    "entry",
                    params(&[("x", Type::Int)]),
                    vec![],
                    ret(Some("x"))
                )]
            )]),
            reject!(
                "V7",
                "return and entry",
                "@f/entry",
                "the entry block of @f declares 1 parameter(s): the parameters of a function are declared on the function"
            )
        ),
        probe!(
            "v7_dynamic_value_returned_as_int",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                ret(Some("d"))
            )]),
            reject!(
                "V7",
                "return and entry",
                "@f/entry/2",
                "ret returns dynamic and @f returns int"
            )
        ),
        probe!(
            "v7_union_value_returned_as_one_member",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float]))
                ],
                ret(Some("u"))
            )]),
            reject!(
                "V7",
                "return and entry",
                "@f/entry/2",
                "ret returns union(int, float) and @f returns int"
            )
        ),
        probe!(
            "v7_accepts_an_int_returned_as_a_union",
            module_of(vec![plain(
                "f",
                union(&[Type::Int, Type::Float]),
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            accept!()
        ),
        probe!(
            "v7_accepts_an_int_returned_as_dynamic",
            module_of(vec![plain(
                "f",
                Type::Dynamic,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            accept!()
        ),
        probe!(
            "v7_accepts_the_parameters_of_the_function_in_entry",
            module_of(vec![function(
                "f",
                params(&[("n", Type::Int)]),
                Type::Int,
                vec![],
                vec![block("entry", vec![], vec![], ret(Some("n")))]
            )]),
            accept!()
        ),
        probe!(
            "v7_accepts_ret_alone_in_a_function_that_returns_none",
            module_of(vec![plain("f", Type::None, vec![], ret(None))]),
            accept!()
        ),
        probe!(
            "v7_accepts_none_returned_as_dynamic",
            module_of(vec![plain(
                "f",
                Type::Dynamic,
                vec![cn("n")],
                ret(Some("n"))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn v9_slots() {
    run(vec![
        probe!(
            "v9_store_to_a_slot_of_another_function",
            module_of(vec![
                local(
                    "g",
                    Type::Dynamic,
                    vec![decl("x")],
                    vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("x", "d")],
                    ret(Some("d"))
                ),
                local(
                    "f",
                    Type::Dynamic,
                    vec![],
                    vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("x", "d")],
                    ret(Some("d"))
                )
            ]),
            reject!(
                "V9",
                "slots",
                "@f/entry/2",
                "store.box names $x, which is a slot of @g and not a slot declared before @f"
            )
        ),
        probe!(
            "v9_load_global_of_an_undeclared_slot",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![load_global("r", "m")],
                ret(Some("r"))
            )]),
            reject!(
                "V9",
                "slots",
                "@f/entry/0",
                "load.global names $m, which is not a module-level slot"
            )
        ),
        probe!(
            "v9_load_global_of_a_function_local_slot",
            module_of(vec![local(
                "f",
                Type::Dynamic,
                vec![decl("l")],
                vec![load_global("r", "l")],
                ret(Some("r"))
            )]),
            reject!(
                "V9",
                "slots",
                "@f/entry/0",
                "load.global names $l, which is not a module-level slot"
            )
        ),
        probe!(
            "v9_load_local_of_an_undeclared_slot",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![load_local("r", "l", "x", None)],
                ret(Some("r"))
            )]),
            reject!(
                "V9",
                "slots",
                "@f/entry/0",
                "load.local names $l, which is not a slot of @f"
            )
        ),
        probe!(
            "v9_load_local_of_a_module_level_slot",
            with_slots(
                vec![decl("m")],
                vec![simple(
                    "f",
                    Type::Dynamic,
                    vec![load_local("r", "m", "m", None)],
                    ret(Some("r"))
                )]
            ),
            reject!(
                "V9",
                "slots",
                "@f/entry/0",
                "load.local names $m, which is not a slot of @f"
            )
        ),
        probe!(
            "v9_load_local_with_an_undeclared_module_slot",
            module_of(vec![local(
                "f",
                Type::Dynamic,
                vec![decl("l")],
                vec![load_local("r", "l", "x", Some("m"))],
                ret(Some("r"))
            )]),
            reject!(
                "V9",
                "slots",
                "@f/entry/0",
                "load.local names $m, which is not a module-level slot"
            )
        ),
        probe!(
            "v9_accepts_the_store_and_the_loads_of_declared_slots",
            with_slots(
                vec![decl("m")],
                vec![local(
                    "f",
                    Type::Dynamic,
                    vec![decl("l")],
                    vec![
                        ci("a", 1),
                        boxed("d", "a", Type::Dynamic),
                        store("l", "d"),
                        store("m", "d"),
                        load_global("g", "m"),
                        load_local("x", "l", "x", None),
                        load_local("y", "l", "x", Some("m"))
                    ],
                    ret(Some("g"))
                )]
            ),
            accept!()
        ),
        probe!(
            "v9_accepts_a_module_level_slot_used_in_two_functions",
            with_slots(
                vec![decl("m")],
                vec![
                    plain(
                        "g",
                        Type::Int,
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("m", "d")],
                        ret(Some("a"))
                    ),
                    plain(
                        "f",
                        Type::Int,
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("m", "d")],
                        ret(Some("a"))
                    )
                ]
            ),
            accept!()
        ),
    ]);
}

#[test]
fn v10_power_with_an_int_result() {
    run(vec![
        probe!(
            "v10_exponent_that_is_not_a_constant",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    bin("e", BinaryOp::IAdd, "a", "a"),
                    typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "V10",
                "power with an int result",
                "@f/entry/2",
                "ipow returns int with the exponent %e is not a constant int; use union(int, float)"
            )
        ),
        probe!(
            "v10_exponent_that_is_a_block_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 2)], jump("b1", &["a"])),
                    block(
                        "b1",
                        params(&[("e", Type::Int)]),
                        vec![typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int)],
                        ret(Some("r"))
                    )
                ]
            )]),
            reject!(
                "V10",
                "power with an int result",
                "@f/b1/0",
                "ipow returns int with the exponent %e is not a constant int; use union(int, float)"
            )
        ),
        probe!(
            "v10_exponent_that_is_a_function_parameter",
            module_of(vec![function(
                "f",
                params(&[("e", Type::Int)]),
                Type::Int,
                vec![],
                vec![block(
                    "entry",
                    vec![],
                    vec![
                        ci("a", 2),
                        typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int)
                    ],
                    ret(Some("r"))
                )]
            )]),
            reject!(
                "V10",
                "power with an int result",
                "@f/entry/1",
                "ipow returns int with the exponent %e is not a constant int; use union(int, float)"
            )
        ),
        probe!(
            "v10_exponent_defined_after_the_power",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int),
                    ci("e", 2)
                ],
                ret(Some("r"))
            )]),
            reject!("V1", "definition before use", "@f/entry/1")
        ),
        probe!(
            "v10_accepts_a_constant_exponent_of_zero_and_more",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    ci("e0", 0),
                    ci("e3", 3),
                    typed(bin("r1", BinaryOp::IPow, "a", "e0"), Type::Int),
                    typed(bin("r2", BinaryOp::IPow, "r1", "e3"), Type::Int)
                ],
                ret(Some("r2"))
            )]),
            accept!()
        ),
        probe!(
            "v10_accepts_a_constant_exponent_defined_in_a_dominating_block",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 2), ci("e", 2)],
                        jump("b1", &[])
                    ),
                    block(
                        "b1",
                        vec![],
                        vec![typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Int)],
                        ret(Some("r"))
                    )
                ]
            )]),
            accept!()
        ),
        probe!(
            "v10_accepts_a_union_result_with_a_negative_exponent",
            module_of(vec![plain(
                "f",
                union(&[Type::Int, Type::Float]),
                vec![
                    ci("a", 2),
                    ci("e", -1),
                    typed(
                        bin("r", BinaryOp::IPow, "a", "e"),
                        union(&[Type::Int, Type::Float])
                    )
                ],
                ret(Some("r"))
            )]),
            accept!()
        ),
        probe!(
            "v10_accepts_a_union_result_with_a_computed_exponent",
            module_of(vec![plain(
                "f",
                union(&[Type::Int, Type::Float]),
                vec![
                    ci("a", 2),
                    bin("e", BinaryOp::IAdd, "a", "a"),
                    typed(
                        bin("r", BinaryOp::IPow, "a", "e"),
                        union(&[Type::Int, Type::Float])
                    )
                ],
                ret(Some("r"))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn r1_written_result_type() {
    run(vec![
        probe!(
            "r1_box_without_a_written_result_type",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    ins(Some("d"), None, Op::Box { operand: v("a") }),
                    unboxed("r", "d", Type::Int)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "box writes no result type; its row requires one after ->"
            )
        ),
        probe!(
            "r1_unbox_without_a_written_result_type",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    ins(Some("r"), None, Op::Unbox { operand: v("u") })
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "unbox writes no result type; its row requires one after ->"
            )
        ),
        probe!(
            "r1_ipow_without_a_written_result_type",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 2), ci("e", 2), bin("r", BinaryOp::IPow, "a", "e")],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "ipow writes no result type; its rows give int or union(int, float)"
            )
        ),
        probe!(
            "r1_call_without_a_written_result_type",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::Int,
                    vec![
                        ci("a", 1),
                        ins(
                            Some("r"),
                            None,
                            Op::Call {
                                callee: FnName::from("g"),
                                args: vec![v("a")],
                                catch: None,
                            }
                        )
                    ],
                    ret(Some("a"))
                )
            ]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "call writes no result type; its row requires one after ->"
            )
        ),
        probe!(
            "r1_const_int_with_another_written_result_type",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![ins(Some("a"), Some(Type::Float), Op::ConstInt(1))],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/0",
                "const.int writes the result type float and its row gives int"
            )
        ),
        probe!(
            "r1_iadd_with_a_written_float",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    ci("a", 1),
                    typed(bin("x", BinaryOp::IAdd, "a", "a"), Type::Float)
                ],
                ret(Some("x"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "iadd writes the result type float and its row gives int"
            )
        ),
        probe!(
            "r1_instruction_without_a_result_value",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    ins(
                        None,
                        None,
                        Op::Binary {
                            op: BinaryOp::IAdd,
                            lhs: v("a"),
                            rhs: v("a")
                        }
                    )
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "iadd defines no value and its row has one"
            )
        ),
        probe!(
            "r1_store_box_that_defines_a_value",
            with_slots(
                vec![decl("m")],
                vec![plain(
                    "f",
                    Type::Int,
                    vec![
                        ci("a", 1),
                        boxed("d", "a", Type::Dynamic),
                        ins(
                            Some("r"),
                            None,
                            Op::StoreBox {
                                slot: s("m"),
                                operand: v("d")
                            }
                        )
                    ],
                    ret(Some("a"))
                )]
            ),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "store.box defines %r and its row has no result"
            )
        ),
        probe!(
            "r1_store_box_with_a_written_result_type",
            with_slots(
                vec![decl("m")],
                vec![plain(
                    "f",
                    Type::Int,
                    vec![
                        ci("a", 1),
                        boxed("d", "a", Type::Dynamic),
                        ins(
                            None,
                            Some(Type::Dynamic),
                            Op::StoreBox {
                                slot: s("m"),
                                operand: v("d")
                            }
                        )
                    ],
                    ret(Some("a"))
                )]
            ),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "store.box writes the result type dynamic and its row has no result"
            )
        ),
        probe!(
            "r1_print_with_a_written_result_type",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    ins(None, Some(Type::None), Op::Print { operand: v("d") })
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "print writes the result type none and its row has no result"
            )
        ),
        probe!(
            "r1_ipow_with_a_float_result",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    ci("a", 2),
                    ci("e", 2),
                    typed(bin("r", BinaryOp::IPow, "a", "e"), Type::Float)
                ],
                ret(Some("r"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "ipow writes the result type float; its rows give int or union(int, float)"
            )
        ),
        probe!(
            "r1_band_on_int_with_a_written_bool",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    typed(bin("o", BinaryOp::BAnd, "a", "a"), Type::Bool)
                ],
                ret(Some("o"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "band writes the result type bool and takes int operands"
            )
        ),
        probe!(
            "r1_kind_test_with_a_written_int",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    ins(
                        Some("k"),
                        Some(Type::Int),
                        Op::KindTest {
                            operand: v("d"),
                            kind: Kind::Int
                        }
                    )
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "kind.test writes the result type int and its row gives bool"
            )
        ),
        probe!(
            "r1_truthy_with_a_written_int",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    ins(Some("t"), Some(Type::Int), Op::Truthy { operand: v("a") })
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/1",
                "truthy writes the result type int and its row gives bool"
            )
        ),
        probe!(
            "r1_dyn_call_with_a_written_int",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    ins(
                        Some("r"),
                        Some(Type::Int),
                        Op::DynCall {
                            callee: v("d"),
                            args: vec![],
                            kwargs: vec![]
                        }
                    )
                ],
                ret(Some("r"))
            )]),
            reject!(
                "R1",
                "written result type",
                "@f/entry/2",
                "dyn.call writes the result type int and its row gives dynamic"
            )
        ),
        probe!(
            "r1_accepts_a_written_result_type_equal_to_its_row",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ins(Some("a"), Some(Type::Int), Op::ConstInt(1)),
                    typed(bin("x", BinaryOp::IAdd, "a", "a"), Type::Int)
                ],
                ret(Some("x"))
            )]),
            accept!()
        ),
        probe!(
            "r1_accepts_band_bor_and_bxor_without_and_with_their_result_type",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    cb("c", true),
                    bin("o1", BinaryOp::BAnd, "a", "a"),
                    typed(bin("o2", BinaryOp::BOr, "a", "a"), Type::Int),
                    bin("o3", BinaryOp::BXor, "c", "c"),
                    typed(bin("o4", BinaryOp::BAnd, "c", "c"), Type::Bool)
                ],
                ret(Some("o1"))
            )]),
            accept!()
        ),
        // Row 4.2: `box %a -> T` has T = `dynamic` or a `union(...)` that
        // contains the type of the operand (line 104). The verifier accepts
        // every other written type.
        probe!(
            "finding_f1_box_with_the_written_result_type_int",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1), boxed("d", "a", Type::Int)],
                ret(Some("d"))
            )]),
            Expect::Rejects {
                id: "R1",
                name: "written result type",
                at: "@f/entry/1".to_owned(),
                has: None
            }
        ),
        probe!(
            "finding_f1_box_with_the_written_result_type_function",
            module_of(vec![plain(
                "f",
                Type::Function,
                vec![ci("a", 1), boxed("d", "a", Type::Function)],
                ret(Some("d"))
            )]),
            Expect::Rejects {
                id: "R1",
                name: "written result type",
                at: "@f/entry/1".to_owned(),
                has: None
            }
        ),
    ]);
}

#[test]
fn r2_union_members() {
    run(vec![
        probe!(
            "r2_union_without_a_member",
            module_of(vec![function(
                "f",
                params(&[("p", union(&[]))]),
                Type::None,
                vec![],
                vec![block("entry", vec![], vec![], ret(None))]
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry",
                "union() has no member; a union has one to four members"
            )
        ),
        probe!(
            "r2_union_with_five_members",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed(
                        "u",
                        "a",
                        union(&[Type::Int, Type::Float, Type::Bool, Type::Str, Type::None])
                    )
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry/1",
                "has 5 members; a union has at most four"
            )
        ),
        probe!(
            "r2_union_with_a_repeated_member",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), boxed("u", "a", union(&[Type::Int, Type::Int]))],
                ret(Some("a"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry/1",
                "union(int, int) repeats the member int"
            )
        ),
        probe!(
            "r2_union_out_of_the_table_order",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    cf("b", 1.0),
                    boxed("u", "b", union(&[Type::Float, Type::Int]))
                ],
                ret(Some("b"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry/1",
                "union(float, int) is not in the table order of T1: int comes before float"
            )
        ),
        probe!(
            "r2_union_with_dynamic_as_a_member",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Dynamic]))
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry/1",
                "has dynamic as member 2"
            )
        ),
        probe!(
            "r2_union_with_a_union_as_a_member",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, union(&[Type::Float])]))
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry/1",
                "has a union as member 2; a union never contains a union"
            )
        ),
        probe!(
            "r2_function_parameter",
            module_of(vec![function(
                "f",
                params(&[("p", union(&[Type::Int, Type::Int]))]),
                Type::None,
                vec![],
                vec![block("entry", vec![], vec![], ret(None))]
            )]),
            reject!(
                "R2",
                "union members",
                "@f/entry",
                "union(int, int) repeats the member int"
            )
        ),
        probe!(
            "r2_function_result",
            module_of(vec![plain(
                "f",
                union(&[Type::Float, Type::Int]),
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            reject!(
                "R2",
                "union members",
                "@f",
                "union(float, int) is not in the table order of T1: int comes before float"
            )
        ),
        probe!(
            "r2_block_parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block(
                        "b1",
                        params(&[("x", union(&[Type::Int, Type::Int]))]),
                        vec![],
                        ret(Some("a"))
                    )
                ]
            )]),
            reject!(
                "R2",
                "union members",
                "@f/b1",
                "union(int, int) repeats the member int"
            )
        ),
        probe!(
            "r2_accepts_unions_of_one_to_four_members_in_the_table_order",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    cf("b", 2.0),
                    cb("c", true),
                    cs("s", "one"),
                    cn("n"),
                    boxed("u1", "a", union(&[Type::Int])),
                    boxed("u2", "a", union(&[Type::Int, Type::Float])),
                    boxed("u3", "b", union(&[Type::Int, Type::Float, Type::Bool])),
                    boxed(
                        "u4",
                        "s",
                        union(&[Type::Int, Type::Float, Type::Bool, Type::Str])
                    ),
                    boxed("u5", "n", union(&[Type::None, Type::Function]))
                ],
                ret(Some("a"))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn r3_source_location() {
    run(vec![
        probe!(
            "r3_instruction_with_line_zero",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![i(Some("a"), None, Op::ConstInt(1), 0, 1)],
                ret(Some("a"))
            )]),
            reject!(
                "R3",
                "source location",
                "@f/entry/0",
                "the location @0:1 has a line below 1"
            )
        ),
        probe!(
            "r3_instruction_with_column_zero",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![i(Some("a"), None, Op::ConstInt(1), 1, 0)],
                ret(Some("a"))
            )]),
            reject!(
                "R3",
                "source location",
                "@f/entry/0",
                "the location @1:0 has a column below 1"
            )
        ),
        probe!(
            "r3_function_with_line_zero",
            module_of(vec![function_at(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block("entry", vec![], vec![ci("a", 1)], ret(Some("a")))],
                Some(at(0, 1))
            )]),
            reject!(
                "R3",
                "source location",
                "@f",
                "the location @0:1 has a line below 1"
            )
        ),
        probe!(
            "r3_terminator_with_column_zero",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1)],
                        jump_at("end", &["a"], at(1, 0))
                    ),
                    block("end", params(&[("x", Type::Int)]), vec![], ret(Some("x")))
                ]
            )]),
            reject!(
                "R3",
                "source location",
                "@f/entry/1",
                "the location @1:0 has a column below 1"
            )
        ),
        probe!(
            "r3_ret_with_column_zero",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block(
                    "entry",
                    vec![],
                    vec![ci("a", 1)],
                    ret_at(Some("a"), at(1, 0))
                )]
            )]),
            reject!(
                "R3",
                "source location",
                "@f/entry/1",
                "the location @1:0 has a column below 1"
            )
        ),
        probe!(
            "r3_raise_with_line_zero",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![],
                vec![block("entry", vec![], vec![], raise_at(at(0, 1))), err()]
            )]),
            reject!(
                "R3",
                "source location",
                "@f/entry/0",
                "the location @0:1 has a line below 1"
            )
        ),
        probe!(
            "r3_accepts_locations_from_one",
            module_of(vec![function_at(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block(
                    "entry",
                    vec![],
                    vec![i(Some("a"), None, Op::ConstInt(1), 1, 1)],
                    ret_at(Some("a"), at(u32::MAX, u32::MAX))
                )],
                Some(at(1, 1))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn r4_slot_declarations() {
    run(vec![
        probe!(
            "r4_slot_declared_twice_in_a_function",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![decl("x"), decl("x")],
                vec![block("entry", vec![], vec![], ret(None))]
            )]),
            reject!(
                "R4",
                "slot declarations",
                "@$x",
                "slot $x is declared twice in @f"
            )
        ),
        probe!(
            "r4_local_slot_with_the_name_of_a_module_level_slot",
            with_slots(
                vec![decl("x")],
                vec![function(
                    "f",
                    vec![],
                    Type::None,
                    vec![decl("x")],
                    vec![block("entry", vec![], vec![], ret(None))]
                )]
            ),
            reject!(
                "R4",
                "slot declarations",
                "@$x",
                "slot $x is declared in @f and at the module level"
            )
        ),
        probe!(
            "r4_accepts_a_local_slot_named_otherwise_than_the_module_slots",
            with_slots(
                vec![decl("m")],
                vec![function(
                    "f",
                    vec![],
                    Type::None,
                    vec![decl("x")],
                    vec![block("entry", vec![], vec![], ret(None))]
                )]
            ),
            accept!()
        ),
        // Section 3, line 76: a slot name is unique in a module, module-level
        // and function-local slots together. The verifier accepts one name
        // declared in two functions.
        probe!(
            "finding_f2_one_local_slot_name_declared_in_two_functions",
            with_slots(
                vec![],
                vec![
                    function(
                        "g",
                        vec![],
                        Type::Dynamic,
                        vec![decl("x")],
                        vec![block(
                            "entry",
                            vec![],
                            vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("x", "d")],
                            ret(Some("d"))
                        )]
                    ),
                    function(
                        "f",
                        vec![],
                        Type::Dynamic,
                        vec![decl("x")],
                        vec![block(
                            "entry",
                            vec![],
                            vec![ci("a", 1), boxed("d", "a", Type::Dynamic), store("x", "d")],
                            ret(Some("d"))
                        )]
                    )
                ]
            ),
            Expect::Rejects {
                id: "R4",
                name: "slot declarations",
                at: "@$x".to_owned(),
                has: None
            }
        ),
    ]);
}

#[test]
fn r5_operand_kinds() {
    run(vec![
        probe!(
            "r5_box_of_a_dynamic_value",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    boxed("e", "d", Type::Dynamic)
                ],
                ret(Some("e"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "box takes int, float, bool, str or none for operand 1 and got dynamic"
            )
        ),
        probe!(
            "r5_box_of_a_union_value",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    boxed("e", "u", Type::Dynamic)
                ],
                ret(Some("e"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "box takes int, float, bool, str or none for operand 1 and got union(int, float)"
            )
        ),
        probe!(
            "r5_truthy_of_a_dynamic_value",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![ci("a", 1), boxed("d", "a", Type::Dynamic), truthy("t", "d")],
                ret(Some("t"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "truthy takes bool, int, float, str or none for operand 1 and got dynamic"
            )
        ),
        probe!(
            "r5_band_of_an_int_and_a_bool",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    cb("c", true),
                    bin("o", BinaryOp::BAnd, "a", "c")
                ],
                ret(Some("a"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "band takes two int or two bool and got int for operand 1 and bool for operand 2"
            )
        ),
        probe!(
            "r5_dyn_truthy_of_an_int",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![ci("a", 1), dyn_truthy("t", "a")],
                ret(Some("t"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "dyn.truthy takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_kind_test_of_an_int",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![ci("a", 1), kind_test("k", "a", Kind::Int)],
                ret(Some("k"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "kind.test takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_print_of_an_int",
            module_of(vec![simple(
                "f",
                Type::None,
                vec![ci("a", 1), print("a")],
                ret(None)
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "print takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_dyn_call_with_an_int_callee",
            module_of(vec![simple(
                "f",
                Type::None,
                vec![ci("a", 1), dyn_call("r", "a", &[], &[])],
                ret(None)
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "dyn.call takes a box, union(...) or dynamic for the callee and got int"
            )
        ),
        probe!(
            "r5_dyn_call_with_an_int_argument",
            module_of(vec![simple(
                "f",
                Type::None,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_call("r", "d", &["a"], &[])
                ],
                ret(None)
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "dyn.call takes a box, union(...) or dynamic for argument 1 and got int"
            )
        ),
        probe!(
            "r5_dyn_call_with_an_int_keyword_argument",
            module_of(vec![simple(
                "f",
                Type::None,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_call("r", "d", &[], &[("k", "a")])
                ],
                ret(None)
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "dyn.call takes a box, union(...) or dynamic for a keyword argument and got int"
            )
        ),
        probe!(
            "r5_dyn_binop_with_an_int_operand",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_binop("r", OperatorCode::Add, "a", "d")
                ],
                ret(Some("r"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "dyn.binop takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_dyn_unop_with_an_int_operand",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![ci("a", 1), dyn_unop("r", OperatorCode::Neg, "a")],
                ret(Some("r"))
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "dyn.unop takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_raise_type_with_an_int_operand",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                        raise_type("a", Some("d"))
                    ),
                    err()
                ]
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/2",
                "raise.type takes a box, union(...) or dynamic for operand 1 and got int"
            )
        ),
        probe!(
            "r5_br_with_an_int_condition",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1)],
                        br("a", "b1", &[], "b2", &[])
                    ),
                    block("b1", vec![], vec![], ret(Some("a"))),
                    block("b2", vec![], vec![], ret(Some("a")))
                ]
            )]),
            reject!(
                "R5",
                "operand kinds",
                "@f/entry/1",
                "br takes bool for the condition and got int"
            )
        ),
        probe!(
            "r5_accepts_the_operand_kinds_of_every_row",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    cf("b", 2.0),
                    cb("c", true),
                    cs("s", "one"),
                    cn("n"),
                    truthy("t1", "a"),
                    truthy("t2", "b"),
                    truthy("t3", "c"),
                    truthy("t4", "s"),
                    truthy("t5", "n"),
                    boxed("b1", "a", Type::Dynamic),
                    boxed("b2", "b", Type::Dynamic),
                    boxed("b3", "c", Type::Dynamic),
                    boxed("b4", "s", Type::Dynamic),
                    boxed("b5", "n", Type::Dynamic),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    dyn_truthy("t6", "b1"),
                    kind_test("k", "u", Kind::Int),
                    print("u"),
                    dyn_call("x", "u", &["b1"], &[("k", "b2")]),
                    dyn_binop("y", OperatorCode::Add, "u", "b3"),
                    dyn_unop("z", OperatorCode::Not, "b4")
                ],
                ret(Some("z"))
            )]),
            accept!()
        ),
    ]);
}

#[test]
fn r6_block_structure() {
    run(vec![
        probe!(
            "r6_module_body_with_a_result_type",
            module_of(vec![plain(
                "module",
                Type::Int,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            reject!(
                "R6",
                "block structure",
                "@module",
                "the module body @module has the result type int and not none"
            )
        ),
        probe!(
            "r6_first_block_not_named_entry",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block("start", vec![], vec![ci("a", 1)], ret(Some("a")))]
            )]),
            reject!(
                "R6",
                "block structure",
                "@f",
                "the first block of @f is named start and not entry"
            )
        ),
        probe!(
            "r6_empty_label",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("", &[])),
                    block("", vec![], vec![], ret(Some("a")))
                ]
            )]),
            reject!(
                "R6",
                "block structure",
                "@f",
                "a block of @f has an empty label"
            )
        ),
        probe!(
            "r6_err_block_without_a_raising_instruction",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            reject!(
                "R6",
                "block structure",
                "@f/err",
                "@f has an err block and no raising instruction or raise terminator"
            )
        ),
        // A function without a block is a declaration since AZ-0303 (V17):
        // R6 reads the blocks of a definition alone, and a declaration that
        // carries a slot is refused by V17, under the symbol of the ABI it is
        // admitted (AZ-0310), and under a name of another shape refused.
        probe!(
            "v17_a_declaration_that_carries_a_slot",
            module_of(vec![function(
                "azro_fn_1_b_1_f",
                vec![],
                Type::None,
                vec![decl("t")],
                vec![]
            )]),
            reject!(
                "V17",
                "declarations",
                "@azro_fn_1_b_1_f",
                "the declaration @azro_fn_1_b_1_f carries a slot"
            )
        ),
        probe!(
            "v17_a_declaration_under_a_plain_name",
            module_of(vec![function("f", vec![], Type::None, vec![], vec![])]),
            reject!(
                "V17",
                "declarations",
                "@f",
                "the declaration @f: its name is not of the shape of the mangling of the ABI"
            )
        ),
        probe!(
            "v17_a_declaration_under_the_symbol_of_the_abi",
            module_of(vec![function(
                "azro_fn_1_b_1_f",
                vec![],
                Type::None,
                vec![],
                vec![]
            )]),
            accept!()
        ),
        probe!(
            "r6_accepts_the_module_body_and_the_entry_block",
            module_of(vec![
                plain("module", Type::None, vec![], ret(None)),
                plain("f", Type::Int, vec![ci("a", 1)], ret(Some("a")))
            ]),
            accept!()
        ),
    ]);
}

/// One valid program for each table of section 4.
#[test]
fn valid_programs_of_the_tables_of_section_4() {
    use BinaryOp::*;
    run(vec![
        probe!(
            "table_4_1_constants",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 1),
                    cf("b", 2.5),
                    cb("c", true),
                    cs("s", "one"),
                    cn("n")
                ],
                ret(Some("a"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_2_boxes",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    unboxed("x", "u", Type::Int),
                    boxed("d", "a", Type::Dynamic),
                    kind_test("k", "d", Kind::Int)
                ],
                ret(Some("k"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_3_local_storage_and_loads",
            with_slots(
                vec![decl("m")],
                vec![local(
                    "f",
                    Type::Dynamic,
                    vec![decl("l")],
                    vec![
                        ci("a", 1),
                        boxed("d", "a", Type::Dynamic),
                        store("l", "d"),
                        store("m", "d"),
                        load_global("g", "m"),
                        load_local("x", "l", "x", None),
                        load_local("y", "l", "x", Some("m"))
                    ],
                    ret(Some("g"))
                )]
            ),
            accept!()
        ),
        probe!(
            "table_4_4_truthiness",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    cf("b", 2.0),
                    cb("c", true),
                    cs("s", "one"),
                    cn("n"),
                    truthy("t1", "a"),
                    truthy("t2", "b"),
                    truthy("t3", "c"),
                    truthy("t4", "s"),
                    truthy("t5", "n"),
                    boxed("d", "a", Type::Dynamic),
                    dyn_truthy("t6", "d")
                ],
                ret(Some("t6"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_5_integer_arithmetic",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    ci("a", 2),
                    ci("b", 3),
                    bin("x1", IAdd, "a", "b"),
                    bin("x2", ISub, "a", "b"),
                    bin("x3", IMul, "a", "b"),
                    un("x4", UnaryOp::INeg, "a"),
                    un("x5", UnaryOp::BNot, "a"),
                    bin("x6", BAnd, "a", "b"),
                    bin("x7", BOr, "a", "b"),
                    bin("x8", BXor, "a", "b"),
                    bin("x9", IShl, "a", "b"),
                    bin("x10", IShr, "a", "b"),
                    bin("x11", ITrueDiv, "a", "b"),
                    bin("x12", IFloorDiv, "a", "b"),
                    bin("x13", IMod, "a", "b"),
                    typed(bin("x14", IPow, "a", "b"), Type::Int),
                    typed(bin("x15", IPow, "a", "b"), union(&[Type::Int, Type::Float]))
                ],
                ret(Some("x11"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_6_conversions_and_booleans",
            module_of(vec![plain(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    cb("c", true),
                    un("x1", UnaryOp::I2F, "a"),
                    un("x2", UnaryOp::B2I, "c"),
                    bin("x3", BEq, "c", "c"),
                    bin("x4", BNe, "c", "c"),
                    bin("x5", BAnd, "c", "c"),
                    bin("x6", BOr, "c", "c"),
                    bin("x7", BXor, "c", "c")
                ],
                ret(Some("x7"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_7_float_arithmetic",
            module_of(vec![simple(
                "f",
                Type::Float,
                vec![
                    cf("a", 2.0),
                    cf("b", 3.0),
                    bin("x1", FAdd, "a", "b"),
                    bin("x2", FSub, "a", "b"),
                    bin("x3", FMul, "a", "b"),
                    bin("x4", FPow, "a", "b"),
                    un("x5", UnaryOp::FNeg, "a"),
                    bin("x6", FDiv, "a", "b"),
                    bin("x7", FFloorDiv, "a", "b"),
                    bin("x8", FMod, "a", "b")
                ],
                ret(Some("x8"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_8_comparisons",
            module_of(vec![plain(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    cf("b", 2.0),
                    cs("s", "one"),
                    bin("x1", IEq, "a", "a"),
                    bin("x2", INe, "a", "a"),
                    bin("x3", ILt, "a", "a"),
                    bin("x4", ILe, "a", "a"),
                    bin("x5", IGt, "a", "a"),
                    bin("x6", IGe, "a", "a"),
                    bin("x7", FEq, "b", "b"),
                    bin("x8", FNe, "b", "b"),
                    bin("x9", FLt, "b", "b"),
                    bin("x10", FLe, "b", "b"),
                    bin("x11", FGt, "b", "b"),
                    bin("x12", FGe, "b", "b"),
                    bin("x13", SEq, "s", "s"),
                    bin("x14", SNe, "s", "s"),
                    bin("x15", SLt, "s", "s"),
                    bin("x16", SLe, "s", "s"),
                    bin("x17", SGt, "s", "s"),
                    bin("x18", SGe, "s", "s")
                ],
                ret(Some("x18"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_9_control_flow",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![
                            ci("a", 1),
                            cb("c", true),
                            boxed("d", "a", Type::Dynamic),
                            print("d")
                        ],
                        br("c", "b1", &["a"], "b2", &[])
                    ),
                    block(
                        "b1",
                        params(&[("x", Type::Int)]),
                        vec![],
                        jump("end", &["x"])
                    ),
                    block("b2", vec![], vec![ci("y", 2)], jump("end", &["y"])),
                    block("end", params(&[("z", Type::Int)]), vec![], ret(Some("z"))),
                    err()
                ]
            )]),
            accept!()
        ),
        probe!(
            "table_4_10_calls",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::None,
                    vec![
                        ci("a", 1),
                        call("r", "g", &["a"], Type::Int),
                        boxed("d", "a", Type::Dynamic),
                        dyn_call("x", "d", &["d"], &[("k", "d")]),
                        print("d")
                    ],
                    ret(None)
                )
            ]),
            accept!()
        ),
        probe!(
            "table_4_11_dynamic_operations",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_binop("x", OperatorCode::Add, "d", "d"),
                    dyn_unop("y", OperatorCode::Neg, "d")
                ],
                ret(Some("y"))
            )]),
            accept!()
        ),
        probe!(
            "table_4_12_raising_a_runtime_error",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "b1", &[], "b2", &[])
                    ),
                    block(
                        "b1",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                        raise_type("d", Some("d"))
                    ),
                    block("b2", vec![], vec![], raise_undefined("x")),
                    block("b3", vec![], vec![], raise()),
                    err()
                ]
            )]),
            accept!()
        ),
    ]);
}

/// What the verifier does with programs that a text of sections 3 to 5
/// describes and no rule of section 7 names.
#[test]
fn observed_programs_outside_the_rules_of_section_7() {
    run(vec![
        // Line 203: the role of `dyn.unop` is `-`, `not` and `~`.
        probe!(
            "observed_dyn_unop_with_a_binary_operator_code",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_unop("y", OperatorCode::Add, "d")
                ],
                ret(Some("y"))
            )]),
            accept!()
        ),
        probe!(
            "observed_dyn_binop_with_a_unary_operator_code",
            module_of(vec![simple(
                "f",
                Type::Dynamic,
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    dyn_binop("x", OperatorCode::Neg, "d", "d")
                ],
                ret(Some("x"))
            )]),
            accept!()
        ),
        // Line 212: one or two boxes, the second absent for a unary operator.
        probe!(
            "observed_raise_type_with_a_unary_code_and_two_boxes",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                        raise_type_op(OperatorCode::Neg, "d", Some("d"))
                    ),
                    err()
                ]
            )]),
            accept!()
        ),
        probe!(
            "observed_raise_type_with_a_binary_code_and_one_box",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("d", "a", Type::Dynamic)],
                        raise_type("d", None)
                    ),
                    err()
                ]
            )]),
            accept!()
        ),
        // Line 237: a module has a module body.
        probe!(
            "observed_module_without_a_module_body",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                ret(Some("a"))
            )]),
            accept!()
        ),
        probe!(
            "observed_module_without_a_function",
            module_of(vec![]),
            accept!()
        ),
        // Line 115: the module-level box of the same name.
        probe!(
            "observed_load_local_whose_name_is_not_the_name_of_its_module_slot",
            with_slots(
                vec![decl("m")],
                vec![local(
                    "f",
                    Type::Dynamic,
                    vec![decl("l")],
                    vec![load_local("r", "l", "x", Some("m"))],
                    ret(Some("r"))
                )]
            ),
            accept!()
        ),
        // Line 192: slice 0 emits no `call` for a module-level function.
        probe!(
            "observed_call_of_a_module_level_function",
            module_of(vec![
                callee(),
                simple(
                    "f",
                    Type::Int,
                    vec![ci("a", 1), call("r", "g", &["a"], Type::Int)],
                    ret(Some("r"))
                )
            ]),
            accept!()
        ),
    ]);
}
