//! The structural verifier of the Typed IR against section 7 of
//! `docs/architecture/TYPED_IR.md`: every invariant V1 to V10 and every
//! additional rule R1 to R6 has a program that exercises it on a valid
//! module, and a program that fails with its identifier and its name.
//!
//! V3 and V8 have no failing program. A [`Block`] keeps its single
//! terminator in a field that follows its instructions, and [`Type`] has no
//! `error` or `never`: both invariants hold for every module the structures
//! can represent.

use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, Edge, ErrorCode, FnName, Function, Instruction, Kind, KwArg, Label, Module,
    Op, OperatorCode, Param, SlotDecl, SlotId, SourceLoc, Terminator, Type, UnaryOp, ValueId,
};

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

fn bin_typed(result: &str, op: BinaryOp, lhs: &str, rhs: &str, ty: Type) -> Instruction {
    let mut instr = bin(result, op, lhs, rhs);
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

/// The callee of a guarded call: a function of the module.
fn callee() -> Function {
    plain("g", Type::None, vec![], ret(None))
}

/// A call of `@g` whose catch target is `catch` (AZ-0157).
fn guarded(catch: &str) -> Instruction {
    ins(
        Some("r"),
        Some(Type::None),
        Op::Call {
            callee: FnName::from("g"),
            args: vec![],
            catch: Some(Label::from(catch)),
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

fn union(members: &[Type]) -> Type {
    Type::Union(members.to_vec())
}

fn ret(value: Option<&str>) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(1, 1),
    }
}

fn jump(target: &str, args: &[&str]) -> Terminator {
    Terminator::Jump {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
        loc: at(1, 1),
    }
}

fn br(
    cond: &str,
    then_target: &str,
    then_args: &[&str],
    else_target: &str,
    else_args: &[&str],
) -> Terminator {
    let edge = |target: &str, args: &[&str]| Edge {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
    };
    Terminator::Br {
        cond: v(cond),
        then_edge: edge(then_target, then_args),
        else_edge: edge(else_target, else_args),
        loc: at(1, 1),
    }
}

fn raise() -> Terminator {
    Terminator::Raise {
        code: ErrorCode::Value,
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
    Function {
        name: FnName::from(name),
        params,
        result,
        loc: Some(at(1, 1)),
        slots,
        blocks,
    }
}

/// A function with an `entry` block and an `err` block.
fn simple(name: &str, result: Type, instrs: Vec<Instruction>, term: Terminator) -> Function {
    let entry = block("entry", vec![], instrs, term);
    function(name, vec![], result, vec![], vec![entry, err()])
}

/// A function with an `entry` block and no `err` block.
fn plain(name: &str, result: Type, instrs: Vec<Instruction>, term: Terminator) -> Function {
    let entry = block("entry", vec![], instrs, term);
    function(name, vec![], result, vec![], vec![entry])
}

fn module_of(functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "verifier".to_owned(),
        slots: vec![],
        functions,
    }
}

fn with_slots(slots: Vec<SlotDecl>, functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "verifier".to_owned(),
        slots,
        functions,
    }
}

/// Every failing program: its label, the module, the identifier and the
/// name of the rule it fails.
fn failing_cases() -> Vec<(&'static str, Module, &'static str, &'static str)> {
    let no_err = |instrs: Vec<Instruction>, term: Terminator| {
        module_of(vec![plain("f", Type::Int, instrs, term)])
    };
    let with_err = |instrs: Vec<Instruction>, term: Terminator| {
        module_of(vec![simple("f", Type::Int, instrs, term)])
    };
    let label_twice = Function {
        blocks: vec![
            block("entry", vec![], vec![ci("a", 1)], jump("b1", &[])),
            block("b1", vec![], vec![], ret(Some("a"))),
            block("b1", vec![], vec![], ret(Some("a"))),
        ],
        ..plain("f", Type::Int, vec![], ret(None))
    };
    let dyn_call = ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("d"),
            args: vec![v("ab")],
            kwargs: vec![KwArg {
                name: "k".to_owned(),
                value: v("d"),
            }],
        },
    );
    vec![
        (
            "V1: operand used before its definition",
            with_err(
                vec![bin("a", BinaryOp::IAdd, "b", "b"), ci("b", 1)],
                ret(Some("a")),
            ),
            "V1",
            "definition before use",
        ),
        (
            "V1: operand not defined in the function",
            no_err(
                vec![ci("a", 1), bin("c", BinaryOp::IAdd, "a", "zz")],
                ret(Some("a")),
            ),
            "V1",
            "definition before use",
        ),
        (
            "V1: operand defined in a block that does not dominate the use",
            module_of(vec![Function {
                blocks: vec![
                    block("entry", vec![], vec![], jump("join", &[])),
                    block("other", vec![], vec![ci("z", 1)], jump("join", &[])),
                    block(
                        "join",
                        vec![],
                        vec![bin("r", BinaryOp::IAdd, "z", "z")],
                        ret(Some("r")),
                    ),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "V1",
            "definition before use",
        ),
        (
            "V2: int and float",
            with_err(
                vec![
                    ci("a", 1),
                    cf("b", 2.5),
                    bin_typed("c", BinaryOp::IAdd, "a", "b", Type::Int),
                ],
                ret(Some("c")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: a typed operation consumes a dynamic value",
            with_err(
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    bin_typed("c", BinaryOp::IAdd, "d", "a", Type::Int),
                ],
                ret(Some("a")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: box into a union without the operand type",
            no_err(
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Float, Type::Bool])),
                ],
                ret(Some("a")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: unbox to a type the union lacks",
            no_err(
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Float])),
                    unboxed("x", "u", Type::Bool),
                ],
                ret(Some("a")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: unbox of a dynamic value to a string",
            no_err(
                vec![
                    ci("a", 1),
                    boxed("u", "a", Type::Dynamic),
                    unboxed("x", "u", Type::Str),
                ],
                ret(Some("a")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: a slot receives a box",
            with_slots(
                vec![decl("x")],
                vec![simple(
                    "f",
                    Type::None,
                    vec![ci("a", 1), store("x", "a")],
                    ret(None),
                )],
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: call of a function the module does not have",
            no_err(
                vec![ci("a", 1), call("r", "g", &["a"], Type::Int)],
                ret(Some("a")),
            ),
            "V2",
            "operand types",
        ),
        (
            "V2: call with an argument of the wrong type",
            module_of(vec![
                function(
                    "g",
                    params(&[("p", Type::Int)]),
                    Type::Int,
                    vec![],
                    vec![block("entry", vec![], vec![], ret(Some("p")))],
                ),
                plain(
                    "f",
                    Type::Int,
                    vec![
                        ins(Some("t"), None, Op::ConstStr("x".to_owned())),
                        call("r", "g", &["t"], Type::Int),
                    ],
                    ret(Some("r")),
                ),
            ]),
            "V2",
            "operand types",
        ),
        (
            "V2: call with a result type other than the one of the callee",
            module_of(vec![
                plain("g", Type::Int, vec![ci("z", 1)], ret(Some("z"))),
                plain(
                    "f",
                    Type::Float,
                    vec![call("r", "g", &[], Type::Float)],
                    ret(Some("r")),
                ),
            ]),
            "V2",
            "operand types",
        ),
        (
            "V4: value defined twice",
            with_err(vec![ci("a", 1), ci("a", 2)], ret(Some("a"))),
            "V4",
            "unique labels",
        ),
        (
            "V4: block label declared twice",
            module_of(vec![label_twice]),
            "V4",
            "unique labels",
        ),
        (
            "V4: function declared twice in the module",
            module_of(vec![
                plain("f", Type::Int, vec![ci("a", 1)], ret(Some("a"))),
                plain("f", Type::Int, vec![ci("a", 1)], ret(Some("a"))),
            ]),
            "V4",
            "unique labels",
        ),
        (
            "V4: module-level slot declared twice",
            with_slots(vec![decl("x"), decl("x")], vec![]),
            "V4",
            "unique labels",
        ),
        (
            "V5: argument of the wrong type for a block parameter",
            module_of(vec![Function {
                blocks: vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block("b1", params(&[("x", Type::Float)]), vec![], ret(Some("x"))),
                    err(),
                ],
                ..simple("f", Type::Int, vec![], ret(None))
            }]),
            "V5",
            "valid control flow",
        ),
        (
            "V5: target that is not a block",
            no_err(vec![ci("a", 1)], jump("b9", &["a"])),
            "V5",
            "valid control flow",
        ),
        (
            "V5: jump to the entry block",
            no_err(vec![ci("a", 1)], jump("entry", &[])),
            "V5",
            "valid control flow",
        ),
        (
            "V5: jump to the err block",
            with_err(vec![ci("a", 1)], jump("err", &[])),
            "V5",
            "valid control flow",
        ),
        (
            "V5: br whose two edges go to the same block",
            module_of(vec![Function {
                blocks: vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        br("c", "b1", &[], "b1", &[]),
                    ),
                    block("b1", vec![], vec![], ret(Some("a"))),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "V5",
            "valid control flow",
        ),
        (
            "V5: br to the err block",
            module_of(vec![Function {
                blocks: vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), cb("c", true)],
                        br("c", "err", &[], "b1", &[]),
                    ),
                    block("b1", vec![], vec![], ret(Some("a"))),
                    err(),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "V5",
            "valid control flow",
        ),
        (
            "V5: number of arguments other than the number of parameters",
            module_of(vec![Function {
                blocks: vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block("b1", vec![], vec![], ret(Some("a"))),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "V5",
            "valid control flow",
        ),
        (
            "V6: raising instruction without an err block",
            no_err(
                vec![ci("a", 1), boxed("ab", "a", Type::Dynamic), print("ab")],
                ret(Some("a")),
            ),
            "V6",
            "error block",
        ),
        (
            "V6: raise terminator without an err block",
            no_err(vec![ci("a", 1)], raise()),
            "V6",
            "error block",
        ),
        (
            "V6: err.take without an err block",
            no_err(vec![ins(Some("e"), None, Op::ErrTake)], ret(None)),
            "V6",
            "error block",
        ),
        (
            "V6: raise.err without an err block",
            no_err(
                vec![ci("c", 1), boxed("e", "c", Type::Dynamic)],
                Terminator::RaiseErr {
                    code: v("c"),
                    text: v("e"),
                    loc: at(1, 1),
                },
            ),
            "V6",
            "error block",
        ),
        (
            "V6: raise.value without an err block",
            no_err(
                vec![ci("a", 1), boxed("ab", "a", Type::Dynamic)],
                Terminator::RaiseValue {
                    value: v("ab"),
                    loc: at(1, 1),
                },
            ),
            "V6",
            "error block",
        ),
        (
            "V6: err block that holds err.code",
            module_of(vec![Function {
                blocks: vec![
                    block("entry", vec![], vec![ci("a", 1)], ret(Some("a"))),
                    block(
                        "err",
                        vec![],
                        vec![ins(Some("c"), None, Op::ErrCode)],
                        Terminator::RetErr,
                    ),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "V6",
            "error block",
        ),
        (
            "R5: raise.err whose code is a box",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("c", 1),
                    boxed("cb", "c", Type::Dynamic),
                    boxed("e", "c", Type::Dynamic),
                ],
                Terminator::RaiseErr {
                    code: v("cb"),
                    text: v("e"),
                    loc: at(1, 1),
                },
            )]),
            "R5",
            "operand kinds",
        ),
        (
            "R5: raise.value of a scalar",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1)],
                Terminator::RaiseValue {
                    value: v("a"),
                    loc: at(1, 1),
                },
            )]),
            "R5",
            "operand kinds",
        ),
        // The guarded call (AZ-0157): V5 on its target, V6 on the start of the target.
        (
            "V5: catch target that is the entry block",
            module_of(vec![
                callee(),
                Function {
                    blocks: vec![
                        block("entry", vec![], vec![guarded("entry")], ret(None)),
                        block(
                            "c",
                            vec![],
                            vec![ins(Some("e"), None, Op::ErrTake)],
                            ret(None),
                        ),
                    ],
                    ..plain("f", Type::None, vec![], ret(None))
                },
            ]),
            "V5",
            "valid control flow",
        ),
        (
            "V5: catch target that takes a parameter",
            module_of(vec![
                callee(),
                Function {
                    blocks: vec![
                        block("entry", vec![], vec![guarded("c")], ret(None)),
                        block(
                            "c",
                            vec![Param {
                                name: v("x"),
                                ty: Type::Int,
                            }],
                            vec![ins(Some("e"), None, Op::ErrTake)],
                            ret(None),
                        ),
                    ],
                    ..plain("f", Type::None, vec![], ret(None))
                },
            ]),
            "V5",
            "valid control flow",
        ),
        (
            "V5: catch target that is the err block",
            module_of(vec![
                callee(),
                Function {
                    blocks: vec![
                        block("entry", vec![], vec![guarded("err")], ret(None)),
                        block(
                            "c",
                            vec![],
                            vec![ins(Some("e"), None, Op::ErrTake)],
                            ret(None),
                        ),
                        err(),
                    ],
                    ..plain("f", Type::None, vec![], ret(None))
                },
            ]),
            "V5",
            "valid control flow",
        ),
        (
            "V6: catch target that does not start with err.take",
            module_of(vec![
                callee(),
                Function {
                    blocks: vec![
                        block("entry", vec![], vec![guarded("c")], ret(None)),
                        block("c", vec![], vec![ci("a", 1)], ret(None)),
                    ],
                    ..plain("f", Type::None, vec![], ret(None))
                },
            ]),
            "V6",
            "error block",
        ),
        (
            "V6: err block with an instruction",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("ab", "a", Type::Dynamic), print("ab")],
                        ret(Some("a")),
                    ),
                    block("err", vec![], vec![ci("q", 1)], Terminator::RetErr),
                ],
            )]),
            "V6",
            "error block",
        ),
        (
            "V6: err block with a parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("a", 1), boxed("ab", "a", Type::Dynamic), print("ab")],
                        ret(Some("a")),
                    ),
                    block(
                        "err",
                        params(&[("p", Type::Int)]),
                        vec![],
                        Terminator::RetErr,
                    ),
                ],
            )]),
            "V6",
            "error block",
        ),
        (
            "V7: ret of a type other than the result type",
            with_err(
                vec![ins(Some("t"), None, Op::ConstStr("one".to_owned()))],
                ret(Some("t")),
            ),
            "V7",
            "return and entry",
        ),
        (
            "V7: ret without a value in a function that returns int",
            no_err(vec![ci("a", 1)], ret(None)),
            "V7",
            "return and entry",
        ),
        (
            "V7: ret with a value in a function that returns none",
            module_of(vec![plain(
                "f",
                Type::None,
                vec![ci("a", 1)],
                ret(Some("a")),
            )]),
            "V7",
            "return and entry",
        ),
        (
            "V7: entry block that declares parameters",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", params(&[("p", Type::Int)]), vec![], ret(Some("p"))),
                    err(),
                ],
            )]),
            "V7",
            "return and entry",
        ),
        (
            "V9: slot that is not declared",
            with_slots(
                vec![decl("x")],
                vec![simple(
                    "f",
                    Type::None,
                    vec![
                        ci("a", 1),
                        boxed("ab", "a", Type::Dynamic),
                        store("y", "ab"),
                    ],
                    ret(None),
                )],
            ),
            "V9",
            "slots",
        ),
        (
            "V9: load.global of a function-local slot",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![decl("loc")],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![ins(
                            Some("g"),
                            Some(Type::Dynamic),
                            Op::LoadGlobal { slot: s("loc") },
                        )],
                        ret(None),
                    ),
                    err(),
                ],
            )]),
            "V9",
            "slots",
        ),
        (
            "V9: load.local of a slot that is not declared in the function",
            with_slots(
                vec![decl("g")],
                vec![function(
                    "f",
                    vec![],
                    Type::None,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![ins(
                                Some("l"),
                                Some(Type::Dynamic),
                                Op::LoadLocal {
                                    slot: s("g"),
                                    name: "g".to_owned(),
                                    module_slot: None,
                                },
                            )],
                            ret(None),
                        ),
                        err(),
                    ],
                )],
            ),
            "V9",
            "slots",
        ),
        (
            "V10: ipow with the result int and a negative constant exponent",
            with_err(
                vec![
                    ci("a", 2),
                    ci("e", -1),
                    bin_typed("r", BinaryOp::IPow, "a", "e", Type::Int),
                ],
                ret(Some("r")),
            ),
            "V10",
            "power with an int result",
        ),
        (
            "V10: ipow with the result int and an exponent that is not a constant",
            with_err(
                vec![
                    ci("a", 2),
                    bin("e", BinaryOp::IAdd, "a", "a"),
                    bin_typed("r", BinaryOp::IPow, "a", "e", Type::Int),
                ],
                ret(Some("r")),
            ),
            "V10",
            "power with an int result",
        ),
        (
            "R1: written result type other than the one of the row",
            no_err(
                vec![
                    ci("a", 1),
                    ci("b", 2),
                    bin_typed("r", BinaryOp::IAdd, "a", "b", Type::Float),
                ],
                ret(Some("a")),
            ),
            "R1",
            "written result type",
        ),
        (
            "R1: box without a written result type",
            no_err(
                vec![
                    ci("a", 1),
                    ins(Some("b"), None, Op::Box { operand: v("a") }),
                ],
                ret(Some("a")),
            ),
            "R1",
            "written result type",
        ),
        (
            "R1: call without a written result type",
            module_of(vec![
                plain("g", Type::Int, vec![ci("z", 1)], ret(Some("z"))),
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
                                args: vec![],
                                catch: None,
                            },
                        ),
                    ],
                    ret(Some("a")),
                ),
            ]),
            "R1",
            "written result type",
        ),
        (
            "R1: print that defines a value",
            with_err(
                vec![
                    ci("a", 1),
                    boxed("ab", "a", Type::Dynamic),
                    ins(Some("p"), None, Op::Print { operand: v("ab") }),
                ],
                ret(Some("a")),
            ),
            "R1",
            "written result type",
        ),
        (
            "R1: ipow with the written result type float",
            no_err(
                vec![
                    ci("a", 2),
                    ci("e", 3),
                    bin_typed("r", BinaryOp::IPow, "a", "e", Type::Float),
                ],
                ret(Some("a")),
            ),
            "R1",
            "written result type",
        ),
        (
            "R1: band on bool with the written result type int",
            no_err(
                vec![
                    cb("a", true),
                    bin_typed("r", BinaryOp::BAnd, "a", "a", Type::Int),
                ],
                ret(Some("r")),
            ),
            "R1",
            "written result type",
        ),
        (
            "R2: union members not in the table order",
            module_of(vec![function(
                "f",
                params(&[("p", union(&[Type::Float, Type::Int]))]),
                union(&[Type::Float, Type::Int]),
                vec![],
                vec![block("entry", vec![], vec![], ret(Some("p")))],
            )]),
            "R2",
            "union members",
        ),
        (
            "R2: union with a repeated member",
            module_of(vec![function(
                "f",
                params(&[("p", union(&[Type::Int, Type::Int]))]),
                union(&[Type::Int, Type::Int]),
                vec![],
                vec![block("entry", vec![], vec![], ret(Some("p")))],
            )]),
            "R2",
            "union members",
        ),
        (
            "R2: union with dynamic as a member",
            module_of(vec![function(
                "f",
                params(&[("p", union(&[Type::Int, Type::Dynamic]))]),
                union(&[Type::Int, Type::Dynamic]),
                vec![],
                vec![block("entry", vec![], vec![], ret(Some("p")))],
            )]),
            "R2",
            "union members",
        ),
        (
            "R2: union with five members",
            module_of(vec![function(
                "f",
                params(&[(
                    "p",
                    union(&[Type::Int, Type::Float, Type::Bool, Type::Str, Type::None]),
                )]),
                union(&[Type::Int, Type::Float, Type::Bool, Type::Str, Type::None]),
                vec![],
                vec![block("entry", vec![], vec![], ret(Some("p")))],
            )]),
            "R2",
            "union members",
        ),
        (
            "R3: line 0",
            no_err(
                vec![i(Some("a"), None, Op::ConstInt(1), 0, 1)],
                ret(Some("a")),
            ),
            "R3",
            "source location",
        ),
        (
            "R3: column 0",
            no_err(
                vec![i(Some("a"), None, Op::ConstInt(1), 1, 0)],
                ret(Some("a")),
            ),
            "R3",
            "source location",
        ),
        (
            "R4: function-local slot declared twice",
            module_of(vec![function(
                "f",
                vec![],
                Type::None,
                vec![decl("x"), decl("x")],
                vec![block("entry", vec![], vec![], ret(None))],
            )]),
            "R4",
            "slot declarations",
        ),
        (
            "R4: function-local slot with the name of a module-level slot",
            with_slots(
                vec![decl("x")],
                vec![function(
                    "f",
                    vec![],
                    Type::None,
                    vec![decl("x")],
                    vec![block("entry", vec![], vec![], ret(None))],
                )],
            ),
            "R4",
            "slot declarations",
        ),
        (
            "R5: band on an int and a bool",
            no_err(
                vec![
                    ci("a", 1),
                    cb("b", true),
                    bin("r", BinaryOp::BAnd, "a", "b"),
                ],
                ret(Some("a")),
            ),
            "R5",
            "operand kinds",
        ),
        (
            "R5: truthy of a dynamic value",
            no_err(
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    ins(Some("t"), None, Op::Truthy { operand: v("d") }),
                ],
                ret(Some("a")),
            ),
            "R5",
            "operand kinds",
        ),
        (
            "R5: kind.test of an int",
            no_err(
                vec![
                    ci("a", 1),
                    ins(
                        Some("k"),
                        Some(Type::Bool),
                        Op::KindTest {
                            operand: v("a"),
                            kind: Kind::Int,
                        },
                    ),
                ],
                ret(Some("a")),
            ),
            "R5",
            "operand kinds",
        ),
        (
            "R5: print of an int",
            with_err(vec![ci("a", 1), print("a")], ret(Some("a"))),
            "R5",
            "operand kinds",
        ),
        (
            "R5: box of a dynamic value",
            no_err(
                vec![
                    ci("a", 1),
                    boxed("d", "a", Type::Dynamic),
                    boxed("e", "d", Type::Dynamic),
                ],
                ret(Some("a")),
            ),
            "R5",
            "operand kinds",
        ),
        (
            "R5: br with an int condition",
            module_of(vec![Function {
                blocks: vec![
                    block(
                        "entry",
                        vec![],
                        vec![ci("c", 1)],
                        br("c", "b1", &[], "b2", &[]),
                    ),
                    block("b1", vec![], vec![], ret(Some("c"))),
                    block("b2", vec![], vec![], ret(Some("c"))),
                ],
                ..plain("f", Type::Int, vec![], ret(None))
            }]),
            "R5",
            "operand kinds",
        ),
        (
            "R5: dyn.call with an argument that is not a box",
            with_err(
                vec![
                    ci("a", 1),
                    ci("ab", 2),
                    boxed("d", "a", Type::Dynamic),
                    dyn_call,
                ],
                ret(Some("a")),
            ),
            "R5",
            "operand kinds",
        ),
        (
            "R6: first block not named entry",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block("start", vec![], vec![ci("a", 1)], ret(Some("a")))],
            )]),
            "R6",
            "block structure",
        ),
        (
            "R6: empty block label",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block("", vec![], vec![ci("a", 1)], ret(Some("a")))],
            )]),
            "R6",
            "block structure",
        ),
        (
            "R6: err block without a raising instruction",
            with_err(vec![ci("a", 1)], ret(Some("a"))),
            "R6",
            "block structure",
        ),
        (
            "R6: module body with a result type other than none",
            module_of(vec![plain(
                "module",
                Type::Int,
                vec![ci("a", 1)],
                ret(Some("a")),
            )]),
            "R6",
            "block structure",
        ),
        (
            "R1: a constant that defines no value",
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ins(None, None, Op::ConstInt(1)), ci("a", 2)],
                ret(Some("a")),
            )]),
            "R1",
            "written result type",
        ),
        (
            "R1: an operation that defines no value",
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
                            rhs: v("a"),
                        },
                    ),
                ],
                ret(Some("a")),
            )]),
            "R1",
            "written result type",
        ),
    ]
}

fn edge(target: &str, args: &[&str]) -> Edge {
    Edge {
        target: Label::from(target),
        args: args.iter().map(|arg| v(arg)).collect(),
    }
}

/// Listing 6.2 of the specification.
fn listing_6_2_module() -> Module {
    let twice = function(
        "twice",
        params(&[("n", Type::Dynamic)]),
        Type::Dynamic,
        vec![],
        vec![
            block(
                "entry",
                vec![],
                vec![
                    i(Some("two"), None, Op::ConstInt(2), 2, 16),
                    i(
                        Some("twob"),
                        Some(Type::Dynamic),
                        Op::Box { operand: v("two") },
                        2,
                        16,
                    ),
                    i(
                        Some("r"),
                        Some(Type::Dynamic),
                        Op::DynBinop {
                            op: OperatorCode::Mul,
                            lhs: v("n"),
                            rhs: v("twob"),
                        },
                        2,
                        14,
                    ),
                ],
                Terminator::Ret {
                    value: Some(v("r")),
                    loc: at(2, 5),
                },
            ),
            err(),
        ],
    );
    let body = function(
        "module",
        vec![],
        Type::None,
        vec![],
        vec![
            block(
                "entry",
                vec![],
                vec![
                    i(
                        Some("t"),
                        Some(Type::Dynamic),
                        Op::LoadGlobal { slot: s("twice") },
                        4,
                        3,
                    ),
                    i(Some("a"), None, Op::ConstInt(21), 4, 9),
                    i(
                        Some("ab"),
                        Some(Type::Dynamic),
                        Op::Box { operand: v("a") },
                        4,
                        9,
                    ),
                    i(
                        Some("v"),
                        Some(Type::Dynamic),
                        Op::DynCall {
                            callee: v("t"),
                            args: vec![v("ab")],
                            kwargs: vec![],
                        },
                        4,
                        3,
                    ),
                    i(None, None, Op::Print { operand: v("v") }, 4, 1),
                ],
                Terminator::Ret {
                    value: None,
                    loc: at(4, 1),
                },
            ),
            err(),
        ],
    );
    let slot = SlotDecl {
        name: s("twice"),
        comment: Some("function names are module-level bindings".to_owned()),
    };
    Module {
        classes: Vec::new(),
        name: "example".to_owned(),
        slots: vec![slot],
        functions: vec![twice, body],
    }
}

/// Listing 6.3 of the specification.
fn listing_6_3_function() -> Function {
    let int_or_bool = || Type::Union(vec![Type::Int, Type::Bool]);
    function(
        "module",
        vec![],
        Type::None,
        vec![],
        vec![
            block(
                "entry",
                vec![],
                vec![
                    i(Some("f"), None, Op::ConstBool(false), 1, 7),
                    i(
                        Some("fb"),
                        Some(int_or_bool()),
                        Op::Box { operand: v("f") },
                        1,
                        7,
                    ),
                ],
                Terminator::Br {
                    cond: v("f"),
                    then_edge: edge("rhs", &[]),
                    else_edge: edge("join", &["fb"]),
                    loc: at(1, 9),
                },
            ),
            block(
                "rhs",
                vec![],
                vec![
                    i(Some("one"), None, Op::ConstInt(1), 1, 14),
                    i(Some("zero"), None, Op::ConstInt(0), 1, 19),
                    i(
                        Some("q"),
                        Some(Type::Int),
                        Op::Binary {
                            op: BinaryOp::IFloorDiv,
                            lhs: v("one"),
                            rhs: v("zero"),
                        },
                        1,
                        16,
                    ),
                    i(
                        Some("qb"),
                        Some(int_or_bool()),
                        Op::Box { operand: v("q") },
                        1,
                        14,
                    ),
                ],
                Terminator::Jump {
                    target: Label::from("join"),
                    args: vec![v("qb")],
                    loc: at(1, 9),
                },
            ),
            block(
                "join",
                params(&[("v", int_or_bool())]),
                vec![i(None, None, Op::Print { operand: v("v") }, 1, 1)],
                Terminator::Ret {
                    value: None,
                    loc: at(1, 1),
                },
            ),
            err(),
        ],
    )
}

fn call_module() -> Module {
    let g = function(
        "g",
        params(&[("x", Type::Int)]),
        Type::Int,
        vec![],
        vec![block(
            "entry",
            vec![],
            vec![bin("r", BinaryOp::IAdd, "x", "x")],
            ret(Some("r")),
        )],
    );
    let f = simple(
        "module",
        Type::None,
        vec![
            ci("a", 21),
            call("r", "g", &["a"], Type::Int),
            boxed("rb", "r", Type::Dynamic),
            print("rb"),
        ],
        ret(None),
    );
    module_of(vec![g, f])
}

fn slots_module() -> Module {
    let load_local = Op::LoadLocal {
        slot: s("loc"),
        name: "a".to_owned(),
        module_slot: Some(s("g")),
    };
    let f = function(
        "f",
        vec![],
        Type::None,
        vec![decl("loc")],
        vec![
            block(
                "entry",
                vec![],
                vec![
                    ci("a", 1),
                    boxed("ab", "a", Type::Dynamic),
                    store("loc", "ab"),
                    store("g", "ab"),
                    ins(Some("l"), Some(Type::Dynamic), load_local),
                    ins(
                        Some("m"),
                        Some(Type::Dynamic),
                        Op::LoadGlobal { slot: s("g") },
                    ),
                    print("l"),
                    print("m"),
                ],
                ret(None),
            ),
            err(),
        ],
    );
    with_slots(vec![decl("g")], vec![f])
}

/// Every valid program, with what it exercises.
fn passing_cases() -> Vec<(&'static str, Module)> {
    vec![
        ("listing 6.2", listing_6_2_module()),
        ("listing 6.3", module_of(vec![listing_6_3_function()])),
        // A value of a union is a box every kind of which R15 tests: the
        // condition goes through `dyn.truthy` as on a `dynamic` box; the
        // base refused it.
        (
            "dyn.truthy of a union value",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    boxed("u", "a", union(&[Type::Int, Type::Str])),
                    ins(Some("t"), None, Op::DynTruthy { operand: v("u") }),
                ],
                ret(Some("t")),
            )]),
        ),
        (
            "an if: a br and a join block with a parameter",
            module_of(vec![function(
                "module",
                vec![],
                Type::None,
                vec![],
                vec![
                    block(
                        "entry",
                        vec![],
                        vec![cb("c", true)],
                        br("c", "then", &[], "else", &[]),
                    ),
                    block(
                        "then",
                        vec![],
                        vec![ci("a", 1), boxed("ab", "a", Type::Dynamic)],
                        jump("join", &["ab"]),
                    ),
                    block(
                        "else",
                        vec![],
                        vec![cf("b", 2.5), boxed("bb", "b", Type::Dynamic)],
                        jump("join", &["bb"]),
                    ),
                    block(
                        "join",
                        params(&[("v", Type::Dynamic)]),
                        vec![print("v")],
                        ret(None),
                    ),
                    err(),
                ],
            )]),
        ),
        (
            "a union(int, float) value, a kind.test and an unbox",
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
                            boxed("u", "a", Type::Union(vec![Type::Int, Type::Float]).clone()),
                            ins(
                                Some("k"),
                                Some(Type::Bool),
                                Op::KindTest {
                                    operand: v("u"),
                                    kind: Kind::Int,
                                },
                            ),
                        ],
                        br("k", "left", &[], "right", &["u"]),
                    ),
                    block(
                        "left",
                        vec![],
                        vec![boxed(
                            "ub",
                            "a",
                            Type::Union(vec![Type::Int, Type::Float]).clone(),
                        )],
                        jump("right", &["ub"]),
                    ),
                    block(
                        "right",
                        params(&[("v", Type::Union(vec![Type::Int, Type::Float]))]),
                        vec![unboxed("i", "v", Type::Int)],
                        ret(Some("i")),
                    ),
                    err(),
                ],
            )]),
        ),
        (
            "an int argument for a union(int, float) block parameter",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("join", &["a"])),
                    block(
                        "join",
                        params(&[("v", union(&[Type::Int, Type::Float]))]),
                        vec![unboxed("i", "v", Type::Int)],
                        ret(Some("i")),
                    ),
                    err(),
                ],
            )]),
        ),
        ("a call of a function of the module", call_module()),
        ("function-local and module-level slots", slots_module()),
        (
            "a raise terminator",
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![block("entry", vec![], vec![ci("a", 1)], raise()), err()],
            )]),
        ),
        (
            "raise.type and raise.undefined",
            module_of(vec![
                function(
                    "t",
                    vec![],
                    Type::None,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![ci("a", 1), boxed("ab", "a", Type::Dynamic)],
                            Terminator::RaiseType {
                                op: OperatorCode::Add,
                                lhs: v("ab"),
                                rhs: Some(v("ab")),
                                loc: at(1, 1),
                            },
                        ),
                        err(),
                    ],
                ),
                function(
                    "u",
                    vec![],
                    Type::None,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![],
                            Terminator::RaiseUndefined {
                                name: "x".to_owned(),
                                loc: at(1, 1),
                            },
                        ),
                        err(),
                    ],
                ),
            ]),
        ),
        (
            "ipow with a constant exponent",
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    ci("e", 3),
                    bin_typed("r", BinaryOp::IPow, "a", "e", Type::Int),
                    ci("n", -1),
                    bin_typed(
                        "p",
                        BinaryOp::IPow,
                        "a",
                        "n",
                        Type::Union(vec![Type::Int, Type::Float]).clone(),
                    ),
                ],
                ret(Some("r")),
            )]),
        ),
        (
            "truthiness and the bitwise operations on int and on bool",
            module_of(vec![plain(
                "f",
                Type::Bool,
                vec![
                    ci("a", 1),
                    ins(Some("t"), None, Op::Truthy { operand: v("a") }),
                    cb("b", true),
                    bin("x", BinaryOp::BAnd, "b", "b"),
                    bin("y", BinaryOp::BXor, "a", "a"),
                    bin_typed("z", BinaryOp::BOr, "t", "x", Type::Bool),
                    ins(Some("n"), None, Op::ConstNone),
                    ins(Some("f"), None, Op::Truthy { operand: v("n") }),
                    ins(Some("s"), None, Op::ConstStr(String::new())),
                    ins(Some("u"), Some(Type::Bool), Op::Truthy { operand: v("s") }),
                    bin("r", BinaryOp::BEq, "z", "f"),
                ],
                ret(Some("r")),
            )]),
        ),
        (
            "every typed unary operation",
            module_of(vec![plain(
                "f",
                Type::Float,
                vec![
                    ci("a", 2),
                    ins(
                        Some("n"),
                        None,
                        Op::Unary {
                            op: UnaryOp::INeg,
                            operand: v("a"),
                        },
                    ),
                    ins(
                        Some("b"),
                        None,
                        Op::Unary {
                            op: UnaryOp::BNot,
                            operand: v("n"),
                        },
                    ),
                    ins(
                        Some("h"),
                        None,
                        Op::Unary {
                            op: UnaryOp::I2F,
                            operand: v("b"),
                        },
                    ),
                    cb("c", true),
                    ins(
                        Some("i"),
                        Some(Type::Int),
                        Op::Unary {
                            op: UnaryOp::B2I,
                            operand: v("c"),
                        },
                    ),
                    ins(
                        Some("g"),
                        None,
                        Op::Unary {
                            op: UnaryOp::FNeg,
                            operand: v("h"),
                        },
                    ),
                ],
                ret(Some("g")),
            )]),
        ),
        (
            "comparisons on int, float and str, and the divisions",
            module_of(vec![simple(
                "f",
                Type::Bool,
                vec![
                    ins(Some("s"), None, Op::ConstStr("b".to_owned())),
                    ins(Some("t"), None, Op::ConstStr("a".to_owned())),
                    bin("c", BinaryOp::SLt, "t", "s"),
                    cf("d", 1.5),
                    bin("e", BinaryOp::FEq, "d", "d"),
                    ci("k", 1),
                    bin("m", BinaryOp::IGe, "k", "k"),
                    bin_typed("q", BinaryOp::ITrueDiv, "k", "k", Type::Float),
                    bin("w", BinaryOp::FDiv, "q", "d"),
                    bin("r", BinaryOp::FNe, "w", "d"),
                ],
                ret(Some("r")),
            )]),
        ),
        (
            "the dynamic operations",
            with_slots(
                vec![decl("g")],
                vec![function(
                    "f",
                    vec![],
                    Type::None,
                    vec![],
                    vec![
                        block(
                            "entry",
                            vec![],
                            vec![
                                ci("a", 1),
                                boxed("ab", "a", Type::Dynamic),
                                ins(
                                    Some("n"),
                                    Some(Type::Dynamic),
                                    Op::DynUnop {
                                        op: OperatorCode::Neg,
                                        operand: v("ab"),
                                    },
                                ),
                                ins(Some("t"), None, Op::DynTruthy { operand: v("n") }),
                                ins(
                                    Some("b"),
                                    Some(Type::Dynamic),
                                    Op::DynBinop {
                                        op: OperatorCode::Add,
                                        lhs: v("n"),
                                        rhs: v("ab"),
                                    },
                                ),
                                ins(
                                    Some("r"),
                                    Some(Type::Dynamic),
                                    Op::DynCall {
                                        callee: v("ab"),
                                        args: vec![v("b")],
                                        kwargs: vec![KwArg {
                                            name: "k".to_owned(),
                                            value: v("b"),
                                        }],
                                    },
                                ),
                                store("g", "r"),
                                print("r"),
                            ],
                            ret(None),
                        ),
                        err(),
                    ],
                )],
            ),
        ),
    ]
}

#[test]
fn every_rule_with_a_failing_program_fails_with_its_identifier() {
    let mut problems = Vec::new();
    for (label, module, id, name) in failing_cases() {
        match verify_module(&module) {
            Ok(()) => problems.push(format!("{label}: the verifier accepted the module")),
            Err(error) => {
                println!("{label}: {error}");
                if (error.id, error.name) != (id, name) {
                    problems.push(format!("{label}: expected {id} ({name}) and got {error}"));
                }
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn every_rule_except_v3_and_v8_has_a_failing_program() {
    let ids: Vec<&str> = failing_cases().iter().map(|case| case.2).collect();
    for id in [
        "V1", "V2", "V4", "V5", "V6", "V7", "V9", "V10", "R1", "R2", "R3", "R4", "R5", "R6",
    ] {
        assert!(ids.contains(&id), "no failing program for {id}");
    }
    assert!(!ids.contains(&"V3") && !ids.contains(&"V8"));
}

#[test]
fn valid_programs_pass() {
    let mut problems = Vec::new();
    for (label, module) in passing_cases() {
        if let Err(error) = verify_module(&module) {
            problems.push(format!("{label}: {error}"));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_report_has_the_form_of_section_7() {
    let module = module_of(vec![simple(
        "f",
        Type::Int,
        vec![
            ci("a", 1),
            cf("b", 2.5),
            bin_typed("c", BinaryOp::IAdd, "a", "b", Type::Int),
        ],
        ret(Some("c")),
    )]);
    let error = verify_module(&module).expect_err("iadd of an int and a float");
    assert_eq!(error.id, "V2");
    assert_eq!(error.name, "operand types");
    assert_eq!(error.message, "iadd needs int for operand 2 and got float");
    assert_eq!(error.position, "@f/entry/2");
    assert_eq!(
        error.to_string(),
        "typed-ir error V2 (operand types) at @f/entry/2: iadd needs int for operand 2 and got float"
    );
}

/// The listings of section 7 of the specification: the report of the
/// verifier on each one is the line the specification prints under it. V3 and
/// V8 are not listed: their listings cannot be built with the structures.
#[test]
fn the_listings_of_section_7_report_their_line() {
    let cases: Vec<(Module, &str)> = vec![
        (
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![bin("a", BinaryOp::IAdd, "b", "b"), ci("b", 1)],
                ret(Some("a")),
            )]),
            "typed-ir error V1 (definition before use) at @f/entry/0: operand %b of iadd is used before its definition at @f/entry/1",
        ),
        (
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![ci("a", 1), ci("a", 2)],
                ret(Some("a")),
            )]),
            "typed-ir error V4 (unique labels) at @f/entry/1: value %a is defined a second time in @f, after its definition at @f/entry/0",
        ),
        (
            module_of(vec![function(
                "f",
                vec![],
                Type::Int,
                vec![],
                vec![
                    block("entry", vec![], vec![ci("a", 1)], jump("b1", &["a"])),
                    block("b1", params(&[("x", Type::Float)]), vec![], ret(Some("x"))),
                    err(),
                ],
            )]),
            "typed-ir error V5 (valid control flow) at @f/entry/1: argument 1 of the jump has type int and block b1 takes float",
        ),
        (
            module_of(vec![plain(
                "f",
                Type::Int,
                vec![ci("a", 1), boxed("ab", "a", Type::Dynamic), print("ab")],
                ret(Some("a")),
            )]),
            "typed-ir error V6 (error block) at @f/entry/2: @f has a raising instruction, print and no err block",
        ),
        (
            module_of(vec![simple(
                "g",
                Type::Int,
                vec![ins(Some("s"), None, Op::ConstStr("one".to_owned()))],
                ret(Some("s")),
            )]),
            "typed-ir error V7 (return and entry) at @g/entry/1: ret returns str and @g returns int",
        ),
        (
            with_slots(
                vec![decl("x")],
                vec![simple(
                    "f",
                    Type::None,
                    vec![
                        ci("a", 1),
                        boxed("ab", "a", Type::Dynamic),
                        store("y", "ab"),
                    ],
                    ret(None),
                )],
            ),
            "typed-ir error V9 (slots) at @f/entry/2: store.box names $y, which is not a slot declared before @f",
        ),
        (
            module_of(vec![simple(
                "f",
                Type::Int,
                vec![
                    ci("a", 2),
                    ci("e", -1),
                    bin_typed("r", BinaryOp::IPow, "a", "e", Type::Int),
                ],
                ret(Some("r")),
            )]),
            "typed-ir error V10 (power with an int result) at @f/entry/2: ipow returns int with the exponent %e = const.int -1; use union(int, float)",
        ),
    ];
    let mut problems = Vec::new();
    for (module, expected) in cases {
        match verify_module(&module) {
            Ok(()) => problems.push(format!("{expected}: the verifier accepted the module")),
            Err(error) => {
                let report = error.to_string();
                if report != expected {
                    problems.push(format!("expected:\n{expected}\ngot:\n{report}"));
                }
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn positions_are_function_block_index() {
    let use_before = simple(
        "f",
        Type::Int,
        vec![bin("a", BinaryOp::IAdd, "b", "b"), ci("b", 1)],
        ret(Some("a")),
    );
    assert_eq!(
        verify_module(&module_of(vec![use_before]))
            .unwrap_err()
            .position,
        "@f/entry/0"
    );

    let twice = simple("f", Type::Int, vec![ci("a", 1), ci("a", 2)], ret(Some("a")));
    assert_eq!(
        verify_module(&module_of(vec![twice])).unwrap_err().position,
        "@f/entry/1"
    );

    let bad_edge = simple("f", Type::Int, vec![ci("a", 1)], jump("b9", &["a"]));
    assert_eq!(
        verify_module(&module_of(vec![bad_edge]))
            .unwrap_err()
            .position,
        "@f/entry/1"
    );

    let power = simple(
        "f",
        Type::Int,
        vec![
            ci("a", 2),
            ci("e", -1),
            bin_typed("r", BinaryOp::IPow, "a", "e", Type::Int),
        ],
        ret(Some("r")),
    );
    assert_eq!(
        verify_module(&module_of(vec![power])).unwrap_err().position,
        "@f/entry/2"
    );
}

/// A guarded call is no raising instruction for the error block (V6,
/// AZ-0157); the take in its target is one, since the entry R42 can refuse:
/// the function carries an `err` block for the take alone, and the verifier
/// admits it.
#[test]
fn a_function_whose_only_raising_instruction_is_a_guarded_call_needs_an_err_block_for_its_take_alone()
 {
    let with_err = |blocks: Vec<Block>| {
        module_of(vec![
            callee(),
            Function {
                blocks,
                ..plain("f", Type::None, vec![], ret(None))
            },
        ])
    };
    let target = block(
        "c",
        vec![],
        vec![
            ins(Some("k"), None, Op::ErrCode),
            ins(Some("e"), None, Op::ErrTake),
        ],
        ret(None),
    );
    let entry = block("entry", vec![], vec![guarded("c")], ret(None));
    let admitted = with_err(vec![
        entry.clone(),
        target.clone(),
        block("err", vec![], vec![], Terminator::RetErr),
    ]);
    assert!(
        azro_ir::verify::verify_module(&admitted).is_ok(),
        "{admitted:?}"
    );
    // Without the error block the take has no edge: the verifier refuses it.
    let refused = with_err(vec![entry, target]);
    assert!(
        azro_ir::verify::verify_module(&refused).is_err(),
        "{refused:?}"
    );
}
