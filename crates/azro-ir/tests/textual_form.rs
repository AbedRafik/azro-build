//! The textual form of the Typed IR against the specification
//! (`docs/architecture/TYPED_IR.md`): every instruction row of the tables 4.1
//! to 4.12, the listings 6.2 and 6.3, and the shapes of section 5.

use azro_ir::printer::{
    print_block, print_function, print_instruction, print_module, print_terminator,
};
use azro_ir::{
    BinaryOp, Block, ClassName, Edge, ErrorCode, FnName, Function, Instruction, Kind, KwArg, Label,
    Module, Op, OperatorCode, Param, SlotDecl, SlotId, SourceLoc, Terminator, Type, UnaryOp,
    ValueId,
};

/// The location printed after every row of the tables.
const AT: SourceLoc = SourceLoc::new(1, 1);

/// The number of instruction cases built by `instruction_cases`.
const INSTRUCTION_CASES: usize = 80;

/// The number of terminator cases built by `terminator_cases`.
const TERMINATOR_CASES: usize = 12;

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn s(name: &str) -> SlotId {
    SlotId::from(name)
}

fn at(line: u32, column: u32) -> SourceLoc {
    SourceLoc::new(line, column)
}

fn unary(op: UnaryOp) -> Op {
    Op::Unary {
        op,
        operand: v("a"),
    }
}

fn binary(op: BinaryOp) -> Op {
    Op::Binary {
        op,
        lhs: v("a"),
        rhs: v("b"),
    }
}

/// `%r = <op> @1:1`: a row with a result and no written result type.
fn defines(op: Op, expected: &str) -> (Instruction, String) {
    (
        Instruction {
            result: Some(v("r")),
            ty: None,
            op,
            loc: AT,
        },
        expected.to_owned(),
    )
}

/// `%r = <op> -> <ty> @1:1`: a row with a written result type.
fn defines_typed(ty: Type, op: Op, expected: &str) -> (Instruction, String) {
    (
        Instruction {
            result: Some(v("r")),
            ty: Some(ty),
            op,
            loc: AT,
        },
        expected.to_owned(),
    )
}

/// `<op> @1:1`: a row with no result.
fn performs(op: Op, expected: &str) -> (Instruction, String) {
    (
        Instruction {
            result: None,
            ty: None,
            op,
            loc: AT,
        },
        expected.to_owned(),
    )
}

fn instruction_cases() -> Vec<(Instruction, String)> {
    let mut cases = vec![
        // The forms of the error text (AZ-0157)
        defines(Op::ErrTake, "  %r = err.take @1:1"),
        defines(Op::ErrCode, "  %r = err.code @1:1"),
        defines_typed(
            Type::None,
            Op::Call {
                callee: FnName::from("f"),
                args: vec![],
                catch: Some(Label::from("c")),
            },
            "  %r = call @f() -> none catch c @1:1",
        ),
        // 4.1 Constants
        defines(Op::ConstInt(2), "  %r = const.int 2 @1:1"),
        defines(
            Op::ConstInt(i64::MIN),
            "  %r = const.int -9223372036854775808 @1:1",
        ),
        defines(Op::ConstFloat(1.5), "  %r = const.float 1.5 @1:1"),
        defines(Op::ConstBool(true), "  %r = const.bool true @1:1"),
        defines(Op::ConstBool(false), "  %r = const.bool false @1:1"),
        defines(
            Op::ConstStr("bytes".to_owned()),
            "  %r = const.str \"bytes\" @1:1",
        ),
        defines(Op::ConstNone, "  %r = const.none @1:1"),
        // 4.2 Boxes
        defines_typed(
            Type::Dynamic,
            Op::Box { operand: v("a") },
            "  %r = box %a -> dynamic @1:1",
        ),
        defines_typed(
            Type::Union(vec![Type::Int, Type::Float]),
            Op::Box { operand: v("a") },
            "  %r = box %a -> union(int, float) @1:1",
        ),
        defines_typed(
            Type::Int,
            Op::Unbox { operand: v("a") },
            "  %r = unbox %a -> int @1:1",
        ),
        defines_typed(
            Type::Bool,
            Op::KindTest {
                operand: v("a"),
                kind: Kind::Int,
            },
            "  %r = kind.test %a, AZVK_INT -> bool @1:1",
        ),
        // 4.3 Local storage and loads
        performs(
            Op::StoreBox {
                slot: s("s"),
                operand: v("v"),
            },
            "  store.box $s, %v @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::LoadGlobal { slot: s("s") },
            "  %r = load.global $s -> dynamic @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::LoadLocal {
                slot: s("s"),
                name: "x".to_owned(),
                module_slot: None,
            },
            "  %r = load.local $s, \"x\" -> dynamic @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::LoadLocal {
                slot: s("s"),
                name: "x".to_owned(),
                module_slot: Some(s("m")),
            },
            "  %r = load.local $s, \"x\", [$m] -> dynamic @1:1",
        ),
        // 4.4 Truthiness
        defines_typed(
            Type::Bool,
            Op::Truthy { operand: v("a") },
            "  %r = truthy %a -> bool @1:1",
        ),
        defines_typed(
            Type::Bool,
            Op::DynTruthy { operand: v("a") },
            "  %r = dyn.truthy %a -> bool @1:1",
        ),
        // 4.5 Integer arithmetic
        defines(unary(UnaryOp::INeg), "  %r = ineg %a @1:1"),
        defines(unary(UnaryOp::BNot), "  %r = bnot %a @1:1"),
        defines(binary(BinaryOp::IShl), "  %r = ishl %a, %b @1:1"),
        defines(binary(BinaryOp::IShr), "  %r = ishr %a, %b @1:1"),
        defines_typed(
            Type::Float,
            binary(BinaryOp::ITrueDiv),
            "  %r = itrue_div %a, %b -> float @1:1",
        ),
        defines(binary(BinaryOp::IFloorDiv), "  %r = ifloor_div %a, %b @1:1"),
        defines(binary(BinaryOp::IMod), "  %r = imod %a, %b @1:1"),
        defines_typed(
            Type::Int,
            binary(BinaryOp::IPow),
            "  %r = ipow %a, %b -> int @1:1",
        ),
        defines_typed(
            Type::Union(vec![Type::Int, Type::Float]),
            binary(BinaryOp::IPow),
            "  %r = ipow %a, %b -> union(int, float) @1:1",
        ),
        // 4.6 Conversions
        defines_typed(
            Type::Float,
            unary(UnaryOp::I2F),
            "  %r = i2f %a -> float @1:1",
        ),
        defines_typed(Type::Int, unary(UnaryOp::B2I), "  %r = b2i %a -> int @1:1"),
        // 4.7 Float arithmetic
        defines(unary(UnaryOp::FNeg), "  %r = fneg %a @1:1"),
        defines(unary(UnaryOp::FSqrt), "  %r = fsqrt %a @1:1"),
        // 4.10 Calls
        defines_typed(
            Type::Int,
            Op::Call {
                callee: FnName::from("f"),
                args: vec![v("a"), v("b")],
                catch: None,
            },
            "  %r = call @f(%a, %b) -> int @1:1",
        ),
        defines_typed(
            Type::None,
            Op::Call {
                callee: FnName::from("f"),
                args: vec![],
                catch: None,
            },
            "  %r = call @f() -> none @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::DynCall {
                callee: v("f"),
                args: vec![v("a"), v("b")],
                kwargs: vec![],
            },
            "  %r = dyn.call %f, [%a, %b] -> dynamic @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::DynCall {
                callee: v("f"),
                args: vec![],
                kwargs: vec![],
            },
            "  %r = dyn.call %f, [] -> dynamic @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::DynCall {
                callee: v("f"),
                args: vec![v("a")],
                kwargs: vec![KwArg {
                    name: "k".to_owned(),
                    value: v("v"),
                }],
            },
            "  %r = dyn.call %f, [%a], [k = %v] -> dynamic @1:1",
        ),
        performs(Op::Print { operand: v("v") }, "  print %v @1:1"),
        // 4.11 Dynamic operations
        defines_typed(
            Type::Dynamic,
            Op::DynBinop {
                op: OperatorCode::Mul,
                lhs: v("a"),
                rhs: v("b"),
            },
            "  %r = dyn.binop AZOP_MUL %a, %b -> dynamic @1:1",
        ),
        defines_typed(
            Type::Dynamic,
            Op::DynUnop {
                op: OperatorCode::Neg,
                operand: v("a"),
            },
            "  %r = dyn.unop AZOP_NEG %a -> dynamic @1:1",
        ),
    ];
    let opcodes = [
        // 4.5, integer arithmetic; `band`, `bor` and `bxor` are also the row
        // of 4.6 on two `bool`
        (BinaryOp::IAdd, "iadd"),
        (BinaryOp::ISub, "isub"),
        (BinaryOp::IMul, "imul"),
        (BinaryOp::BAnd, "band"),
        (BinaryOp::BOr, "bor"),
        (BinaryOp::BXor, "bxor"),
        // 4.6, booleans
        (BinaryOp::BEq, "beq"),
        (BinaryOp::BNe, "bne"),
        // 4.7, float arithmetic
        (BinaryOp::FAdd, "fadd"),
        (BinaryOp::FSub, "fsub"),
        (BinaryOp::FMul, "fmul"),
        (BinaryOp::FPow, "fpow"),
        (BinaryOp::FDiv, "fdiv"),
        (BinaryOp::FFloorDiv, "ffloor_div"),
        (BinaryOp::FMod, "fmod"),
        // 4.8, comparisons
        (BinaryOp::IEq, "ieq"),
        (BinaryOp::INe, "ine"),
        (BinaryOp::ILt, "ilt"),
        (BinaryOp::ILe, "ile"),
        (BinaryOp::IGt, "igt"),
        (BinaryOp::IGe, "ige"),
        (BinaryOp::FEq, "feq"),
        (BinaryOp::FNe, "fne"),
        (BinaryOp::FLt, "flt"),
        (BinaryOp::FLe, "fle"),
        (BinaryOp::FGt, "fgt"),
        (BinaryOp::FGe, "fge"),
        (BinaryOp::SEq, "seq"),
        (BinaryOp::SNe, "sne"),
        (BinaryOp::SLt, "slt"),
        (BinaryOp::SLe, "sle"),
        (BinaryOp::SGt, "sgt"),
        (BinaryOp::SGe, "sge"),
    ];
    for (op, name) in opcodes {
        cases.push(defines(binary(op), &format!("  %r = {name} %a, %b @1:1")));
    }
    // 4.16 The class forms (AZ-0158): a class object with and without a base,
    // an instance, a read attribute, a stored attribute and a method call.
    cases.push(defines_typed(
        Type::Dynamic,
        Op::ClassNew {
            class: ClassName::from("Point"),
            base: None,
        },
        "  %r = class.new @Point -> dynamic @1:1",
    ));
    cases.push(defines_typed(
        Type::Dynamic,
        Op::ClassNew {
            class: ClassName::from("Dog"),
            base: Some(v("b")),
        },
        "  %r = class.new @Dog, [%b] -> dynamic @1:1",
    ));
    cases.push(defines_typed(
        Type::Dynamic,
        Op::InstanceNew {
            class: v("c"),
            args: vec![v("a"), v("b")],
        },
        "  %r = instance.new %c, [%a, %b] -> dynamic @1:1",
    ));
    cases.push(defines_typed(
        Type::Dynamic,
        Op::InstanceGet {
            instance: v("p"),
            name: "x".to_owned(),
        },
        "  %r = instance.get %p, \"x\" -> dynamic @1:1",
    ));
    cases.push(performs(
        Op::InstanceSet {
            instance: v("p"),
            name: "x".to_owned(),
            value: v("v"),
        },
        "  instance.set %p, \"x\", %v @1:1",
    ));
    cases.push(defines_typed(
        Type::Dynamic,
        Op::InstanceCall {
            instance: v("p"),
            name: "sum".to_owned(),
            args: vec![v("a")],
        },
        "  %r = instance.call %p, \"sum\", [%a] -> dynamic @1:1",
    ));
    cases
}

fn terminator_cases() -> Vec<(Terminator, String)> {
    vec![
        // 4.9 Control flow
        (
            Terminator::Jump {
                target: Label::from("b"),
                args: vec![v("a"), v("b")],
                loc: AT,
            },
            "  jump b(%a, %b) @1:1".to_owned(),
        ),
        (
            Terminator::Jump {
                target: Label::from("b"),
                args: vec![],
                loc: AT,
            },
            "  jump b() @1:1".to_owned(),
        ),
        (
            Terminator::Br {
                cond: v("c"),
                then_edge: edge("b1", &["a"]),
                else_edge: edge("b2", &[]),
                loc: AT,
            },
            "  br %c, b1(%a), b2() @1:1".to_owned(),
        ),
        (
            Terminator::Ret {
                value: Some(v("v")),
                loc: AT,
            },
            "  ret %v @1:1".to_owned(),
        ),
        (
            Terminator::Ret {
                value: None,
                loc: AT,
            },
            "  ret @1:1".to_owned(),
        ),
        (Terminator::RetErr, "  ret_err".to_owned()),
        // 4.12 Raising a runtime error
        (
            Terminator::Raise {
                code: ErrorCode::NotCallable,
                loc: AT,
            },
            "  raise AZ_ERR_NOT_CALLABLE => err() @1:1".to_owned(),
        ),
        (
            Terminator::RaiseType {
                op: OperatorCode::Mul,
                lhs: v("a"),
                rhs: Some(v("b")),
                loc: AT,
            },
            "  raise.type AZOP_MUL %a, %b => err() @1:1".to_owned(),
        ),
        (
            Terminator::RaiseType {
                op: OperatorCode::Neg,
                lhs: v("a"),
                rhs: None,
                loc: AT,
            },
            "  raise.type AZOP_NEG %a => err() @1:1".to_owned(),
        ),
        (
            Terminator::RaiseUndefined {
                name: "x".to_owned(),
                loc: AT,
            },
            "  raise.undefined \"x\" => err() @1:1".to_owned(),
        ),
        (
            Terminator::RaiseErr {
                code: v("c"),
                text: v("e"),
                loc: AT,
            },
            "  raise.err %c, %e => err() @1:1".to_owned(),
        ),
        (
            Terminator::RaiseValue {
                value: v("v"),
                loc: AT,
            },
            "  raise.value %v => err() @1:1".to_owned(),
        ),
    ]
}

fn edge(target: &str, args: &[&str]) -> Edge {
    Edge {
        target: Label::from(target),
        args: args.iter().map(|name| v(name)).collect(),
    }
}

/// One instruction of a listing: its result, its written result type, its
/// operation and the location of its line.
fn i(result: Option<&str>, ty: Option<Type>, op: Op, line: u32, column: u32) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(line, column),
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

/// The error block every function of the listings ends with.
fn err() -> Block {
    block("err", vec![], vec![], Terminator::RetErr)
}

const LISTING_6_2: &str = "; Azro Typed IR, slice 0, module example
mod $twice = slot dynamic                       ; function names are module-level bindings

fn @twice(%n: dynamic) -> dynamic @1:1 {
entry(%n: dynamic):
  %two = const.int 2 @2:16
  %twob = box %two -> dynamic @2:16
  %r = dyn.binop AZOP_MUL %n, %twob -> dynamic @2:14
  ret %r @2:5
err():
  ret_err
}

fn @module() -> none @4:1 {
entry():
  %t = load.global $twice -> dynamic @4:3
  %a = const.int 21 @4:9
  %ab = box %a -> dynamic @4:9
  %v = dyn.call %t, [%ab] -> dynamic @4:3
  print %v @4:1
  ret @4:1
err():
  ret_err
}
";

fn listing_6_2_module() -> Module {
    let twice = Function {
        name: FnName::from("twice"),
        params: vec![Param {
            name: v("n"),
            ty: Type::Dynamic,
        }],
        result: Type::Dynamic,
        loc: Some(at(1, 1)),
        slots: vec![],
        blocks: vec![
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
    };
    let module_body = Function {
        name: FnName::from("module"),
        params: vec![],
        result: Type::None,
        loc: Some(at(4, 1)),
        slots: vec![],
        blocks: vec![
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
    };
    Module {
        classes: Vec::new(),
        name: "example".to_owned(),
        slots: vec![SlotDecl {
            name: s("twice"),
            comment: Some("function names are module-level bindings".to_owned()),
        }],
        functions: vec![twice, module_body],
    }
}

const LISTING_6_3: &str = "fn @module() -> none @1:1 {
entry():
  %f = const.bool false @1:7
  %fb = box %f -> union(int, bool) @1:7
  br %f, rhs(), join(%fb) @1:9
rhs():
  %one = const.int 1 @1:14
  %zero = const.int 0 @1:19
  %q = ifloor_div %one, %zero -> int @1:16
  %qb = box %q -> union(int, bool) @1:14
  jump join(%qb) @1:9
join(%v: union(int, bool)):
  print %v @1:1
  ret @1:1
err():
  ret_err
}
";

fn listing_6_3_function() -> Function {
    let union = || Type::Union(vec![Type::Int, Type::Bool]);
    Function {
        name: FnName::from("module"),
        params: vec![],
        result: Type::None,
        loc: Some(at(1, 1)),
        slots: vec![],
        blocks: vec![
            block(
                "entry",
                vec![],
                vec![
                    i(Some("f"), None, Op::ConstBool(false), 1, 7),
                    i(Some("fb"), Some(union()), Op::Box { operand: v("f") }, 1, 7),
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
                        Some(union()),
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
                vec![Param {
                    name: v("v"),
                    ty: union(),
                }],
                vec![i(None, None, Op::Print { operand: v("v") }, 1, 1)],
                Terminator::Ret {
                    value: None,
                    loc: at(1, 1),
                },
            ),
            err(),
        ],
    }
}

#[test]
fn every_instruction_row_prints_its_line() {
    let cases = instruction_cases();
    for (index, (instruction, expected)) in cases.iter().enumerate() {
        assert_eq!(
            print_instruction(instruction),
            format!("{expected}\n"),
            "case {index}: {instruction:?}"
        );
    }
    assert_eq!(cases.len(), INSTRUCTION_CASES);
}

#[test]
fn every_terminator_row_prints_its_line() {
    let cases = terminator_cases();
    for (terminator, expected) in &cases {
        assert_eq!(
            print_terminator(terminator),
            format!("{expected}\n"),
            "{terminator:?}"
        );
    }
    assert_eq!(cases.len(), TERMINATOR_CASES);
}

#[test]
fn listing_6_2_is_printed_character_for_character() {
    assert_eq!(print_module(&listing_6_2_module()), LISTING_6_2);
}

#[test]
fn listing_6_3_is_printed_character_for_character() {
    assert_eq!(print_function(&listing_6_3_function()), LISTING_6_3);
}

#[test]
fn function_with_parameters() {
    let function = Function {
        name: FnName::from("add"),
        params: vec![
            Param {
                name: v("a"),
                ty: Type::Int,
            },
            Param {
                name: v("b"),
                ty: Type::Int,
            },
        ],
        result: Type::Int,
        loc: Some(at(3, 1)),
        slots: vec![SlotDecl {
            name: s("tmp"),
            comment: None,
        }],
        blocks: vec![block(
            "entry",
            vec![],
            vec![],
            Terminator::Ret {
                value: Some(v("a")),
                loc: at(3, 8),
            },
        )],
    };
    assert_eq!(
        print_function(&function),
        "fn @add(%a: int, %b: int) -> int @3:1 {\n\
         $tmp = slot dynamic\n\
         entry(%a: int, %b: int):\n\
         \x20 ret %a @3:8\n\
         }\n"
    );
}

#[test]
fn block_with_parameters() {
    let join = block(
        "join",
        vec![Param {
            name: v("v"),
            ty: Type::Union(vec![Type::Int, Type::Bool]),
        }],
        vec![i(None, None, Op::Print { operand: v("v") }, 1, 1)],
        Terminator::Ret {
            value: None,
            loc: at(1, 1),
        },
    );
    assert_eq!(
        print_block(&join),
        "join(%v: union(int, bool)):\n\
         \x20 print %v @1:1\n\
         \x20 ret @1:1\n"
    );
}

#[test]
fn module_slot() {
    let module = Module {
        classes: Vec::new(),
        name: "m".to_owned(),
        slots: vec![SlotDecl {
            name: s("x"),
            comment: None,
        }],
        functions: vec![],
    };
    assert_eq!(
        print_module(&module),
        "; Azro Typed IR, slice 0, module m\nmod $x = slot dynamic\n"
    );
}

#[test]
fn location() {
    assert_eq!(at(12, 3).to_string(), "@12:3");
}

#[test]
fn type_spellings() {
    let spellings = [
        (Type::Int, "int"),
        (Type::Float, "float"),
        (Type::Bool, "bool"),
        (Type::Str, "str"),
        (Type::None, "none"),
        (Type::Function, "function"),
        (
            Type::Union(vec![Type::Int, Type::Float]),
            "union(int, float)",
        ),
        (Type::Dynamic, "dynamic"),
    ];
    for (ty, text) in spellings {
        assert_eq!(ty.to_string(), text);
    }
}

#[test]
fn code_names() {
    assert_eq!(Kind::StrStatic.to_string(), "AZVK_STR_STATIC");
    assert_eq!(Kind::Invalid.to_string(), "AZVK_INVALID");
    assert_eq!(OperatorCode::FloorDiv.to_string(), "AZOP_FLOORDIV");
    assert_eq!(OperatorCode::BitNot.to_string(), "AZOP_BITNOT");
    assert_eq!(
        ErrorCode::IntDivOverflow.to_string(),
        "AZ_ERR_INT_DIV_OVERFLOW"
    );
    assert_eq!(
        ErrorCode::UndefinedName.to_string(),
        "AZ_ERR_UNDEFINED_NAME"
    );
}

#[test]
fn literals_outside_the_listings() {
    let constant = |op| Instruction {
        result: Some(v("r")),
        ty: None,
        op,
        loc: AT,
    };
    assert_eq!(
        print_instruction(&constant(Op::ConstFloat(1.0))),
        "  %r = const.float 1.0 @1:1\n"
    );
    assert_eq!(
        print_instruction(&constant(Op::ConstFloat(f64::INFINITY))),
        "  %r = const.float inf @1:1\n"
    );
    assert_eq!(
        print_instruction(&constant(Op::ConstFloat(f64::NEG_INFINITY))),
        "  %r = const.float -inf @1:1\n"
    );
    assert_eq!(
        print_instruction(&constant(Op::ConstFloat(f64::NAN))),
        "  %r = const.float nan @1:1\n"
    );
    assert_eq!(
        print_instruction(&constant(Op::ConstStr("a\"b\\c\n\u{1}".to_owned()))),
        "  %r = const.str \"a\\\"b\\\\c\\n\\u{1}\" @1:1\n"
    );
}
