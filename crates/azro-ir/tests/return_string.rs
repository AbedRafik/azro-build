//! The contract of a computed string returned where a `str` is expected
//! (AZ-0199; the decision (554); AZ-0140 on the return edge): the verifier
//! admits an actual `dynamic` at a `ret` when the result is `str` and the
//! string analysis of the function proves the value a string box (V7), and
//! refuses it otherwise. A hand-over through a block parameter typed `str`
//! stays refused (V5): a computed string crosses a function boundary only as
//! the result of a function.
//!
//! The Typed IR is hand-built, in the shape the typed frontend builds a
//! concatenation and a call.

use azro_ir::verify::verify_module;
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, OperatorCode, Param, SourceLoc,
    Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::new(name.to_owned())
}

fn i(result: &str, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: Some(v(result)),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

fn str_literal(name: &str, text: &str) -> Instruction {
    i(name, None, Op::ConstStr(text.to_owned()))
}

fn boxed(result: &str, operand: &str) -> Instruction {
    i(
        result,
        Some(Type::Dynamic),
        Op::Box {
            operand: v(operand),
        },
    )
}

fn concat(result: &str, lhs: &str, rhs: &str) -> Instruction {
    i(
        result,
        Some(Type::Dynamic),
        Op::DynBinop {
            op: OperatorCode::Add,
            lhs: v(lhs),
            rhs: v(rhs),
        },
    )
}

fn call(result: &str, ty: Type, callee: &str) -> Instruction {
    i(
        result,
        Some(ty),
        Op::Call {
            callee: FnName::new(callee.to_owned()),
            args: Vec::new(),
            catch: None,
        },
    )
}

fn str_len(result: &str, string: &str) -> Instruction {
    i(result, Some(Type::Int), Op::StrLen { string: v(string) })
}

fn block(label: &str, params: Vec<Param>, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::new(label.to_owned()),
        params,
        instrs,
        term,
    }
}

fn ret(value: Option<&str>) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: SourceLoc::new(1, 1),
    }
}

const ERR: Terminator = Terminator::RetErr;

fn function(name: &str, params: Vec<Param>, result: Type, blocks: Vec<Block>) -> Function {
    Function {
        name: FnName::new(name.to_owned()),
        params,
        result,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// The `err` block a function with a raising instruction declares.
fn err_block() -> Block {
    block("err", Vec::new(), Vec::new(), ERR)
}

fn module_of(functions: Vec<Function>) -> Module {
    Module {
        name: "returned_string".to_owned(),
        slots: Vec::new(),
        functions,
        classes: Vec::new(),
    }
}

/// `@concat_str() -> str`: `"a" + "b"`, returned.
fn concat_str() -> Function {
    function(
        "concat_str",
        Vec::new(),
        Type::Str,
        vec![
            block(
                "entry",
                Vec::new(),
                vec![
                    str_literal("a", "a"),
                    str_literal("b", "b"),
                    boxed("ba", "a"),
                    boxed("bb", "b"),
                    concat("c", "ba", "bb"),
                ],
                ret(Some("c")),
            ),
            err_block(),
        ],
    )
}

/// `@greet(name: str) -> str`: `"Hello, " + name`, returned.
fn greet() -> Function {
    function(
        "greet",
        vec![Param {
            name: v("name"),
            ty: Type::Str,
        }],
        Type::Str,
        vec![
            block(
                "entry",
                Vec::new(),
                vec![
                    str_literal("hello", "Hello, "),
                    boxed("bh", "hello"),
                    boxed("bn", "name"),
                    concat("c", "bh", "bn"),
                ],
                ret(Some("c")),
            ),
            err_block(),
        ],
    )
}

/// `@show() -> str`: the `dynamic` result of a call of `@length`, returned;
/// `@length() -> dynamic`: the box of a length, which is no string box.
fn unproved() -> Module {
    module_of(vec![
        function(
            "show",
            Vec::new(),
            Type::Str,
            vec![
                block(
                    "entry",
                    Vec::new(),
                    vec![call("c", Type::Dynamic, "length")],
                    ret(Some("c")),
                ),
                err_block(),
            ],
        ),
        function(
            "length",
            Vec::new(),
            Type::Dynamic,
            vec![
                block(
                    "entry",
                    Vec::new(),
                    vec![str_literal("s", "abc"), str_len("n", "s"), boxed("b", "n")],
                    ret(Some("b")),
                ),
                err_block(),
            ],
        ),
    ])
}

/// `@hand() -> str`: the concatenation is handed to a block whose parameter
/// is typed `str`, which returns it.
fn hand_over() -> Module {
    module_of(vec![function(
        "hand",
        Vec::new(),
        Type::Str,
        vec![
            block(
                "entry",
                Vec::new(),
                vec![
                    str_literal("a", "a"),
                    str_literal("b", "b"),
                    boxed("ba", "a"),
                    boxed("bb", "b"),
                    concat("c", "ba", "bb"),
                ],
                Terminator::Jump {
                    target: Label::new("held".to_owned()),
                    args: vec![v("c")],
                    loc: SourceLoc::new(1, 1),
                },
            ),
            block(
                "held",
                vec![Param {
                    name: v("s"),
                    ty: Type::Str,
                }],
                Vec::new(),
                ret(Some("s")),
            ),
            err_block(),
        ],
    )])
}

#[test]
fn a_proved_string_box_is_returned_where_a_str_is_expected() {
    verify_module(&module_of(vec![concat_str(), greet()]))
        .expect("the boxes are proved at their `ret`");
}

#[test]
fn an_unproved_dynamic_at_a_ret_stays_refused_by_v7() {
    let error = format!(
        "{:?}",
        verify_module(&unproved()).expect_err("the box is not proved")
    );
    assert!(
        error.contains("V7") && error.contains("ret returns dynamic and @show returns str"),
        "{error}"
    );
}

#[test]
fn a_hand_over_through_a_block_parameter_stays_refused_by_v5() {
    let error = format!(
        "{:?}",
        verify_module(&hand_over()).expect_err("V5 keeps its rule")
    );
    assert!(
        error.contains("V5") && error.contains("block held takes str"),
        "{error}"
    );
}
