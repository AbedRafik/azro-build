//! The list forms of the Typed IR (AZ-0099, slice 4b; the plan of the
//! managed collections, section 4): `list.new`, `list.len`, `list.get`,
//! `list.set` and `list.append` print as written, verify in a function with
//! its `err` block, and are refused by V13 when the list, an element or the
//! stored value is not a box, or when the index is neither an `int` nor a
//! box (a `bool` index included: the lowering checks a box through R16 and
//! takes an `int` as it is, nothing else).

use azro_ir::printer::print_instruction;
use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc, Terminator, Type,
    ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// The box `%result` of the integer `%operand`: `box %operand -> dynamic`.
fn boxed(result: &str, operand: &str) -> Instruction {
    ins(
        Some(result),
        Some(Type::Dynamic),
        Op::Box {
            operand: v(operand),
        },
    )
}

/// A function holding `instrs` in its entry block, with an `err` block when
/// `with_err`, and the module holding it.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        },
    }];
    if with_err {
        blocks.push(Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Module {
        classes: Vec::new(),
        name: "lists".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::from("module"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }],
    }
}

fn int(name: &str) -> Instruction {
    ins(Some(name), None, Op::ConstInt(1))
}

/// Two boxes `%a` and `%b`, built from an integer each, and the integer
/// `%i` of an index.
fn setup() -> Vec<Instruction> {
    vec![
        int("k1"),
        boxed("a", "k1"),
        int("k2"),
        boxed("b", "k2"),
        int("i"),
    ]
}

fn the_forms_print_as_written() {
    let forms = [
        (
            ins(
                Some("l"),
                Some(Type::Dynamic),
                Op::ListNew {
                    elements: vec![v("a"), v("b")],
                },
            ),
            "%l = list.new [%a, %b] -> dynamic",
        ),
        (
            ins(Some("n"), Some(Type::Int), Op::ListLen { list: v("l") }),
            "%n = list.len %l -> int",
        ),
        (
            ins(
                Some("e"),
                Some(Type::Dynamic),
                Op::ListGet {
                    list: v("l"),
                    index: v("i"),
                },
            ),
            "%e = list.get %l, %i -> dynamic",
        ),
        (
            ins(
                None,
                None,
                Op::ListSet {
                    list: v("l"),
                    index: v("i"),
                    value: v("a"),
                },
            ),
            "list.set %l, %i, %a",
        ),
        (
            ins(
                None,
                None,
                Op::ListAppend {
                    list: v("l"),
                    value: v("b"),
                },
            ),
            "list.append %l, %b",
        ),
        (
            ins(
                Some("empty"),
                Some(Type::Dynamic),
                Op::ListNew { elements: vec![] },
            ),
            "%empty = list.new [] -> dynamic",
        ),
    ];
    for (instruction, expected) in forms {
        let line = print_instruction(&instruction);
        assert!(
            line.trim().starts_with(expected),
            "{line:?} vs {expected:?}"
        );
    }
}

#[test]
fn the_five_forms_print_as_written() {
    the_forms_print_as_written();
}

#[test]
fn the_five_forms_verify_with_an_err_block() {
    let mut instrs = setup();
    instrs.extend([
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew {
                elements: vec![v("a"), v("b")],
            },
        ),
        ins(Some("n"), Some(Type::Int), Op::ListLen { list: v("l") }),
        ins(
            Some("e"),
            Some(Type::Dynamic),
            Op::ListGet {
                list: v("l"),
                index: v("n"),
            },
        ),
        ins(
            None,
            None,
            Op::ListSet {
                list: v("l"),
                index: v("i"),
                value: v("e"),
            },
        ),
        ins(
            None,
            None,
            Op::ListAppend {
                list: v("l"),
                value: v("b"),
            },
        ),
    ]);
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
    // The read of a list is a box: it indexes, stores and appends too.
    let mut instrs = setup();
    instrs.extend([
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew { elements: vec![] },
        ),
        ins(
            Some("e"),
            Some(Type::Dynamic),
            Op::ListGet {
                list: v("l"),
                index: v("i"),
            },
        ),
        ins(Some("n"), Some(Type::Int), Op::ListLen { list: v("e") }),
    ]);
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
}

#[test]
fn a_function_without_its_err_block_is_refused_by_v6() {
    let instrs = vec![
        int("k"),
        boxed("a", "k"),
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew {
                elements: vec![v("a")],
            },
        ),
    ];
    let error = verify_module(&module_of(instrs, false)).expect_err("the err block is required");
    assert_eq!(error.id, "V6");
}

fn refused(instrs: Vec<Instruction>) -> VerifierError {
    verify_module(&module_of(instrs, true)).expect_err("the module is refused")
}

#[test]
fn a_list_that_is_not_a_box_is_refused_by_v13() {
    for op in [
        Op::ListLen { list: v("i") },
        Op::ListGet {
            list: v("i"),
            index: v("i"),
        },
        Op::ListSet {
            list: v("i"),
            index: v("i"),
            value: v("a"),
        },
        Op::ListAppend {
            list: v("i"),
            value: v("a"),
        },
    ] {
        // A store and an append define nothing (R1 runs before V13).
        let result = if matches!(op, Op::ListSet { .. } | Op::ListAppend { .. }) {
            None
        } else {
            Some("x")
        };
        let error = refused(vec![
            int("k"),
            boxed("a", "k"),
            int("i"),
            ins(result, None, op),
        ]);
        assert_eq!(error.id, "V13", "{error}");
        assert!(error.message.contains("the list"), "{error}");
    }
}

#[test]
fn an_element_or_a_value_that_is_not_a_box_is_refused_by_v13() {
    for op in [
        Op::ListNew {
            elements: vec![v("a"), v("i")],
        },
        Op::ListSet {
            list: v("a"),
            index: v("i"),
            value: v("i"),
        },
        Op::ListAppend {
            list: v("a"),
            value: v("i"),
        },
    ] {
        // A store and an append define nothing (R1 runs before V13).
        let result = if matches!(op, Op::ListSet { .. } | Op::ListAppend { .. }) {
            None
        } else {
            Some("x")
        };
        let error = refused(vec![
            int("k"),
            boxed("a", "k"),
            int("i"),
            ins(result, None, op),
        ]);
        assert_eq!(error.id, "V13", "{error}");
    }
}

#[test]
fn an_index_that_is_neither_int_nor_a_box_is_refused_by_v13() {
    let text = ins(Some("s"), Some(Type::Str), Op::ConstStr("index".to_owned()));
    for op in [
        Op::ListGet {
            list: v("a"),
            index: v("s"),
        },
        Op::ListSet {
            list: v("a"),
            index: v("s"),
            value: v("a"),
        },
    ] {
        // A store and an append define nothing (R1 runs before V13).
        let result = if matches!(op, Op::ListSet { .. } | Op::ListAppend { .. }) {
            None
        } else {
            Some("x")
        };
        let error = refused(vec![
            int("k"),
            boxed("a", "k"),
            text.clone(),
            ins(result, None, op),
        ]);
        assert_eq!(error.id, "V13", "{error}");
        assert!(error.message.contains("operand 1"), "{error}");
    }
}

/// The index of a read or of a store is an `int` or a box (C2 of VERIFY-41):
/// a `bool` is refused by V13, since the lowering takes an `int` as it is
/// and checks anything else as a box through R16, and a `bool` is no box.
/// The translation boxes a `bool` index itself, so the module comes from a
/// hand-built function.
#[test]
fn a_bool_index_is_refused_by_v13() {
    let boolean = ins(Some("flag"), None, Op::ConstBool(true));
    for op in [
        Op::ListGet {
            list: v("a"),
            index: v("flag"),
        },
        Op::ListSet {
            list: v("a"),
            index: v("flag"),
            value: v("a"),
        },
    ] {
        let result = if matches!(op, Op::ListSet { .. } | Op::ListAppend { .. }) {
            None
        } else {
            Some("x")
        };
        let error = refused(vec![
            int("k"),
            boxed("a", "k"),
            boolean.clone(),
            ins(result, None, op),
        ]);
        assert_eq!(error.id, "V13", "{error}");
        assert!(error.message.contains("operand 1"), "{error}");
        assert!(error.message.contains("bool"), "{error}");
    }
    // An `int` and a box are the two admitted indexes.
    let instrs = vec![
        int("k"),
        boxed("a", "k"),
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew {
                elements: vec![v("a")],
            },
        ),
        ins(Some("n"), Some(Type::Int), Op::ConstInt(0)),
        ins(
            Some("e"),
            Some(Type::Dynamic),
            Op::ListGet {
                list: v("l"),
                index: v("n"),
            },
        ),
        ins(
            Some("f"),
            Some(Type::Dynamic),
            Op::ListGet {
                list: v("l"),
                index: v("a"),
            },
        ),
    ];
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
}

#[test]
fn a_written_result_type_other_than_the_row_is_refused_by_r1() {
    let error = refused(vec![
        int("k"),
        boxed("a", "k"),
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew { elements: vec![] },
        ),
        ins(Some("n"), Some(Type::Dynamic), Op::ListLen { list: v("l") }),
    ]);
    assert_eq!(error.id, "R1", "{error}");
}

#[test]
fn a_store_and_an_append_define_no_value() {
    let error = refused(vec![
        int("k"),
        boxed("a", "k"),
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew { elements: vec![] },
        ),
        ins(
            Some("x"),
            None,
            Op::ListAppend {
                list: v("l"),
                value: v("a"),
            },
        ),
    ]);
    assert_eq!(error.id, "R1", "{error}");
}

/// The module of a call of the function `callee`, which takes one parameter
/// of type `param` (a parameter of type `dynamic` is annotated `list` by the
/// source), with `argument` for its parameter. The call raises, so the module
/// function has an `err` block.
fn call_module(callee: &str, param: Type, argument: Instruction) -> Module {
    let mut ir = module_of(
        vec![
            int("k"),
            argument,
            ins(
                Some("r"),
                Some(Type::None),
                Op::Call {
                    callee: FnName::from(callee),
                    args: vec![v("arg")],
                    catch: None,
                },
            ),
        ],
        true,
    );
    ir.functions.push(Function {
        name: FnName::from(callee),
        params: vec![Param {
            name: v("p"),
            ty: param,
        }],
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::Ret {
                value: None,
                loc: SourceLoc::new(1, 1),
            },
        }],
    });
    ir
}

/// A bare scalar passed to a parameter of type `dynamic` is refused by V2
/// with a type error (VERIFY-49, F2): before, the verifier admitted it and
/// the lowering boxed it on the way to a service that refused the box at run
/// time with an internal error. A box is admitted for that parameter, and a
/// scalar stays admitted for a scalar parameter and for a union that holds
/// its type.
#[test]
fn a_scalar_passed_to_a_box_parameter_is_refused_by_v2() {
    let error = verify_module(&call_module("push", Type::Dynamic, int("arg")))
        .expect_err("a bare scalar is refused for a box parameter");
    assert_eq!(error.id, "V2", "{error}");
    assert_eq!(error.position, "@module/entry/2", "{error}");
    assert!(
        error.message.contains("argument 1 of @push")
            && error.message.contains("expected list or dict, got int"),
        "{error}"
    );
    verify_module(&call_module("push", Type::Dynamic, boxed("arg", "k")))
        .unwrap_or_else(|report| panic!("a box is admitted for a box parameter: {report}"));
    verify_module(&call_module("h", Type::Int, int("arg")))
        .unwrap_or_else(|report| panic!("a scalar is admitted for a scalar parameter: {report}"));
    verify_module(&call_module(
        "u",
        Type::Union(vec![Type::Int, Type::Str]),
        int("arg"),
    ))
    .unwrap_or_else(|report| {
        panic!("a scalar is admitted for a union that holds its type: {report}")
    });
}
