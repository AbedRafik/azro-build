//! The built-in `print` of slice 0 in the Typed IR (`TYPED_IR.md`, 4.10):
//! the instruction `print %v` of a box, and no function of any module. The
//! verifier types it like any other instruction (R1, R5 and V6), and it
//! refuses `call @print` as it refuses `call @undefined`, because neither
//! names a function of the module (V2): no name is special-cased there. A
//! function of a module which happens to be named `print` is a function like
//! any other: its calls are checked against its signature.

use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc, Terminator, Type,
    ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn at() -> SourceLoc {
    SourceLoc::new(1, 1)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(),
    }
}

fn err_block() -> Block {
    Block {
        label: Label::from("err"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    }
}

/// A function which holds `instrs` in its entry block, ends with `ret %v`
/// when `value` is given and with `ret` otherwise, and has an `err` block
/// when `with_err`.
fn function_of(
    name: &str,
    params: Vec<Param>,
    result: Type,
    instrs: Vec<Instruction>,
    value: Option<&str>,
    with_err: bool,
) -> Function {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: value.map(v),
            loc: at(),
        },
    }];
    if with_err {
        blocks.push(err_block());
    }
    Function {
        name: FnName::from(name),
        params,
        result,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// A module of one function `@f() -> none` which holds `instrs`.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    Module {
        classes: Vec::new(),
        name: "print".to_owned(),
        slots: Vec::new(),
        functions: vec![function_of(
            "f",
            Vec::new(),
            Type::None,
            instrs,
            None,
            with_err,
        )],
    }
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

fn printed(operand: &str) -> Instruction {
    ins(
        None,
        None,
        Op::Print {
            operand: v(operand),
        },
    )
}

fn failure(id: &'static str, name: &'static str, position: &str, message: &str) -> VerifierError {
    VerifierError {
        id,
        name,
        position: position.to_owned(),
        message: message.to_owned(),
    }
}

/// The constants of the five value kinds of the slice.
fn kinds() -> Vec<Op> {
    vec![
        Op::ConstInt(1),
        Op::ConstFloat(2.5),
        Op::ConstBool(true),
        Op::ConstStr("héllo".to_owned()),
        Op::ConstNone,
    ]
}

#[test]
fn a_print_of_a_box_of_each_value_kind_of_the_slice_is_valid() {
    for constant in kinds() {
        let module = module_of(
            vec![
                ins(Some("a"), None, constant.clone()),
                boxed("b", "a", Type::Dynamic),
                printed("b"),
            ],
            true,
        );
        assert_eq!(verify_module(&module), Ok(()), "{constant:?}");
    }
}

#[test]
fn a_print_of_a_union_box_is_valid() {
    let module = module_of(
        vec![
            ins(Some("a"), None, Op::ConstInt(1)),
            boxed("b", "a", Type::Union(vec![Type::Int, Type::Str])),
            printed("b"),
        ],
        true,
    );
    assert_eq!(verify_module(&module), Ok(()));
}

#[test]
fn a_print_of_a_value_which_is_not_a_box_is_refused_by_operand_kinds() {
    // R5: the operand of `print` is a box; the verifier names the type got.
    for (constant, ty) in [
        (Op::ConstInt(1), "int"),
        (Op::ConstFloat(2.5), "float"),
        (Op::ConstBool(true), "bool"),
        (Op::ConstStr("héllo".to_owned()), "str"),
        (Op::ConstNone, "none"),
    ] {
        let module = module_of(
            vec![ins(Some("a"), None, constant.clone()), printed("a")],
            true,
        );
        assert_eq!(
            verify_module(&module),
            Err(failure(
                "R5",
                "operand kinds",
                "@f/entry/1",
                &format!("print takes a box, union(...) or dynamic for operand 1 and got {ty}"),
            )),
            "{constant:?}"
        );
    }
}

#[test]
fn a_print_which_defines_a_value_or_writes_a_type_is_refused_by_written_result_types() {
    // R1: `print` defines none and its row has no result.
    let defines = module_of(
        vec![
            ins(Some("a"), None, Op::ConstInt(1)),
            boxed("b", "a", Type::Dynamic),
            ins(Some("r"), None, Op::Print { operand: v("b") }),
        ],
        true,
    );
    assert_eq!(
        verify_module(&defines),
        Err(failure(
            "R1",
            "written result type",
            "@f/entry/2",
            "print defines %r and its row has no result",
        ))
    );
    let typed = module_of(
        vec![
            ins(Some("a"), None, Op::ConstInt(1)),
            boxed("b", "a", Type::Dynamic),
            ins(None, Some(Type::None), Op::Print { operand: v("b") }),
        ],
        true,
    );
    assert_eq!(
        verify_module(&typed),
        Err(failure(
            "R1",
            "written result type",
            "@f/entry/2",
            "print writes the result type none and its row has no result",
        ))
    );
}

#[test]
fn a_print_without_an_err_block_is_refused_by_the_error_block() {
    // V6: `print` raises, so its function has an `err` block.
    let module = module_of(
        vec![
            ins(Some("a"), None, Op::ConstInt(1)),
            boxed("b", "a", Type::Dynamic),
            printed("b"),
        ],
        false,
    );
    assert_eq!(
        verify_module(&module),
        Err(failure(
            "V6",
            "error block",
            "@f/entry/2",
            "@f has a raising instruction, print and no err block",
        ))
    );
}

#[test]
fn call_at_print_and_call_at_undefined_are_refused_as_unresolved() {
    // V2: the callee of a `call` is a function of the module. `print` is an
    // instruction, and no function named `print` is declared: the call is
    // refused like the call of any name which is not a function.
    for callee in ["print", "undefined"] {
        let call = ins(
            Some("r"),
            Some(Type::None),
            Op::Call {
                callee: FnName::from(callee),
                args: vec![v("a")],
                catch: None,
            },
        );
        let module = module_of(vec![ins(Some("a"), None, Op::ConstInt(1)), call], true);
        assert_eq!(
            verify_module(&module),
            Err(failure(
                "V2",
                "operand types",
                "@f/entry/1",
                &format!("call names @{callee}, which is not a function of the module"),
            )),
            "{callee}"
        );
    }
}

#[test]
fn a_call_of_a_function_named_print_is_checked_against_its_signature() {
    // A function of the module named `print` is a function like any other:
    // the verifier checks the number and the types of the arguments and the
    // written result type against its declaration, never its name.
    let print = function_of(
        "print",
        vec![Param {
            name: v("x"),
            ty: Type::Int,
        }],
        Type::Int,
        Vec::new(),
        Some("x"),
        false,
    );
    let calls = |arg: Instruction, args: Vec<ValueId>, written: Type| Module {
        classes: Vec::new(),
        name: "print".to_owned(),
        slots: Vec::new(),
        functions: vec![
            print.clone(),
            function_of(
                "f",
                Vec::new(),
                Type::None,
                vec![
                    arg,
                    ins(
                        Some("r"),
                        Some(written),
                        Op::Call {
                            callee: FnName::from("print"),
                            args,
                            catch: None,
                        },
                    ),
                ],
                None,
                true,
            ),
        ],
    };
    let int = ins(Some("a"), None, Op::ConstInt(1));
    let valid = calls(int.clone(), vec![v("a")], Type::Int);
    assert_eq!(verify_module(&valid), Ok(()));

    let wrong_type = calls(
        ins(Some("a"), None, Op::ConstFloat(2.5)),
        vec![v("a")],
        Type::Int,
    );
    assert_eq!(
        verify_module(&wrong_type),
        Err(failure(
            "V2",
            "operand types",
            "@f/entry/1",
            "call needs int for argument 1 and got float",
        ))
    );
    let wrong_arity = calls(int.clone(), Vec::new(), Type::Int);
    assert_eq!(
        verify_module(&wrong_arity),
        Err(failure(
            "V2",
            "operand types",
            "@f/entry/1",
            "call passes 0 argument(s) and @print takes 1 parameter(s)",
        ))
    );
    let wrong_result = calls(int, vec![v("a")], Type::None);
    assert_eq!(
        verify_module(&wrong_result),
        Err(failure(
            "V2",
            "operand types",
            "@f/entry/1",
            "call declares the result type none and @print returns int",
        ))
    );
}
