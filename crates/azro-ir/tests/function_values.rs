//! The forms of a function value (AZ-0066, slice 1): `fn.ref`, `list.map`
//! and `list.filter` print as written, verify in a function with its `err`
//! block, a `function` value is a box (the callee of a `dyn.call`, the
//! callback of the two forms, an argument of a parameter of type
//! `function`), and the verifier refuses by name a `fn.ref` of a function
//! that is not one of the module or of the module body, a written result
//! type other than `function`, a scalar callback, a scalar callee, and one
//! of the two forms without an `err` block. The module names the two forms
//! and the call through a value managed, and the new list of the two forms
//! a list box.

use azro_ir::kinds;
use azro_ir::managed::{is_managed_instruction, managed_functions};
use azro_ir::printer::print_instruction;
use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Kind, Label, Module, Op, Param, SourceLoc, Terminator,
    Type, ValueId,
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

fn ret() -> Terminator {
    Terminator::Ret {
        value: None,
        loc: SourceLoc::new(1, 1),
    }
}

/// A function `@g` of one parameter `x: int` returning an `int`.
fn callee() -> Function {
    Function {
        name: FnName::from("g"),
        params: vec![Param {
            name: v("x.p"),
            ty: Type::Int,
        }],
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: vec![],
            term: Terminator::Ret {
                value: Some(v("x.p")),
                loc: SourceLoc::new(2, 5),
            },
        }],
    }
}

/// The module body holding `instrs`, with an `err` block when `with_err`,
/// beside `@g`.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: ret(),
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
        name: "functions".to_owned(),
        slots: Vec::new(),
        functions: vec![
            callee(),
            Function {
                name: FnName::from("module"),
                params: Vec::new(),
                result: Type::None,
                loc: None,
                slots: Vec::new(),
                blocks,
            },
        ],
    }
}

/// `%f = fn.ref @g -> function`, `%k = const.int 1`, `%a = box %k` and a
/// list box `%l = list.new []`.
fn setup() -> Vec<Instruction> {
    vec![
        ins(
            Some("f"),
            Some(Type::Function),
            Op::FnRef {
                callee: FnName::from("g"),
            },
        ),
        ins(Some("k"), None, Op::ConstInt(1)),
        ins(Some("a"), Some(Type::Dynamic), Op::Box { operand: v("k") }),
        ins(
            Some("l"),
            Some(Type::Dynamic),
            Op::ListNew { elements: vec![] },
        ),
    ]
}

fn error_of(module: &Module) -> VerifierError {
    verify_module(module).expect_err("the verifier refuses the module")
}

#[test]
fn the_forms_print_as_written() {
    let forms = [
        (
            ins(
                Some("f"),
                Some(Type::Function),
                Op::FnRef {
                    callee: FnName::from("g"),
                },
            ),
            "%f = fn.ref @g -> function",
        ),
        (
            ins(
                Some("m"),
                Some(Type::Dynamic),
                Op::ListMap {
                    list: v("l"),
                    callback: v("f"),
                },
            ),
            "%m = list.map %l, %f -> dynamic",
        ),
        (
            ins(
                Some("e"),
                Some(Type::Dynamic),
                Op::ListFilter {
                    list: v("l"),
                    callback: v("f"),
                },
            ),
            "%e = list.filter %l, %f -> dynamic",
        ),
    ];
    for (instruction, text) in forms {
        assert_eq!(print_instruction(&instruction), format!("  {text} @1:1\n"));
    }
}

/// A function value is the callee of a `dyn.call`, the callback of the two
/// forms and an argument of a parameter of type `function`: the module
/// verifies with its `err` block.
#[test]
fn a_function_value_verifies_as_a_box() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("f"),
            args: vec![v("a")],
            kwargs: Vec::new(),
        },
    ));
    instrs.push(ins(
        Some("m"),
        Some(Type::Dynamic),
        Op::ListMap {
            list: v("l"),
            callback: v("r"),
        },
    ));
    instrs.push(ins(
        Some("e"),
        Some(Type::Dynamic),
        Op::ListFilter {
            list: v("m"),
            callback: v("f"),
        },
    ));
    // A call of a function whose parameter is a `function`: the argument is
    // the function value.
    let mut module = module_of(instrs, true);
    module.functions[0].params[0].ty = Type::Function;
    module.functions[0].result = Type::None;
    module.functions[0].blocks[0].term = ret();
    module.functions[1].blocks[0].instrs.push(ins(
        Some("n"),
        Some(Type::None),
        Op::Call {
            callee: FnName::from("g"),
            args: vec![v("f")],
            catch: None,
        },
    ));
    verify_module(&module).expect("the module verifies");
}

/// The module names the call through a value and the two forms managed: a
/// `mem explicit` function that holds one is refused by the translation and
/// by the lowering; a `fn.ref` creates no managed object.
#[test]
fn the_forms_of_a_callback_are_managed_instructions() {
    let [_, _, _, _, list_map, list_filter] = setup_with_every_form();
    assert!(is_managed_instruction(&list_map));
    assert!(is_managed_instruction(&list_filter));
    let call = ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("f"),
            args: vec![],
            kwargs: Vec::new(),
        },
    );
    assert!(is_managed_instruction(&call));
    let reference = ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("g"),
        },
    );
    assert!(!is_managed_instruction(&reference));
    // The new list of the two forms is a list box, as `list.new` builds one.
    assert_eq!(kinds::produced_kind(&list_map.op), Some(Kind::List));
    assert_eq!(kinds::produced_kind(&list_filter.op), Some(Kind::List));
    assert_eq!(kinds::produced_kind(&reference.op), None);
}

/// The forms of the setup followed by the two forms on the list.
fn setup_with_every_form() -> [Instruction; 6] {
    let mut instrs = setup();
    instrs.push(ins(
        Some("m"),
        Some(Type::Dynamic),
        Op::ListMap {
            list: v("l"),
            callback: v("f"),
        },
    ));
    instrs.push(ins(
        Some("e"),
        Some(Type::Dynamic),
        Op::ListFilter {
            list: v("l"),
            callback: v("f"),
        },
    ));
    let [a, b, c, d, e, f] = instrs.into_iter().collect::<Vec<_>>().try_into().unwrap();
    [a, b, c, d, e, f]
}

/// A function whose call path holds a `dyn.call` is managed, and so is its
/// caller.
#[test]
fn a_call_through_a_value_makes_the_function_managed() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("f"),
            args: vec![v("a")],
            kwargs: Vec::new(),
        },
    ));
    let module = module_of(instrs, true);
    let managed = managed_functions(&module.functions);
    assert!(managed.contains("module"));
    assert!(!managed.contains("g"));
}

#[test]
fn a_fn_ref_of_a_function_outside_the_module_is_refused() {
    let instrs = vec![ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("nowhere"),
        },
    )];
    let error = error_of(&module_of(instrs, false));
    assert_eq!(error.id, "V2");
    assert!(
        error
            .message
            .contains("fn.ref names @nowhere, which is not a function of the module"),
        "{error}"
    );
}

#[test]
fn a_fn_ref_of_the_module_body_is_refused() {
    let instrs = vec![ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("module"),
        },
    )];
    let error = error_of(&module_of(instrs, false));
    assert_eq!(error.id, "V2");
    assert!(
        error
            .message
            .contains("fn.ref names @module, the module body, which has no dynamic entry"),
        "{error}"
    );
}

#[test]
fn a_fn_ref_with_another_written_type_is_refused() {
    let instrs = vec![ins(
        Some("f"),
        Some(Type::Int),
        Op::FnRef {
            callee: FnName::from("g"),
        },
    )];
    let error = error_of(&module_of(instrs, false));
    assert_eq!(error.id, "R1");
    assert!(
        error
            .message
            .contains("writes the result type int and its row gives function"),
        "{error}"
    );
}

#[test]
fn a_scalar_callback_is_refused() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("m"),
        Some(Type::Dynamic),
        Op::ListMap {
            list: v("l"),
            callback: v("k"),
        },
    ));
    let error = error_of(&module_of(instrs, true));
    assert_eq!(error.id, "V13");
    assert!(
        error
            .message
            .contains("list.map takes a box for the callback and got int"),
        "{error}"
    );
}

#[test]
fn a_scalar_callee_of_a_dyn_call_is_refused() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("k"),
            args: vec![],
            kwargs: Vec::new(),
        },
    ));
    let error = error_of(&module_of(instrs, true));
    assert_eq!(error.id, "R5");
    assert!(
        error
            .message
            .contains("dyn.call takes a box, union(...) or dynamic for the callee and got int"),
        "{error}"
    );
}

#[test]
fn a_scalar_argument_of_a_dyn_call_is_refused() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("f"),
            args: vec![v("k")],
            kwargs: Vec::new(),
        },
    ));
    let error = error_of(&module_of(instrs, true));
    assert_eq!(error.id, "R5");
    assert!(
        error
            .message
            .contains("dyn.call takes a box, union(...) or dynamic for argument 1 and got int"),
        "{error}"
    );
}

#[test]
fn a_form_of_a_callback_needs_the_err_block() {
    // A function that receives its list as a parameter: the form is then
    // the one raising instruction of the function.
    let instrs = vec![
        ins(
            Some("f"),
            Some(Type::Function),
            Op::FnRef {
                callee: FnName::from("g"),
            },
        ),
        ins(
            Some("m"),
            Some(Type::Dynamic),
            Op::ListMap {
                list: v("l.p"),
                callback: v("f"),
            },
        ),
    ];
    let mut module = module_of(Vec::new(), false);
    module.functions.push(Function {
        name: FnName::from("h"),
        params: vec![Param {
            name: v("l.p"),
            ty: Type::Dynamic,
        }],
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs,
            term: ret(),
        }],
    });
    let error = error_of(&module);
    assert_eq!(error.id, "V6");
    assert!(
        error
            .message
            .contains("@h has a raising instruction, list.map and no err block"),
        "{error}"
    );
    // With its `err` block the function verifies.
    module.functions[2].blocks.push(Block {
        label: Label::from("err"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    });
    verify_module(&module).expect("the form raises towards the err block");
}

#[test]
fn a_fn_ref_needs_no_err_block() {
    let instrs = vec![
        ins(
            Some("f"),
            Some(Type::Function),
            Op::FnRef {
                callee: FnName::from("g"),
            },
        ),
        ins(None, None, Op::Print { operand: v("f") }),
    ];
    // The print raises; a function holding the reference alone does not.
    let mut module = module_of(instrs[..1].to_vec(), false);
    verify_module(&module).expect("a function value raises nothing");
    // A function value is printed as a box: the print takes it as its
    // operand, towards the `err` block the print needs.
    module.functions[1].blocks[0].instrs = instrs;
    module.functions[1].blocks.push(Block {
        label: Label::from("err"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    });
    verify_module(&module).expect("a function value is a box the print service takes");
}

/// A list box of the other managed kind: V14 refuses a `list.map` on a dict.
#[test]
fn a_list_map_on_a_dict_box_is_refused() {
    let instrs = vec![
        ins(
            Some("d"),
            Some(Type::Dynamic),
            Op::DictNew {
                keys: vec![],
                values: vec![],
            },
        ),
        ins(
            Some("f"),
            Some(Type::Function),
            Op::FnRef {
                callee: FnName::from("g"),
            },
        ),
        ins(
            Some("m"),
            Some(Type::Dynamic),
            Op::ListFilter {
                list: v("d"),
                callback: v("f"),
            },
        ),
    ];
    let error = error_of(&module_of(instrs, true));
    assert_eq!(error.id, "V14");
    assert!(
        error
            .message
            .contains("list.filter takes a list for the list and got a dict box"),
        "{error}"
    );
}

/// A `function` value is a box for a parameter of type `function`, and is
/// refused for a parameter of type `int`.
#[test]
fn a_function_value_crosses_a_boundary_as_its_own_type() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("n"),
        Some(Type::None),
        Op::Call {
            callee: FnName::from("g"),
            args: vec![v("f")],
            catch: None,
        },
    ));
    let mut module = module_of(instrs, true);
    module.functions[0].params[0].ty = Type::Function;
    module.functions[0].result = Type::None;
    module.functions[0].blocks[0].term = ret();
    verify_module(&module).expect("a function value is an argument of a function parameter");
    module.functions[0].params[0].ty = Type::Int;
    let error = error_of(&module);
    assert_eq!(error.id, "V2");
    assert!(
        error
            .message
            .contains("call needs int for argument 1 and got function"),
        "{error}"
    );
}
