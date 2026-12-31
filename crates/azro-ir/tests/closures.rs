//! The closure forms (AZ-0066, slice 2): `fn.closure` and `closure.get`
//! print as written, verify in a module whose lifted function takes its
//! environment as its first parameter, are managed instructions whose results
//! may carry a handle, and are refused by name: a `fn.closure` of a function
//! outside the module, of the module body, of a function whose first
//! parameter is not `function`, with a count of captured values that
//! disagrees with the parameters or with another `fn.closure` of the same
//! function, with a scalar captured value; a `closure.get` outside a lifted
//! function, on another value than the environment, beyond the count; a
//! `fn.ref` or a `call` of a function reached through its environment; a
//! `closure.get` on a value that is not `function`; and one of the forms
//! without an `err` block.

use azro_ir::kinds;
use azro_ir::managed::{is_managed_instruction, managed_functions};
use azro_ir::printer::print_instruction;
use azro_ir::strings::ModuleStrings;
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

fn loc() -> SourceLoc {
    SourceLoc::new(1, 1)
}

/// The lifted function `@<lambda L:C>`: the environment `%env` and the
/// parameter `%x.p: int`; its body returns the first captured value.
fn lifted(with_err: bool) -> Function {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs: vec![ins(
            Some("n"),
            Some(Type::Dynamic),
            Op::ClosureGet {
                env: v("env"),
                index: 0,
            },
        )],
        term: Terminator::Ret {
            value: Some(v("n")),
            loc: loc(),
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
    Function {
        name: FnName::from("<lambda L:C>"),
        params: vec![
            Param {
                name: v("env"),
                ty: Type::Function,
            },
            Param {
                name: v("x.p"),
                ty: Type::Int,
            },
        ],
        result: Type::Dynamic,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// `%k = const.int 3`, `%a = box %k`: an int box.
fn int_box(prefix: &str) -> Vec<Instruction> {
    vec![
        ins(Some(prefix), None, Op::ConstInt(3)),
        ins(
            Some(&format!("{prefix}b")),
            Some(Type::Dynamic),
            Op::Box { operand: v(prefix) },
        ),
    ]
}

/// The module body holding `instrs`, with an `err` block when `with_err`.
fn body(instrs: Vec<Instruction>, with_err: bool) -> Function {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: loc(),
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
    Function {
        name: FnName::from("module"),
        params: Vec::new(),
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// The creation `%c = fn.closure @<lambda L:C>, [%kb] -> function`.
fn creation(captured: Vec<ValueId>) -> Instruction {
    ins(
        Some("c"),
        Some(Type::Function),
        Op::FnClosure {
            callee: FnName::from("<lambda L:C>"),
            captured,
        },
    )
}

fn module_of(functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "closures".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The module of the slice: the creation and a call through the value.
fn accepted() -> Module {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.extend(int_box("q"));
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("c"),
            args: vec![v("qb")],
            kwargs: Vec::new(),
        },
    ));
    module_of(vec![lifted(true), body(instrs, true)])
}

fn error_of(module: &Module) -> VerifierError {
    verify_module(module).expect_err("the verifier refuses the module")
}

#[test]
fn the_two_forms_print_as_written() {
    let creation = creation(vec![v("a"), v("b")]);
    assert_eq!(
        print_instruction(&creation).trim(),
        "%c = fn.closure @<lambda L:C>, [%a, %b] -> function @1:1"
    );
    let read = ins(
        Some("n"),
        Some(Type::Dynamic),
        Op::ClosureGet {
            env: v("c"),
            index: 2,
        },
    );
    assert_eq!(
        print_instruction(&read).trim(),
        "%n = closure.get %c, 2 -> dynamic @1:1"
    );
}

#[test]
fn the_module_of_the_slice_verifies() {
    assert!(verify_module(&accepted()).is_ok());
}

#[test]
fn the_two_forms_are_managed_and_their_results_may_carry_a_handle() {
    let module = accepted();
    assert!(is_managed_instruction(&creation(vec![v("kb")])));
    assert!(is_managed_instruction(&ins(
        Some("n"),
        Some(Type::Dynamic),
        Op::ClosureGet {
            env: v("c"),
            index: 0
        },
    )));
    let managed = managed_functions(&module.functions);
    assert!(managed.contains("<lambda L:C>"));
    assert!(managed.contains("module"));
    let strings = ModuleStrings::new(&module);
    let plan = strings.plan(module.functions.last().expect("the module body"));
    assert!(
        plan.managed.contains("c"),
        "the closure box carries the handle of its environment"
    );
    let lifted = strings.plan(&module.functions[0]);
    assert!(
        lifted.managed.contains("n"),
        "a captured value may carry a handle"
    );
}

#[test]
fn a_closure_of_a_function_outside_the_module_is_refused() {
    let mut module = accepted();
    module.functions.remove(0);
    let error = error_of(&module);
    assert_eq!(error.id, "V15");
    assert!(
        error
            .message
            .contains("which is not a function of the module"),
        "{error}"
    );
}

#[test]
fn a_closure_of_the_module_body_is_refused() {
    let instrs = vec![ins(
        Some("c"),
        Some(Type::Function),
        Op::FnClosure {
            callee: FnName::from("module"),
            captured: vec![],
        },
    )];
    let module = module_of(vec![body(instrs, true)]);
    let error = error_of(&module);
    assert_eq!(error.id, "V15");
    assert!(
        error.message.contains("fn.closure names @module"),
        "{error}"
    );
}

#[test]
fn a_lifted_function_whose_first_parameter_is_not_the_environment_is_refused() {
    let mut module = accepted();
    module.functions[0].params[0].ty = Type::Int;
    let error = error_of(&module);
    // The read of the environment refuses the parameter first: a `function`
    // value is what `closure.get` reads.
    assert_eq!(error.id, "V2");
    assert!(
        error
            .message
            .contains("takes a function value for the closure"),
        "{error}"
    );
}

#[test]
fn a_closure_may_capture_more_values_than_the_lambda_has_parameters() {
    // The captured values live in the environment, not among the parameters
    // of the lifted function: the count is free, and the index of a read is
    // checked against it.
    let mut instrs = int_box("k");
    instrs.extend(int_box("q"));
    instrs.push(creation(vec![v("kb"), v("qb")]));
    assert!(verify_module(&module_of(vec![lifted(true), body(instrs, true)])).is_ok());
}

#[test]
fn a_scalar_captured_value_is_refused() {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("k")]));
    let module = module_of(vec![lifted(true), body(instrs, true)]);
    let error = error_of(&module);
    assert_eq!(error.id, "V15");
    assert!(
        error
            .message
            .contains("takes a box for captured value 1 and got int"),
        "{error}"
    );
}

#[test]
fn a_read_outside_a_lifted_function_is_refused() {
    let mut instrs = int_box("k");
    instrs.push(ins(
        Some("n"),
        Some(Type::Dynamic),
        Op::ClosureGet {
            env: v("kb"),
            index: 0,
        },
    ));
    let module = module_of(vec![lifted(true), body(instrs, true)]);
    let error = error_of(&module);
    assert_eq!(
        error.id, "V2",
        "the environment is not a function value: {error}"
    );
    assert!(
        error
            .message
            .contains("takes a function value for the closure"),
        "{error}"
    );
}

#[test]
fn a_read_beyond_the_count_is_refused() {
    let mut module = accepted();
    module.functions[0].blocks[0].instrs[0].op = Op::ClosureGet {
        env: v("env"),
        index: 1,
    };
    let error = error_of(&module);
    assert_eq!(error.id, "V15");
    assert!(error.message.contains("holds 1"), "{error}");
}

#[test]
fn a_read_of_another_value_than_the_environment_is_refused() {
    let mut module = accepted();
    module.functions[0].blocks[0].instrs[0].op = Op::ClosureGet {
        env: v("x.p"),
        index: 0,
    };
    let error = error_of(&module);
    assert_eq!(error.id, "V2");
    assert!(error.message.contains("takes a function value"), "{error}");
}

#[test]
fn a_fn_ref_of_a_lifted_function_is_refused_before_and_after_its_closure() {
    let reference = ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("<lambda L:C>"),
        },
    );
    let mut instrs = int_box("k");
    instrs.push(reference.clone());
    instrs.push(creation(vec![v("kb")]));
    let module = module_of(vec![lifted(true), body(instrs, true)]);
    let error = error_of(&module);
    assert_eq!(error.id, "V15");
    assert!(
        error.message.contains("fn.ref names @<lambda L:C>"),
        "{error}"
    );

    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.push(reference);
    let module = module_of(vec![lifted(true), body(instrs, true)]);
    assert_eq!(error_of(&module).id, "V15");
}

#[test]
fn a_call_of_a_lifted_function_hands_it_its_environment() {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.extend(int_box("q"));
    instrs.push(ins(
        Some("t"),
        Some(Type::Dynamic),
        Op::Call {
            callee: FnName::from("<lambda L:C>"),
            args: vec![v("c"), v("q")],
            catch: None,
        },
    ));
    let module = module_of(vec![lifted(true), body(instrs, true)]);
    // The closure the `fn.closure` built is the first argument of the call,
    // as the guarded call of a lifted `try` body passes it (AZ-0157): V15 no
    // longer refuses the call; V2 alone decides its arguments.
    if let Err(error) = verify_module(&module) {
        assert_ne!(error.id, "V15", "{error}");
    }
}

#[test]
fn a_form_without_its_err_block_is_refused() {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    let module = module_of(vec![lifted(true), body(instrs, false)]);
    assert_eq!(error_of(&module).id, "V6");

    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    let module = module_of(vec![lifted(false), body(instrs, true)]);
    assert_eq!(error_of(&module).id, "V6");
}

#[test]
fn the_closure_box_is_no_collection_kind() {
    assert_eq!(kinds::produced_kind(&creation(vec![]).op), None);
}

/// AZ-0066 slice 2, repair (V72-5): two `fn.closure` of one function
/// capture the same number of values; two creations that disagree are
/// refused by name.
#[test]
fn two_closures_of_one_function_with_disagreeing_counts_are_refused() {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.extend(int_box("q"));
    instrs.push(ins(
        Some("c2"),
        Some(Type::Function),
        Op::FnClosure {
            callee: FnName::from("<lambda L:C>"),
            captured: vec![v("kb"), v("qb")],
        },
    ));
    let error = error_of(&module_of(vec![lifted(true), body(instrs, true)]));
    let text = format!("{error:?}");
    assert!(
        text.contains("captures 2 value(s) and another fn.closure of @<lambda L:C> captures 1"),
        "{text}"
    );
}

/// AZ-0066 slice 2, repair (V72-5): a `fn.closure` of a function that has
/// no parameter for its environment is refused by name.
#[test]
fn a_closure_of_a_function_without_a_parameter_is_refused() {
    let mut bare = body(Vec::new(), false);
    bare.name = FnName::from("<lambda L:C>");
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    let error = error_of(&module_of(vec![bare, body(instrs, true)]));
    let text = format!("{error:?}");
    assert!(
        text.contains("names @<lambda L:C>, which has no parameter for its environment"),
        "{text}"
    );
}

/// AZ-0066 slice 2, repair (V72-5): a `closure.get` at the count of the
/// environment reads beyond it.
#[test]
fn a_read_at_the_count_of_the_environment_is_refused() {
    let mut lifted = lifted(true);
    for instruction in &mut lifted.blocks[0].instrs {
        if let Op::ClosureGet { index, .. } = &mut instruction.op {
            *index = 1;
        }
    }
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    let error = error_of(&module_of(vec![lifted, body(instrs, true)]));
    let text = format!("{error:?}");
    assert!(
        text.contains("reads the captured value 1 of @<lambda L:C> and its environment holds 1"),
        "{text}"
    );
}

/// AZ-0066, TYPES-23: a lifted function whose parameter is a box gives it to
/// a `call` of a function of the module whose parameter is `int`: V2 admits
/// the box, which the lowering unboxes through R16 at the call site. A box
/// for a parameter of type `str` stays under the rule of the string analysis.
#[test]
fn a_box_argument_of_a_call_for_a_scalar_parameter_is_admitted() {
    let callee = |ty: Type| Function {
        name: FnName::from("double"),
        params: vec![Param { name: v("x.p"), ty }],
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::Ret {
                value: Some(v("x.p")),
                loc: loc(),
            },
        }],
    };
    let lambda = Function {
        name: FnName::from("<lambda L:C>"),
        params: vec![Param {
            name: v("x.p"),
            ty: Type::Dynamic,
        }],
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: vec![
            Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs: vec![ins(
                    Some("r"),
                    Some(Type::Int),
                    Op::Call {
                        callee: FnName::from("double"),
                        args: vec![v("x.p")],
                        catch: None,
                    },
                )],
                term: Terminator::Ret {
                    value: Some(v("r")),
                    loc: loc(),
                },
            },
            Block {
                label: Label::from("err"),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            },
        ],
    };
    let mut instrs = int_box("k");
    instrs.push(ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("<lambda L:C>"),
        },
    ));
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::DynCall {
            callee: v("f"),
            args: vec![v("kb")],
            kwargs: Vec::new(),
        },
    ));
    let module = module_of(vec![callee(Type::Int), lambda.clone(), body(instrs, true)]);
    verify_module(&module).expect("the box is unboxed at the call site");
    let module = module_of(vec![callee(Type::Str), lambda, body(Vec::new(), false)]);
    let error = error_of(&module);
    assert_eq!(error.id, "V2", "{error}");
    assert!(
        error
            .message
            .starts_with("call needs str for argument 1 and got dynamic"),
        "{error}"
    );
}

/// A second lifted function `@<try 5:1>`: the environment, its parameter,
/// a read of the first captured value and the two blocks.
fn other_lifted() -> Function {
    let mut function = lifted(true);
    function.name = FnName::from("<try 5:1>");
    function
}

/// AZ-0157: a call of a lifted function takes the closure that names it
/// alone. The closure of another lifted function, capturing the same number
/// of values or more, is refused by V15 with the callee and the foreign
/// environment; so is a first argument no `fn.closure` builds.
#[test]
fn a_lifted_call_given_the_closure_of_another_function_is_refused_by_v15() {
    for captured in [vec![v("kb")], vec![v("kb"), v("qb")]] {
        let mut instrs = int_box("k");
        instrs.push(creation(vec![v("kb")]));
        instrs.extend(int_box("q"));
        instrs.push(ins(
            Some("c2"),
            Some(Type::Function),
            Op::FnClosure {
                callee: FnName::from("<try 5:1>"),
                captured,
            },
        ));
        instrs.push(ins(
            Some("t"),
            Some(Type::Dynamic),
            Op::Call {
                callee: FnName::from("<lambda L:C>"),
                args: vec![v("c2"), v("q")],
                catch: None,
            },
        ));
        let error = error_of(&module_of(vec![
            lifted(true),
            other_lifted(),
            body(instrs, true),
        ]));
        assert_eq!(error.id, "V15");
        let text = format!("{error:?}");
        assert!(
            text.contains(
                "call of @<lambda L:C> takes %c2, the closure of @<try 5:1>: a function a \
                 fn.closure names is called with the closure that names it alone"
            ),
            "{text}"
        );
    }

    // A function of the module in the place of the environment.
    let mut plain = body(Vec::new(), false);
    plain.name = FnName::from("other");
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.extend(int_box("q"));
    instrs.push(ins(
        Some("f"),
        Some(Type::Function),
        Op::FnRef {
            callee: FnName::from("other"),
        },
    ));
    instrs.push(ins(
        Some("t"),
        Some(Type::Dynamic),
        Op::Call {
            callee: FnName::from("<lambda L:C>"),
            args: vec![v("f"), v("q")],
            catch: None,
        },
    ));
    let error = error_of(&module_of(vec![lifted(true), plain, body(instrs, true)]));
    assert_eq!(error.id, "V15");
    let text = format!("{error:?}");
    assert!(
        text.contains("call of @<lambda L:C> takes %f, which no fn.closure of the module builds"),
        "{text}"
    );
}

/// AZ-0157: the call of a lifted function whose first argument is the
/// `fn.closure` that names it verifies.
#[test]
fn a_lifted_call_given_the_closure_of_its_callee_verifies() {
    let mut instrs = int_box("k");
    instrs.push(creation(vec![v("kb")]));
    instrs.extend(int_box("q"));
    instrs.push(ins(
        Some("t"),
        Some(Type::Dynamic),
        Op::Call {
            callee: FnName::from("<lambda L:C>"),
            args: vec![v("c"), v("q")],
            catch: None,
        },
    ));
    assert!(verify_module(&module_of(vec![lifted(true), body(instrs, true)])).is_ok());
}
