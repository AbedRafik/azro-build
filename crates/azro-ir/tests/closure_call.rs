//! A `call` of a function a `fn.closure` names takes, as its first argument,
//! a closure of that callee built in the calling function (V15, AZ-0316).
//!
//! The closures of the module are read by the function that builds them and
//! by the name of their result: the value names restart in each function, so
//! the name of a closure of one function says nothing of the value of that
//! name in another. The module of the probes: `@h` is the function a
//! `fn.closure` names, and it builds `%t0 = fn.closure @h, []` of itself; `@g`
//! is a plain function; `@f` calls `@h` with a first argument that is a
//! function value under the name of that closure, a function value under a
//! name of its own, or the closure of `@h` built in `@f`.

use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc, Terminator, Type,
    ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn ins(result: &str, ty: Type, op: Op) -> Instruction {
    Instruction {
        result: Some(v(result)),
        ty: Some(ty),
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// A function of one block that returns `value`, after `instrs`; with
/// `raises`, the bare `err` block its raising instruction needs (V6).
fn returning(
    name: &str,
    params: Vec<Param>,
    instrs: Vec<Instruction>,
    value: &str,
    raises: bool,
) -> Function {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: Some(v(value)),
            loc: SourceLoc::new(1, 1),
        },
    }];
    if raises {
        blocks.push(Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Function {
        name: FnName::from(name),
        params,
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// What `@f` hands `@h` as its environment: the instructions that build it
/// and its name.
#[derive(Clone, Copy)]
enum Environment {
    /// `%t0 = fn.ref @g`: a function value under the name of the closure
    /// `@h` builds of itself.
    FnRefUnderTheNameOfTheClosure,
    /// `%t1 = fn.ref @g`: the same function value under a name no closure
    /// of the module holds.
    FnRefUnderItsOwnName,
    /// `%c = fn.closure @h, []`: the closure of the callee, built in `@f`.
    Closure,
}

impl Environment {
    fn instructions(self) -> (Vec<Instruction>, &'static str) {
        match self {
            Self::FnRefUnderTheNameOfTheClosure => (
                vec![ins(
                    "t0",
                    Type::Function,
                    Op::FnRef {
                        callee: FnName::from("g"),
                    },
                )],
                "t0",
            ),
            Self::FnRefUnderItsOwnName => (
                vec![ins(
                    "t1",
                    Type::Function,
                    Op::FnRef {
                        callee: FnName::from("g"),
                    },
                )],
                "t1",
            ),
            Self::Closure => (
                vec![ins(
                    "c",
                    Type::Function,
                    Op::FnClosure {
                        callee: FnName::from("h"),
                        captured: Vec::new(),
                    },
                )],
                "c",
            ),
        }
    }
}

/// The module of the probes.
fn probe(environment: Environment) -> Module {
    let h = returning(
        "h",
        vec![
            Param {
                name: v("env"),
                ty: Type::Function,
            },
            Param {
                name: v("x"),
                ty: Type::Int,
            },
        ],
        vec![ins(
            "t0",
            Type::Function,
            Op::FnClosure {
                callee: FnName::from("h"),
                captured: Vec::new(),
            },
        )],
        "x",
        true,
    );
    let g = returning(
        "g",
        vec![Param {
            name: v("x"),
            ty: Type::Int,
        }],
        Vec::new(),
        "x",
        false,
    );
    let (instrs, name) = environment.instructions();
    let mut instrs = instrs;
    instrs.push(ins(
        "r",
        Type::Int,
        Op::Call {
            callee: FnName::from("h"),
            args: vec![v(name), v("k")],
            catch: None,
        },
    ));
    let f = returning(
        "f",
        vec![Param {
            name: v("k"),
            ty: Type::Int,
        }],
        instrs,
        "r",
        true,
    );
    Module {
        name: "closure_call".to_owned(),
        slots: Vec::new(),
        classes: Vec::new(),
        functions: vec![h, g, f],
    }
}

fn refusal(module: &Module) -> VerifierError {
    verify_module(module).expect_err("the verifier refuses the module")
}

/// The wrong module: `@f` hands `@h` a function value under the name of the
/// closure `@h` builds of itself. V15 refuses the call by its first argument
/// and its callee.
#[test]
fn a_call_given_a_fn_ref_under_the_name_of_a_closure_of_another_function_is_refused_by_v15() {
    let module = probe(Environment::FnRefUnderTheNameOfTheClosure);
    let error = refusal(&module);
    assert_eq!(error.id, "V15", "{error}");
    assert_eq!(
        error.to_string(),
        "typed-ir error V15 (closure forms) at @f/entry/1: call of @h takes %t0, which no \
         fn.closure of @f builds: a function a fn.closure names is called with the closure that \
         names it alone"
    );
}

/// The same function value under a name no closure of the module holds.
#[test]
fn a_call_given_a_fn_ref_under_a_name_of_its_own_is_refused_by_v15() {
    let module = probe(Environment::FnRefUnderItsOwnName);
    let error = refusal(&module);
    assert_eq!(error.id, "V15", "{error}");
    assert_eq!(
        error.to_string(),
        "typed-ir error V15 (closure forms) at @f/entry/1: call of @h takes %t1, which no \
         fn.closure of @f builds: a function a fn.closure names is called with the closure that \
         names it alone"
    );
}

/// The closure of the callee built in the calling function.
#[test]
fn a_call_given_the_closure_of_its_callee_built_in_the_calling_function_verifies() {
    let module = probe(Environment::Closure);
    verify_module(&module).expect("the verifier accepts the closure of the callee");
}
