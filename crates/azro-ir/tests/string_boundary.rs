//! The contract of a built string across a function boundary in the verifier
//! of the Typed IR (AZ-0140, slice (c); the decision (173) of the Director):
//! a parameter of type `str` receives a `dynamic` argument only when the
//! string analysis of the caller proves that value a string box on every
//! edge, and the verifier refuses it otherwise, naming the rule and the
//! definition the analysis could not prove. The proof comes from the rules
//! of `strings.rs`: a concatenation of the caller (rule 2), or the result of
//! a call of a function that returns a string box on every exit (rule 6).
//!
//! The Typed IR is hand-built, in the shape the typed frontend builds a
//! concatenation and a call.

use azro_ir::strings::ModuleStrings;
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

fn call(result: &str, ty: Type, callee: &str, args: &[&str]) -> Instruction {
    i(
        result,
        Some(ty),
        Op::Call {
            callee: FnName::new(callee.to_owned()),
            args: args.iter().map(|arg| v(arg)).collect(),
            catch: None,
        },
    )
}

fn block(label: &str, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::new(label.to_owned()),
        params: Vec::new(),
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

/// The bare `err` block a function with a raising instruction declares.
fn err_block() -> Block {
    block("err", Vec::new(), ERR)
}

/// `@build() -> dynamic`: `"a" + "b"`, returned.
fn build() -> Function {
    function(
        "build",
        Vec::new(),
        Type::Dynamic,
        vec![
            block(
                "entry",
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

/// `@sink(x: str) -> none`: concatenates its parameter and prints it.
fn sink() -> Function {
    function(
        "sink",
        vec![Param {
            name: v("x.p"),
            ty: Type::Str,
        }],
        Type::None,
        vec![
            block(
                "entry",
                vec![
                    str_literal("t", "!"),
                    boxed("bx", "x.p"),
                    boxed("bt", "t"),
                    concat("c", "bx", "bt"),
                ],
                ret(None),
            ),
            err_block(),
        ],
    )
}

fn module_of(functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "m".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The module body calls `@sink` with `argument`: `%s = call @build() ->
/// dynamic` (the result of a call), the concatenation of the body, the
/// parameter `%p` of a caller, or a literal.
fn caller(name: &str, params: Vec<Param>, instrs: Vec<Instruction>, argument: &str) -> Function {
    let mut instrs = instrs;
    instrs.push(call("k", Type::None, "sink", &[argument]));
    function(
        name,
        params,
        Type::None,
        vec![block("entry", instrs, ret(None)), err_block()],
    )
}

#[test]
fn a_concatenation_of_the_caller_and_the_result_of_a_string_returning_callee_are_admitted() {
    let module = module_of(vec![
        build(),
        sink(),
        // The concatenation of the caller itself.
        caller(
            "direct",
            Vec::new(),
            vec![
                str_literal("a", "a"),
                boxed("ba", "a"),
                concat("c", "ba", "ba"),
            ],
            "c",
        ),
        // The result of a call of a function that returns a string box on
        // every exit (rule 6).
        caller(
            "through",
            Vec::new(),
            vec![call("s", Type::Dynamic, "build", &[])],
            "s",
        ),
        // A literal is of type `str`: admitted by its type.
        caller("literal", Vec::new(), vec![str_literal("a", "a")], "a"),
    ]);
    verify_module(&module).expect("every argument is a string box on every edge");
    let plans = ModuleStrings::new(&module);
    assert!(plans.plan(&module.functions[0]).result_is_string);
}

#[test]
fn a_dynamic_argument_the_analysis_does_not_prove_is_refused_by_name() {
    // A parameter of the caller: nothing in the caller proves what its own
    // caller passes.
    let module = module_of(vec![
        build(),
        sink(),
        caller(
            "caller",
            vec![Param {
                name: v("p"),
                ty: Type::Dynamic,
            }],
            Vec::new(),
            "p",
        ),
    ]);
    let report = verify_module(&module).expect_err("the argument is not proved");
    assert_eq!(
        report.to_string(),
        "typed-ir error V2 (operand types) at @caller/entry/0: call needs str for argument 1 and \
         got dynamic: p is dynamic, defined by a parameter of @caller; a dynamic argument of a \
         parameter annotated `str` must be a string box on every edge"
    );

    // A block parameter with a mixed edge: one edge passes a concatenation,
    // the other the result of a call of a function that returns no string
    // box on one of its exits. The refusal names the edge that is missing.
    let number = function(
        "number",
        Vec::new(),
        Type::Dynamic,
        vec![
            block(
                "entry",
                vec![i("n", None, Op::ConstInt(1)), boxed("bn", "n")],
                ret(Some("bn")),
            ),
            err_block(),
        ],
    );
    let merge = Block {
        label: Label::new("merge".to_owned()),
        params: vec![Param {
            name: v("merge.s"),
            ty: Type::Dynamic,
        }],
        instrs: vec![call("k", Type::None, "sink", &["merge.s"])],
        term: ret(None),
    };
    let entry = vec![
        str_literal("a", "a"),
        boxed("ba", "a"),
        concat("c", "ba", "ba"),
        i("n", None, Op::ConstInt(1)),
        call("s", Type::Dynamic, "number", &[]),
    ];
    let edge = |target: &str, arg: &str| azro_ir::Edge {
        target: Label::new(target.to_owned()),
        args: vec![v(arg)],
    };
    let mixed = function(
        "mixed",
        Vec::new(),
        Type::None,
        vec![
            Block {
                term: Terminator::Br {
                    cond: v("n"),
                    then_edge: edge("merge", "c"),
                    else_edge: edge("merge", "s"),
                    loc: SourceLoc::new(1, 1),
                },
                ..block("entry", entry, ERR)
            },
            merge,
            err_block(),
        ],
    );
    let module = module_of(vec![build(), sink(), number, mixed]);
    let report = verify_module(&module).expect_err("the mixed edge is not proved");
    assert!(
        report.to_string().contains(
            "merge.s is dynamic, defined by the parameter of block merge, which an edge from \
             block entry reaches with a value that is not a string box; a dynamic argument of a \
             parameter annotated `str` must be a string box on every edge"
        ),
        "{report}"
    );
    // The callee `number` returns a box of an integer: it is no callee whose
    // result is a string box on every exit.
    assert!(
        !ModuleStrings::new(&module)
            .plan(&module.functions[2])
            .result_is_string
    );
}
