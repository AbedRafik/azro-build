//! Rule 8 of the string plan on `int.chr` and `int.hex` (AZ-0350, the
//! decision (B-60)): the result of each is a managed string box that carries
//! a handle, on every edge, as the text of a value is. The concatenation with
//! it is one (rule 2), a function that returns it returns a string box on
//! every exit (rule 6), and the verifier admits the forms that need a proved
//! string box: a comparison of strings with a `dynamic` operand and a
//! `dynamic` argument of a parameter of type `str`. Before, the plan proved
//! nothing of the two results: `ord(chr(66))` was refused as the `ord` of a
//! boxed value.
//!
//! The Typed IR is hand-built, in the shape the typed frontend builds the two
//! built-ins and their uses.

use azro_ir::strings::ModuleStrings;
use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, FnName, Function, Instruction, Label, Module, Op, OperatorCode, Param,
    SourceLoc, Terminator, Type, ValueId,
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

/// `%n = const.int 66`, `%b = box %n -> dynamic`: the box the two built-ins
/// take.
fn boxed_int() -> Vec<Instruction> {
    vec![
        i("n", None, Op::ConstInt(66)),
        i("b", Some(Type::Dynamic), Op::Box { operand: v("n") }),
    ]
}

fn int_chr(result: &str) -> Instruction {
    i(result, Some(Type::Dynamic), Op::IntChr { operand: v("b") })
}

fn int_hex(result: &str) -> Instruction {
    i(result, Some(Type::Dynamic), Op::IntHex { operand: v("b") })
}

/// `%s = const.str "A"`, `%bs = box %s -> dynamic`: a static string box.
fn str_box() -> Vec<Instruction> {
    vec![
        i("s", None, Op::ConstStr("A".to_owned())),
        i("bs", Some(Type::Dynamic), Op::Box { operand: v("s") }),
    ]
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

/// `%e = seq %c, %bs -> bool`: the equality of strings with the result of
/// `int.chr` as its left operand.
fn string_equality(result: &str) -> Instruction {
    i(
        result,
        Some(Type::Bool),
        Op::Binary {
            op: BinaryOp::SEq,
            lhs: v("c"),
            rhs: v("bs"),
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

fn module_of(functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: "m".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The results of `int.chr` and `int.hex` are string boxes that carry a
/// handle (rule 8): the concatenation of a string box with either is a
/// concatenation (rule 2), and the concatenation of the two results is one
/// too. Without the two rows in rule 8 nothing proves `%c` or `%h`: the three
/// additions stay dynamic operations and no value carries a handle.
#[test]
fn the_results_of_int_chr_and_int_hex_are_string_boxes_that_carry_a_handle() {
    let mut instrs = boxed_int();
    instrs.extend([int_chr("c"), int_hex("h")]);
    instrs.extend(str_box());
    instrs.extend([
        concat("x", "bs", "c"),
        concat("y", "h", "bs"),
        concat("z", "c", "h"),
    ]);
    let module = module_of(vec![function(
        "f",
        Vec::new(),
        Type::None,
        vec![block("entry", instrs, ret(None)), err_block()],
    )]);
    verify_module(&module).expect("the verifier admits the forms");
    let plans = ModuleStrings::new(&module);
    let plan = plans.plan(&module.functions[0]);
    for built in ["c", "h"] {
        assert!(plan.is_string_box(&v(built)), "{built}: {plan:?}");
        assert!(plan.managed.contains(built), "{built}: {plan:?}");
        assert!(!plan.concatenations.contains(built), "{built}: {plan:?}");
    }
    assert_eq!(plan.concatenations, ["x", "y", "z"].into_iter().collect());
    assert_eq!(
        plan.strings,
        ["bs", "c", "h", "x", "y", "z"].into_iter().collect()
    );
    assert_eq!(
        plan.managed,
        ["c", "h", "x", "y", "z"].into_iter().collect()
    );
    // The box the two built-ins take is the box of an `int`: no string box.
    assert!(!plan.is_string_box(&v("b")));
}

/// A function that returns the result of `int.chr` returns a string box on
/// every exit (rule 6 through rule 8): the result of a call of it is a string
/// box that may carry a handle for its caller, and the concatenation with it
/// is one.
#[test]
fn a_function_returning_the_result_of_int_chr_returns_a_string_box_on_every_exit() {
    let mut instrs = boxed_int();
    instrs.push(int_chr("c"));
    let mut caller = str_box();
    caller.extend([
        call("r", Type::Dynamic, "build", &[]),
        concat("x", "r", "bs"),
    ]);
    let module = module_of(vec![
        function(
            "build",
            Vec::new(),
            Type::Dynamic,
            vec![block("entry", instrs, ret(Some("c"))), err_block()],
        ),
        function(
            "caller",
            Vec::new(),
            Type::None,
            vec![block("entry", caller, ret(None)), err_block()],
        ),
    ]);
    verify_module(&module).expect("the verifier admits the forms");
    let plans = ModuleStrings::new(&module);
    assert!(plans.plan(&module.functions[0]).result_is_string);
    let plan = plans.plan(&module.functions[1]);
    assert!(plan.is_string_box(&v("r")), "{plan:?}");
    assert!(plan.managed.contains("r"), "{plan:?}");
    assert_eq!(plan.concatenations, ["x"].into_iter().collect(), "{plan:?}");
}

/// The verifier admits the forms that need a proved string box on the result
/// of `int.chr`: the equality of strings with the result as a `dynamic`
/// operand, and the result as a `dynamic` argument of a parameter of type
/// `str`. Without the row in rule 8 the verifier refuses the operand by name.
#[test]
fn the_verifier_admits_the_comparison_and_the_str_argument_of_the_result() {
    let mut instrs = boxed_int();
    instrs.extend([int_chr("c")]);
    instrs.extend(str_box());
    instrs.extend([string_equality("e")]);
    instrs.push(call("k", Type::None, "sink", &["c"]));
    let module = module_of(vec![
        function(
            "f",
            Vec::new(),
            Type::None,
            vec![block("entry", instrs, ret(None)), err_block()],
        ),
        function(
            "sink",
            vec![Param {
                name: v("x.p"),
                ty: Type::Str,
            }],
            Type::None,
            vec![block("entry", Vec::new(), ret(None))],
        ),
    ]);
    verify_module(&module).expect("the verifier admits the two forms");
}
