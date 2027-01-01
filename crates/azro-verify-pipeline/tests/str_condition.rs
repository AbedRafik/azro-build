//! The truthiness of a `str` (AZ-0213; the decision (571)): `not`, `and`,
//! `or`, an `if`, a `while` and a conditional expression on a `str` take the
//! condition of `condition_of`: ONE `truthy` on the `str` value, which the
//! lowering decides as `len != 0` (an empty string is false). The condition of
//! a box (a built string typed `dynamic`), of a `float` and of a function is
//! refused by name; a `bool` is its own condition, an `int` goes through
//! `truthy`, the null box is `false`.

use std::collections::HashMap;

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Function, Module, Op, Type, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The one refusal of `source`.
fn refusal(source: &str) -> TranslationDiagnostic {
    let mut diagnostics = translated(source).expect_err("the program is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    diagnostics.remove(0)
}

fn module(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

fn ops<'m>(module: &'m Module, name: &str) -> Vec<&'m Op> {
    function(module, name)
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .map(|instruction| &instruction.op)
        .collect()
}

/// The types of the operands of the `truthy` of `function`, in order: the
/// type of the parameter or of the row that defines the operand.
fn truthy_operands(module: &Module, name: &str) -> Vec<Type> {
    let function = function(module, name);
    let types: HashMap<ValueId, Type> = function
        .params
        .iter()
        .map(|param| (param.name.clone(), param.ty.clone()))
        .chain(
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instrs)
                .filter_map(|instruction| {
                    let ty = match (&instruction.ty, &instruction.op) {
                        (Some(ty), _) => ty.clone(),
                        (None, Op::ConstStr(_)) => Type::Str,
                        (None, Op::ConstInt(_)) => Type::Int,
                        (None, Op::ConstBool(_)) => Type::Bool,
                        (None, _) => return None,
                    };
                    Some((instruction.result.clone()?, ty))
                }),
        )
        .collect();
    ops(module, name)
        .iter()
        .filter_map(|op| match op {
            &Op::Truthy { operand } => Some(
                types
                    .get(operand)
                    .unwrap_or_else(|| panic!("the operand {operand} is typed"))
                    .clone(),
            ),
            _ => None,
        })
        .collect()
}

/// `source` is refused at (`line`, `column`) with a message that starts with
/// `head`.
fn refused_at(source: &str, line: u32, column: u32, head: &str) {
    let diagnostic = refusal(source);
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (line, column),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(head),
        "{} does not start with {head}",
        diagnostic.message
    );
}

/// `not ""` translates: the module body holds ONE `truthy`, on the `str`
/// value of the literal, then the negation, `beq` of it and `false`.
#[test]
fn not_of_an_empty_str_literal_is_one_truthy_on_the_str() {
    let module = module("? not \"\"\n");
    assert_eq!(truthy_operands(&module, "module"), vec![Type::Str]);
    assert!(
        matches!(
            &ops(&module, "module")[..],
            [
                Op::ConstStr(text),
                Op::Truthy { .. },
                Op::ConstBool(false),
                Op::Binary {
                    op: BinaryOp::BEq,
                    ..
                },
                ..
            ] if text.is_empty()
        ),
        "{:?}",
        ops(&module, "module")
    );
}

/// A `str` that crosses a function boundary: `not s` of a parameter typed
/// `str` is ONE `truthy` on the parameter.
#[test]
fn not_of_a_str_parameter_is_one_truthy() {
    let module = module("fn f(s: str)\n    return not s\n? f(\"\")\n");
    assert_eq!(truthy_operands(&module, "f"), vec![Type::Str]);
    assert_eq!(truthy_operands(&module, "module"), Vec::<Type>::new());
}

/// `and` and `or` take the same condition: one `truthy` each, on their left
/// operand alone (the right one is a value the short edge or the right edge
/// passes).
#[test]
fn and_or_on_a_str_take_one_truthy_each() {
    let module = module("s = \"ab\"\n? s and 1\n? \"\" or \"x\"\n? s or \"y\"\n");
    assert_eq!(
        truthy_operands(&module, "module"),
        vec![Type::Str, Type::Str, Type::Str]
    );
}

/// An `if`, a `while` and a conditional expression on a `str`: one `truthy`
/// each.
#[test]
fn an_if_a_while_and_a_conditional_expression_on_a_str() {
    let module = module("if \"a\"\n    ? 1\nwhile \"\"\n    ? 2\n? \"yes\" if \"\" else \"no\"\n");
    assert_eq!(
        truthy_operands(&module, "module"),
        vec![Type::Str, Type::Str, Type::Str]
    );
}

/// The null operand is false: `null or "d"` takes no `truthy`; its condition
/// is the constant `false` (line 3 of the corpus case).
#[test]
fn the_null_operand_is_false_and_takes_no_truthy() {
    let module = module("? null or \"d\"\n");
    assert!(truthy_operands(&module, "module").is_empty());
    assert!(ops(&module, "module").contains(&&Op::ConstBool(false)));
}

/// A `bool` is its own condition and an `int` goes through `truthy`.
#[test]
fn a_bool_is_its_own_condition_and_an_int_takes_one_truthy() {
    let module = module("? not 0\n? not true\n");
    assert_eq!(truthy_operands(&module, "module"), vec![Type::Int]);
}

/// A built string is a box typed `dynamic`: no condition, refused by name
/// (the answer of a `str` typed `dynamic` stays).
#[test]
fn a_built_string_is_no_condition_by_name() {
    refused_at(
        "? not \"\" + \"a\"\n",
        1,
        7,
        "a condition that is a boxed value",
    );
}

/// A `float` is no condition, refused by name: no recording decides it.
#[test]
fn a_float_is_no_condition_by_name() {
    refused_at("? not 1.0\n", 1, 7, "a condition that is a `float`");
}

/// The refusal names the three types a condition may be.
#[test]
fn the_refusal_names_the_three_types_a_condition_may_be() {
    refused_at(
        "fn f()\n    return 1\n? not f\n",
        3,
        7,
        "a condition that is a function, where a condition is an `int`, a `bool` or a `str`",
    );
}

/// An interpolation without parts is a `str` literal: a condition like any
/// `str`, one `truthy`.
#[test]
fn an_interpolation_without_parts_is_a_str_condition() {
    let module = module("if $\"a $\"\n    ? 1\n");
    assert_eq!(truthy_operands(&module, "module"), vec![Type::Str]);
}

/// An interpolation with a part builds a string typed `str`: a condition like
/// any `str`, one `truthy` (the lowering reads the length of its box).
#[test]
fn an_interpolation_with_a_part_is_a_str_condition_too() {
    let module = module("n = 1\nif $\"a {n}\"\n    ? 1\n");
    assert_eq!(truthy_operands(&module, "module"), vec![Type::Str]);
}
