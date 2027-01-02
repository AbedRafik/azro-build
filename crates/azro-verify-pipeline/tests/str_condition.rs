//! The truthiness of a `str` (AZ-0213; the decision (571)): `not`, `and`,
//! `or`, an `if`, a `while` and a conditional expression on a `str` take the
//! condition of `condition_of`, computed there alone. A `str` constant held
//! in the function is ONE `truthy`, which the lowering decides as `len != 0`
//! (an empty string is false); any other `str` (a parameter, a block
//! parameter, a built string) is its box: ONE `str.len`, compared with zero.
//! The condition of a box typed `dynamic` (a concatenation), of a `float` and
//! of a function is refused by name; a `bool` is its own condition, an `int`
//! goes through `truthy`, the null box is `false`.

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

/// The count of the `str.len` of `function`: the length a box of a `str`
/// reads through R54.
fn str_len_count(module: &Module, name: &str) -> usize {
    ops(module, name)
        .iter()
        .filter(|op| matches!(op, Op::StrLen { .. }))
        .count()
}

/// `source` is refused at (`line`, `column`) with a message that starts with
/// `head`: the refusal among those the translation answers.
fn refused_at(source: &str, line: u32, column: u32, head: &str) {
    let diagnostics = translated(source).expect_err("the program is refused");
    let diagnostic = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.message.starts_with(head))
        .unwrap_or_else(|| panic!("no refusal starts with {head}: {diagnostics:?}"));
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (line, column),
        "{diagnostic:?}"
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

/// A `str` that crosses a function boundary is its box: `not s` of a
/// parameter typed `str` reads its length through `str.len` once, compared
/// with zero; no `truthy` on a box (the row raises nothing).
#[test]
fn not_of_a_str_parameter_reads_its_length_through_str_len_once() {
    let module = module("fn f(s: str)\n    return not s\n? f(\"\")\n");
    assert!(truthy_operands(&module, "f").is_empty());
    assert_eq!(str_len_count(&module, "f"), 1);
    assert!(truthy_operands(&module, "module").is_empty());
    assert_eq!(str_len_count(&module, "module"), 0);
}

/// A `str` chosen by a branch of a condition no constant decides is a block
/// parameter, its box: one `str.len` and no `truthy`. (On a constant
/// condition the translation folds the arms: the `str` is a constant.)
#[test]
fn a_str_chosen_by_a_branch_reads_its_length_through_str_len() {
    let module = module(
        "fn f(c)\n    if c\n        t = \"a\"\n    else\n        t = \"b\"\n    ? not t\nf(1)\n",
    );
    let truthy = truthy_operands(&module, "f");
    assert_eq!(truthy, vec![Type::Int], "the condition `c` alone");
    assert_eq!(str_len_count(&module, "f"), 1);
}

/// The length of a box inside a `mem explicit` function is refused by name,
/// as `len` of a string is (a `str` parameter is refused there earlier).
#[test]
fn the_length_of_a_str_box_inside_a_mem_explicit_function_is_refused_as_len() {
    refused_at(
        "fn f(c) mem explicit\n    if c\n        t = \"a\"\n    else\n        t = \"b\"\n    ? not t\nf(1)\n",
        6,
        11,
        "`len` of a string",
    );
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

/// A built string is a box typed `dynamic`: its condition is `dyn.truthy`,
/// decided by R15 at run time (AZ-0360), where the base refused it by name.
#[test]
fn a_built_string_is_a_condition_through_dyn_truthy() {
    let module = module("? not \"\" + \"a\"\n");
    assert_eq!(
        ops(&module, "module")
            .iter()
            .filter(|op| matches!(**op, Op::DynTruthy { .. }))
            .count(),
        1
    );
    assert!(truthy_operands(&module, "module").is_empty());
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

/// An interpolation without parts is a `str` literal, a condition like any
/// `str`, one `truthy`; the empty one is a `str` constant too.
#[test]
fn an_interpolation_without_parts_is_a_str_condition() {
    let module = module("if $\"a $\"\n    ? 1\nif $\"\"\n    ? 3\nelse\n    ? 4\n");
    assert_eq!(
        truthy_operands(&module, "module"),
        vec![Type::Str, Type::Str]
    );
}

/// An interpolation with a part (`$"a $n"`) builds a string typed `dynamic`:
/// its condition is `dyn.truthy`, decided by R15 at run time (AZ-0360).
/// (Without a part it is a `str` literal, a condition; braces without `$`
/// are plain text.)
#[test]
fn an_interpolation_with_a_part_is_a_condition_through_dyn_truthy() {
    let module = module("fn f(n)\n    if $\"a $n\"\n        ? 1\nf(1)\n");
    assert_eq!(
        ops(&module, "f")
            .iter()
            .filter(|op| matches!(**op, Op::DynTruthy { .. }))
            .count(),
        1
    );
}
