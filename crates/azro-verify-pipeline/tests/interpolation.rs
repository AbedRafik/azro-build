//! The interpolated string of the translation (AZ-0161): `$"Hello, $name!"`
//! and `$"1 + 2 = ${1 + 2}"` build a string at run time, a literal part a
//! `const.str`, a part the translation knows to be a string its own box,
//! any other part the `value.text` of its box, joined through the
//! concatenation; the refusals by name; the capture of a part by a lambda.

use azro_ir::verify::verify_module;
use azro_ir::{Instruction, Module, Op, Type};
use azro_verify_pipeline::translate_module;

fn translated(source: &str) -> Result<Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    translate_module(&ast, "interpolation", source)
}

fn ops(module: &Module) -> Vec<String> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(instruction_text)
        .collect()
}

fn instruction_text(instruction: &Instruction) -> String {
    match &instruction.op {
        Op::DynBinop { op, .. } => format!("dyn.binop {op}"),
        Op::ValueText { .. } => "value.text".to_owned(),
        Op::ConstStr(_) => "const.str".to_owned(),
        Op::Box { .. } => "box".to_owned(),
        Op::Unbox { .. } => "unbox".to_owned(),
        Op::Print { .. } => "print".to_owned(),
        Op::FnClosure { .. } => "fn.closure".to_owned(),
        Op::ClosureGet { .. } => "closure.get".to_owned(),
        Op::ConstInt(_) => "const.int".to_owned(),
        Op::Binary { op, .. } => format!("{op}"),
        other => panic!("unexpected {other:?}"),
    }
}

/// `$"Hello, $name!"`: two concatenations join three pieces; `$"1 + 2 = ${1
/// + 2}"` spells the int through `value.text` once and joins two pieces. A
/// module-level binding is read as a box the translation does not know to be
/// a string, so `$name` there is spelled through `value.text` too.
#[test]
fn a_string_part_is_its_box_and_any_other_part_is_spelled_once() {
    let module = translated(
        r#"name = "world"
? $"Hello, $name!"
? $"1 + 2 = ${1 + 2}"
"#,
    )
    .expect("translates");
    verify_module(&module).expect("the verifier admits it");
    let ops = ops(&module);
    let concatenations = ops.iter().filter(|op| op.starts_with("dyn.binop")).count();
    let texts = ops.iter().filter(|op| op.as_str() == "value.text").count();
    assert_eq!(concatenations, 3, "{ops:?}");
    assert_eq!(texts, 2, "{ops:?}");
}

/// The result of a `value.text` is a `dynamic` value the string plan knows
/// to be a string box that may carry a handle.
#[test]
fn the_text_of_a_value_is_a_managed_string_box() {
    let module = translated(
        r#"? $"1 + 2 = ${1 + 2}"
"#,
    )
    .expect("translates");
    let function = module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "module")
        .unwrap();
    let plan = azro_ir::strings::string_plan(function);
    let text = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| matches!(instruction.op, Op::ValueText { .. }))
        .expect("a value.text");
    let id = text.result.as_ref().unwrap();
    assert_eq!(text.ty, Some(Type::Dynamic));
    assert_eq!(
        azro_ir::kinds::produced_kind(&text.op),
        Some(azro_ir::Kind::Str)
    );
    assert!(plan.is_string_box(id) && plan.managed.contains(id.as_str()));
}

/// A lambda whose body interpolates a local of its enclosing function
/// captures it, as a lambda that reads the name does: the walk of the names
/// reads the part as an expression.
#[test]
fn a_part_of_a_lambda_body_captures_like_a_name() {
    let module = translated(
        r#"fn make(n)
    return x => $"n = ${n + x}"
"#,
    )
    .expect("translates");
    verify_module(&module).expect("the verifier admits it");
    let ops = ops(&module);
    assert!(ops.contains(&"fn.closure".to_owned()), "{ops:?}");
    assert!(ops.contains(&"value.text".to_owned()), "{ops:?}");
}

/// The refusals by name: inside `mem explicit`, before any part is
/// evaluated; a text the parser refuses, naming the text; a part outside
/// the subset, refused as that construct at the string; a condition, an
/// index, a slice and a `for` over the string. A lambda that reaches a
/// module-level binding through a part is no capture: it resolves the name
/// through the global slot, as a bare name does.
#[test]
fn the_refusals_name_the_construct() {
    let source_list: [(&str, &str, u32, u32); 7] = [
        (
            "fn f() mem explicit\n    ? $\"a $\"\nf()\n",
            "an interpolated string",
            2,
            7,
        ),
        (
            "? $\"${1 +}\"\n",
            "an interpolation expression the parser refuses: '1 +'",
            1,
            3,
        ),
        ("if $\"a $\"\n    ? 1\n", "a condition", 1, 4),
        ("?$\"a $\"[0]\n", "an index", 1, 2),
        ("? $\"a $\"[0:1]\n", "a slice", 1, 3),
        ("for c in $\"a $\"\n    ? c\n", "`for` loop", 1, 1),
        // A part outside the subset is refused as that construct, at the string.
        (
            "? $\"${1 |> twice}\"\n",
            "a pipeline whose right side is not a call",
            1,
            3,
        ),
    ];
    let found: Vec<_> = source_list
        .iter()
        .map(|(source, _, _, _)| (*source, translated(source)))
        .collect();
    for (source, diagnostics) in &found {
        let diagnostics = diagnostics.as_ref().expect_err("refused");
        eprintln!(
            "{source:?}: {}:{}: {}",
            diagnostics[0].line, diagnostics[0].column, diagnostics[0].message
        );
    }
    for ((source, construct, line, column), (_, diagnostics)) in source_list.iter().zip(&found) {
        let diagnostics = diagnostics.as_ref().expect_err("refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
        assert_eq!(
            (diagnostics[0].line, diagnostics[0].column),
            (*line, *column),
            "{source:?}: {}",
            diagnostics[0].message
        );
        eprintln!(
            "{source:?}: {}:{}: {}",
            diagnostics[0].line, diagnostics[0].column, diagnostics[0].message
        );
    }
}
