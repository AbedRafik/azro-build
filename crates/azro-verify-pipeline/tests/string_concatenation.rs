//! The translation of the concatenation of two strings (AZ-0099, slice 3):
//! `+` on two `str` values, on a `str` and the result of a concatenation, and
//! the augmented assignment `+=` on a `str` binding build, each, two boxes
//! and one `dyn.binop AZOP_ADD`, which the backend lowers through the
//! concatenation service of the managed heap. The result is a `dynamic`
//! value the translation knows to be a string: the print takes it as the
//! box it is, and it concatenates again. Any other operator on a string, and `+` on a string
//! and a value of another type, stay refused.

use azro_ir::{Op, Type};
use azro_verify_pipeline::translate_module;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    module
}

/// The ops of the module body, as names, with the operator of a `dyn.binop`.
fn ops(module: &azro_ir::Module) -> Vec<String> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DynBinop { op, .. } => format!("dyn.binop {op}"),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::ConstStr(text) => format!("const.str {text:?}"),
            _ => "other".to_owned(),
        })
        .collect()
}

#[test]
fn two_literals_concatenate_into_a_box_the_translation_knows_is_a_string() {
    let module = translated("? \"a\" + \"b\"\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"a\"",
            "const.str \"b\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
    // The result is a `dynamic` value, a box already: the print takes it as
    // it is, and the backend sees the box `AZVK_STR` the service returns.
    assert_eq!(
        module.functions[0].blocks[0].instrs[4].ty,
        Some(Type::Dynamic)
    );
}

#[test]
fn a_chain_and_the_augmented_assignment_concatenate_again() {
    let module = translated("? \"a\" + \"b\" + \"c\"\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"a\"",
            "const.str \"b\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "const.str \"c\"",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
    let module = translated("s = \"ab\"\ns += \"cd\"\n? s\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"ab\"",
            "const.str \"cd\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
}

#[test]
fn a_repetition_or_a_mixed_addition_stays_refused() {
    for (source, construct) in [
        ("? \"ab\" * 3\n", "the operator `*` on a `str`"),
        ("? \"a\" + 1\n", "the operator `+` on a `str`"),
        ("? 1 + \"a\"\n", "the operator `+` on a `str`"),
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            translate_module(&ast, "program", source).expect_err("the construct is refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
    }
}
