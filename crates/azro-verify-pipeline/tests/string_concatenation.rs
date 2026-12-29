//! The translation of the concatenation of two strings (AZ-0099, slice 3):
//! `+` on two `str` values, on a `str` and the result of a concatenation, and
//! the augmented assignment `+=` on a `str` binding build, each, two boxes
//! and one `dyn.binop AZOP_ADD`, which the backend lowers through the
//! concatenation service of the managed heap. The result is a `dynamic`
//! value the translation knows to be a string: the print takes it as the
//! box it is, and it concatenates again. Any other operator on a string, and `+` on a string
//! and a value of another type, stay refused.

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Op, Type};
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

/// A built string that crosses a block edge is a string the translation
/// knows (AZ-0140): the parameter of the merge of an `if`, of a conditional
/// expression and of the header and the exit of a loop that carries one is
/// marked, so the comparison on it is a row `seq` to `sge` the verifier
/// admits (every edge into the block passes a string box), and the body of
/// the loop concatenates its own parameter.
#[test]
fn a_built_string_across_a_block_edge_compares_and_concatenates() {
    for source in [
        "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\nd = s if 1 else t\n? d == \"ab\"\n? d < t\n",
        "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\nif 1:\n    d = s\nelse:\n    d = t\n? d == \"ab\"\n",
        "s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    s = s + \"c\"\n    n = n + 1\n? s == \"abcc\"\n",
        "s = \"a\" + \"b\"\nif 1:\n    d = s\nelse:\n    d = \"xyz\"\n? d == \"ab\"\n",
    ] {
        let module = translated(source);
        assert!(
            module
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .flat_map(|block| &block.instrs)
                .any(|instruction| matches!(
                    instruction.op,
                    Op::Binary {
                        op: BinaryOp::SEq,
                        ..
                    }
                )),
            "{source:?}: no comparison of strings on the parameter of a block"
        );
    }
}

/// The gate of the verifier decides on the module: a loop whose body assigns
/// to the local it carries a value no analysis proves a string is translated,
/// and the verifier refuses the comparison after the loop on its parameter,
/// naming the rule of every edge.
#[test]
fn a_loop_that_carries_a_value_of_another_kind_is_refused_by_the_verifier() {
    let source = "fn f(n):\n    if n:\n        return 1\n    return \"x\"\n\
                  s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    n = n + 1\n    if n > 1:\n        s = f(n)\n    else:\n        s = s + \"c\"\n\
                  ? s == \"ab\"\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source).expect("the source translates");
    let report = verify_module(&module).expect_err("the verifier refuses the comparison");
    assert!(
        report.to_string().contains(
            "a dynamic operand of a comparison of strings must be a string box on every edge"
        ),
        "{report}"
    );
}

/// A parameter annotated `str` stays refused, in a concatenation and in a
/// comparison (the decision (173) of the Director): nothing in the function
/// proves what a caller passes, until a built string crosses a function
/// boundary.
#[test]
fn a_parameter_annotated_str_stays_refused() {
    for source in [
        "fn f(x: str):\n    return x + \"b\"\n? f(\"a\")\n",
        "fn f(x: str):\n    return x == \"a\"\n? f(\"a\")\n",
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics = translate_module(&ast, "program", source).expect_err("refused");
        assert!(
            diagnostics[0]
                .message
                .contains("the parameter `x`, which is annotated with a type other than `int`"),
            "{source:?}: {:?}",
            diagnostics[0].message
        );
    }
}
