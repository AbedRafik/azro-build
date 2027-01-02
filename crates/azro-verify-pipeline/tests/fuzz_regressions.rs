//! The reduced cases of the fuzz target of the front end
//! (`tests/fuzz_translation`, card AZ-0163): each program once made the
//! translation emit a module the verifier of the Typed IR refuses, so that the
//! lowering stopped with the error of the verifier instead of a diagnostic of
//! the translation. Each is refused by name now, at the position of its
//! construct, and the refusal is a diagnostic and never a panic.

use azro_ir::verify::verify_module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The first diagnostic of the translation of `source`, which must parse and
/// be refused.
fn refused(source: &str) -> TranslationDiagnostic {
    let ast = azro_parser::parse(source).expect("the source parses");
    let mut diagnostics =
        translate_module(&ast, "program", source).expect_err("the translation refuses the program");
    let first = diagnostics.remove(0);
    assert!(
        diagnostics.is_empty(),
        "one construct is outside the subset: {diagnostics:?}"
    );
    first
}

/// The translation of `source` passes the verifier of the Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source).expect("the program translates");
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// `-true` was translated into `ineg` on a `bool`, which the verifier refused
/// (V2). The unary `-` refuses by name an operand of a type it has no
/// instruction for, as `~` does.
#[test]
fn the_unary_minus_of_a_value_of_another_type_is_refused_by_name() {
    for (source, construct, column) in [
        ("x = -true\n", "the unary operator `-` on a `bool`", 5),
        ("x = -false\n", "the unary operator `-` on a `bool`", 5),
        ("x = -\"a\"\n", "the unary operator `-` on a `str`", 5),
    ] {
        let diagnostic = refused(source);
        assert_eq!(diagnostic.message, construct, "{source:?}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (source.lines().count() as u32, column),
            "{source:?}"
        );
    }
    // A box takes the dynamic form since AZ-0360 (`dyn.unop`, decided by R11
    // at run time), where `ineg` on it was built before the base refused it
    // by name; the null value is refused by the operator by name (AZ-0170);
    // an `int` and a `float` keep their instruction.
    let negated = translated("z = -[1][0]\n");
    assert!(
        negated
            .functions
            .iter()
            .flat_map(|function| function.blocks.iter())
            .flat_map(|block| block.instrs.iter())
            .any(|instruction| matches!(&instruction.op, azro_ir::Op::DynUnop { .. })),
        "the negation of a box is `dyn.unop`"
    );
    assert_eq!(
        refused("x = -null\n").message,
        "the unary operator `-` on the null value"
    );
    translated("x = -1\ny = -2.5\n");
}

/// `x or f`, with `f` a function value, boxed the function for the common
/// type of the two sides, which the verifier refused (R5: a `box` takes a
/// scalar). The right side of a logical operator refuses a function value by
/// name, as the left one and a binary operator do.
#[test]
fn a_function_value_beside_a_logical_operator_is_refused_by_name() {
    for (source, operator, column) in [
        (
            "fn n() -> int:\n    ob = 0.8 is false or n => 8.3\n",
            "or",
            10,
        ),
        ("fn n() -> int:\n    ob = 1 or n\n", "or", 10),
        ("fn n() -> int:\n    ob = 1 and n\n", "and", 10),
        ("fn n() -> int:\n    ob = 1 or n => n\n", "or", 10),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            diagnostic.message,
            format!("the operator `{operator}` on a function"),
            "{source:?}"
        );
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (2, column),
            "{source:?}"
        );
    }
    // A function value as the left side was already refused, as a condition.
    assert_eq!(
        refused("fn n() -> int:\n    ob = n or 1\n").message,
        "a condition that is a function, where a condition is an `int`, a `bool` or a `str`"
    );
}
