//! P11 of VERIFY-52 (AZ-0099, TYPES-19): a list the translation knows is
//! refused by name as an argument of a parameter annotated `dict`, at the
//! argument; a list that reaches the parameter unseen stays admitted, and
//! the lowering reads it as the interpreter does.

use azro_ir::Module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

#[test]
fn a_list_passed_to_a_parameter_annotated_dict_is_refused_by_name() {
    let source = "fn take(d: dict):\n    ? d[0]\n\ntake([1, 2])\n";
    let diagnostics = translated(source).expect_err("the native entry refuses the list");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert!(
        diagnostic.message.contains("expected dict, got list"),
        "{diagnostic:?}"
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (4, 6),
        "{diagnostic:?}"
    );
}

#[test]
fn a_list_that_reaches_a_dict_parameter_unseen_is_admitted() {
    let source = "fn take(d: dict):\n    ? d[0]\n\nxs = {\"a\": [1, 2]}\ntake(xs[\"a\"])\n";
    translated(source).expect("the native entry admits the call");
}
