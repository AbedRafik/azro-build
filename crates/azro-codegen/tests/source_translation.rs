//! The translation of the native entry on the corpus, without LLVM (card
//! AZ-0137): every accepted case translates to a module the verifier of the
//! Typed IR accepts, and every refused case is refused with its construct
//! and its position.

mod common;

use azro_ir::verify::verify_module;

use common::source::{self, ACCEPTED, REFUSED};

#[test]
fn every_accepted_case_translates_to_a_module_the_verifier_accepts() {
    for case in ACCEPTED {
        let module = translated(case).unwrap_or_else(|diagnostics| {
            panic!("{case}: refused: {diagnostics:?}");
        });
        let verified = verify_module(&module);
        assert!(verified.is_ok(), "{case}: {verified:?}");
        assert!(
            module
                .functions
                .iter()
                .any(|function| function.name.as_str() == "module"),
            "{case}: no module body"
        );
    }
}

fn translated(
    case: &str,
) -> Result<azro_ir::Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    source::translated(case)
}

#[test]
fn every_refused_case_is_refused_with_its_construct_and_its_position() {
    for (case, construct) in REFUSED {
        source::refusal(case, construct);
    }
}

#[test]
fn a_for_loop_is_refused_with_its_construct_and_its_position() {
    source::for_loop_is_refused();
}

#[test]
fn a_syntax_error_is_refused_by_the_parser_before_the_translation() {
    source::syntax_error_is_refused_by_the_parser();
}

#[test]
fn a_while_loop_carries_the_locals_its_body_assigns() {
    // The shape of the fixture `while_loop`: `head` receives `i` and
    // `total`, and `exit` gives them back.
    let module = translated("while_loop").expect("translates");
    let body = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let head = body
        .blocks
        .iter()
        .find(|block| block.params.len() == 2)
        .expect("the head of the loop");
    assert_eq!(head.params.len(), 2, "{:?}", head.params);
    assert_eq!(module.functions.len(), 1);
}

#[test]
fn a_function_outside_the_subset_is_a_diagnostic_not_a_stub() {
    let source = "fn f(n)\n    for x in [1]\n        ? x\n\n? f(1)\n";
    let module = azro_parser::parse(source).expect("parses");
    let diagnostics =
        azro_verify_pipeline::translate_module(&module, "stub", source).expect_err("refused");
    let first = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.function == "f")
        .expect("the diagnostic of `f`");
    assert_eq!(first.line, 2);
    assert!(first.message.contains("`for` loop"), "{first:?}");
}

#[test]
fn a_call_is_written_with_the_result_of_its_callee() {
    let module = translated("fn_recursion_depth_200").expect("translates");
    for (name, result) in [
        ("count_down", azro_ir::Type::Int),
        ("is_even", azro_ir::Type::Bool),
    ] {
        let function = module
            .functions
            .iter()
            .find(|function| function.name.as_str().trim_start_matches('@') == name)
            .expect("the function");
        assert_eq!(function.result, result, "{name}");
    }
}
