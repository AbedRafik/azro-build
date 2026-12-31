//! The range (AZ-0066): the literal `a..b`, the calls `range(n)`,
//! `range(a, b)` and `range(a, b, step)`, and the `for` loop over them build
//! a list of integers at run time, with the forms the Typed IR already
//! holds. Every program translates and its Typed IR passes the verifier; a
//! step of zero, a step that is not an integer literal, another number of
//! arguments and an operand of a kind no recording decides are refused by
//! name.

use azro_ir::Module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The program translates and its Typed IR verifies.
fn verified(source: &str) -> Module {
    let module = translated(source).unwrap_or_else(|diagnostics| {
        panic!("{source:?} is refused: {diagnostics:?}");
    });
    azro_ir::verify::verify_module(&module)
        .unwrap_or_else(|error| panic!("{source:?} does not verify: {error}"));
    module
}

/// The program is refused by the translation, and its first diagnostic
/// names `construct`.
fn refused(source: &str, construct: &str) {
    let diagnostics = translated(source).expect_err("the program is refused");
    assert!(
        diagnostics[0].message.contains(construct),
        "{source:?}: {:?} does not name {construct:?}",
        diagnostics[0].message
    );
}

#[test]
fn the_literal_the_calls_and_the_loop_translate_and_verify() {
    for source in [
        "? 1..5\n",
        "? 0..0\n",
        "? true..2\n",
        "? 5..1\n",
        "? -3..-1\n",
        "? 9223372036854775806..9223372036854775807\n",
        "? 9223372036854775807..9223372036854775807\n",
        "? range(1, 6)\n",
        "? range(3)\n",
        "? range(4, 0, -2)\n",
        "? range(0, 10, 3)\n",
        "? 1..3 == [1, 2, 3]\n",
        // The recorded type error: the float operand reaches R16 at run time.
        "? 1.5..3\n",
        "for i in 1..3\n    ? i\n",
        "for i in range(3)\n    ? i\n",
        "for i in range(4, 0, -2)\n    ? i\n",
        "s = 0\nfor i in range(5)\n    s += i\n? s\n",
        "fn f(n)\n    for x in range(n)\n        ? x\n\nf(2)\n",
        "fn g(a, b)\n    return a..b\n\n? g(2, 4)\n",
        "while 0\n    ? 1..3\n",
    ] {
        verified(source);
    }
}

/// The list the walk builds is made of appends to one `list.new`.
#[test]
fn a_range_is_one_list_new_and_a_loop_of_appends() {
    let module = verified("? 1..3\n");
    let text = azro_ir::printer::print_module(&module);
    assert!(text.contains("list.new []"), "{text}");
    assert!(text.contains("list.append"), "{text}");
}

#[test]
fn a_zero_step_a_step_that_is_not_a_literal_and_another_arity_are_refused_by_name() {
    refused("? range(1, 5, 0)\n", "a step of zero");
    refused(
        "fn f(s)\n    return range(1, 5, s)\n\nf(2)\n",
        "is not an integer literal",
    );
    refused("? range(1, 2, 3, 4)\n", "with 4 arguments");
    refused("? range()\n", "with 0 arguments");
}

#[test]
fn an_operand_of_a_kind_no_recording_decides_is_refused_by_name() {
    refused("? \"a\"..3\n", "whose operand is a `str`");
    refused("? range(\"a\", 3)\n", "whose operand is a `str`");
}

#[test]
fn a_user_function_named_range_stays_the_callee() {
    refused("? range(1, 2)\nfn range(a)\n    return a\n", "takes 1");
    verified("? range(1)\nfn range(a)\n    return a\n");
}

/// The seven cases of the corpus: each translates and its Typed IR verifies.
#[test]
fn the_seven_cases_of_the_corpus_translate_and_verify() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/L1/");
    for case in [
        "range_literal",
        "range_literal_empty",
        "range_literal_max_int",
        "range_literal_size_limit",
        "range_literal_type_error",
        "for_range",
        "syntax_range_step",
    ] {
        verified(&std::fs::read_to_string(format!("{dir}{case}.az")).expect("the case"));
    }
}
