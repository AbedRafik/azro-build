//! The slice of a list (AZ-0066): `xs[a:b]` and `xs[a:b:step]` on a list the
//! translation knows build a new list at run time, with the forms the Typed
//! IR already holds: one `list.new` of no element, the bounds settled on the
//! length of the list through `list.len`, then a walk of `list.get` and
//! `list.append`. Every program translates and its Typed IR passes the
//! verifier. A step that is not an integer literal, an operand the translation
//! does not know to be a list and a bound of another kind than `int` are
//! refused by name; a step of zero raises at run time (AZ-0155,
//! `run_time_errors.rs`).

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

/// The text of the Typed IR of `source`.
fn text(source: &str) -> String {
    azro_ir::printer::print_module(&verified(source))
}

/// The program is refused by the translation: its first diagnostic.
fn refusal(source: &str) -> TranslationDiagnostic {
    translated(source)
        .expect_err("the program is refused")
        .remove(0)
}

/// The program is refused by the translation, and its first diagnostic
/// names `construct`.
fn refused(source: &str, construct: &str) {
    let diagnostic = refusal(source);
    assert!(
        diagnostic.message.contains(construct),
        "{source:?}: {:?} does not name {construct:?}",
        diagnostic.message
    );
}

#[test]
fn the_forms_translate_and_verify() {
    for source in [
        // Both bounds, a start alone, an end alone, neither.
        "xs = [0, 1, 2]\n? xs[1:3]\n",
        "xs = [0, 1, 2]\n? xs[:2]\n",
        "xs = [0, 1, 2]\n? xs[1:]\n",
        "xs = [0, 1, 2]\n? xs[:]\n",
        "? [0, 1, 2][:]\n",
        // A negative bound counts from the end.
        "xs = [0, 1, 2]\n? xs[-2:]\n",
        "xs = [0, 1, 2]\n? xs[:-1]\n",
        "xs = [0, 1, 2]\n? xs[-100:]\n",
        "xs = [0, 1, 2]\n? xs[:-100]\n",
        // A bound out of range is clamped.
        "xs = [0, 1, 2]\n? xs[10:20]\n",
        "xs = [0, 1, 2]\n? xs[3:1]\n",
        // The step: positive, negative, one that wraps the increment.
        "xs = [0, 1, 2]\n? xs[::2]\n",
        "xs = [0, 1, 2]\n? xs[::-1]\n",
        "xs = [0, 1, 2]\n? xs[::-2]\n",
        "xs = [0, 1, 2]\n? xs[2:0:-1]\n",
        "xs = [0, 1, 2]\n? xs[-1::-1]\n",
        "xs = [0, 1, 2]\n? xs[::9223372036854775807]\n",
        "xs = [0, 1, 2]\n? xs[::-9223372036854775807]\n",
        // A bound that is a `bool` counts as 0 or 1.
        "xs = [0, 1, 2]\n? xs[true:]\n",
        "xs = [0, 1, 2]\n? xs[:false]\n",
        // A bound that is a value of another kind reaches R16 at run time:
        // the recorded type error.
        "xs = [0, 1, 2]\n? xs[1.0:2]\n",
        // A bound that is a parameter or an expression.
        "fn f(xs: list, a)\n    return xs[a:]\n\n? f([0, 1, 2], 1)\n",
        "fn g(xs: list, n)\n    return xs[:n - 1]\n\n? g([0, 1, 2], 3)\n",
        // A list the function received as a parameter.
        "fn f(xs: list)\n    return xs[1:]\n\n? f([0, 1, 2])\n",
        // The result of a callee annotated `-> list` (AZ-0320).
        "fn make() -> list:\n    return [0, 1, 2]\n\n? make()[1:]\n",
        // The result is a list the translation knows.
        "xs = [0, 1, 2]\n? xs[1:][::-1]\n",
        "xs = [0, 1, 2]\n? len(xs[1:])\n",
        "xs = [0, 1, 2]\nys = xs[:]\nys.append(3)\n? ys\n? xs\n",
        "xs = [0, 1, 2]\n? xs[:] is xs\n",
        "fn f(xs: list)\n    ys = xs[::2]\n    for x in ys\n        ? x\n\nf([0, 1, 2])\n",
        // A range is a list.
        "? (0..5)[1:3]\n",
        // The folded slice of a string literal stays a constant.
        "? \"\"[1:]\n",
        "while 0\n    ? [1][0:1]\n",
        // The program of the native test of `source_to_native.rs`: a slice
        // of a list parameter inside a function, a copy.
        "fn tail(xs: list)\n    ys = xs[2:]\n    return ys\n\nxs = [0, 1, 2, 3, 4, 5]\nys = tail(xs)\nxs.append(6)\n? ys\n? xs\n? ys is xs\n",
    ] {
        verified(source);
    }
}

/// One `list.new` of no element, the length read for the bounds, then the
/// walk: one `list.get` and one `list.append` in the text of the Typed IR.
#[test]
fn a_slice_is_one_list_new_and_a_walk_of_a_get_and_an_append() {
    let text = text("xs = [0, 1, 2]\n? xs[1:]\n");
    assert!(text.contains("list.new []"), "{text}");
    assert_eq!(text.matches("list.new").count(), 2, "{text}");
    assert_eq!(text.matches("list.len").count(), 1, "{text}");
    assert_eq!(text.matches("list.get").count(), 1, "{text}");
    assert_eq!(text.matches("list.append").count(), 1, "{text}");
}

/// The operand is evaluated before the bounds, in source order: the element
/// of the operand's literal, then the literal itself, then the bound.
#[test]
fn the_operand_is_evaluated_before_the_bounds() {
    let text = text("fn a()\n    return 0\n\nfn b()\n    return 1\n\n? [a(), 5][b():]\n");
    let element = text.find("call @a").expect("the element is called");
    let operand = text.find("list.new").expect("the operand is built");
    let bound = text.find("call @b").expect("the bound is called");
    assert!(element < operand && operand < bound, "{text}");
}

/// A step of more than one guards the wrap of the increment; a step of one
/// or minus one does not need to, since an index of the body is in `0..n`.
#[test]
fn only_a_step_of_more_than_one_guards_the_wrap() {
    let guarded = text("xs = [0, 1, 2]\n? xs[::2]\n");
    let plain = text("xs = [0, 1, 2]\n? xs[::1]\n");
    let comparisons = |text: &str| text.matches("ilt").count() + text.matches("igt").count();
    // The walk of the step 2 compares the index to the stop, then the next
    // index to the index.
    assert_eq!(
        comparisons(&guarded),
        comparisons(&plain) + 1,
        "{guarded}\n{plain}"
    );
}

#[test]
fn a_step_of_zero_translates_and_a_step_that_is_not_a_literal_is_refused_by_name() {
    for source in [
        "xs = [1, 2]\n? xs[1:2:0]\n",
        "xs = [1, 2]\n? xs[::0]\n",
        "xs = [1, 2]\n? xs[::-0]\n",
    ] {
        // A step of zero raises at run time (AZ-0155, `run_time_errors.rs`).
        verified(source);
    }
    for source in [
        "fn f(xs: list, s)\n    return xs[::s]\n\n? f([1, 2], 2)\n",
        "xs = [1, 2]\n? xs[::1.0]\n",
        "xs = [1, 2]\n? xs[::true]\n",
    ] {
        refused(source, "a slice whose step is not an integer literal");
    }
}

#[test]
fn an_operand_the_translation_does_not_know_to_be_a_list_is_refused_by_name() {
    refused("? 5[0:1]\n", "a slice of an `int`");
    refused("? 1.5[0:1]\n", "a slice of a `float`");
    refused("d = {}\n? d[0:1]\n", "a slice of a dict");
    // The slice of a `str` value translates since AZ-0164 (`string_services.rs`).
    refused(
        "fn f(x)\n    return \"abc\"[::x]\n\n? f(1)\n",
        "a slice whose step is not an integer literal",
    );
    // A box of an unknown kind: a value read from a dict, the parameter of
    // a lambda without annotation, the result of a callee without annotation
    // (which `len` refuses as well). A callee annotated `-> list` gives a
    // list the translation knows (AZ-0320), sliced by the test above.
    let unknown = "a slice of a value the translation does not know to be a list";
    refused("d = {\"a\": [1, 2]}\n? d[\"a\"][0:1]\n", unknown);
    refused("? [1, 2].map(x => x[0:1])\n", unknown);
    refused("fn make():\n    return [0, 1]\n\n? make()[0:1]\n", unknown);
}

#[test]
fn a_bound_of_another_kind_than_a_box_is_refused_by_name() {
    refused(
        "xs = [1, 2]\n? xs[\"a\":]\n",
        "a slice whose bound is a `str`",
    );
    refused("? [1, 2][:null]\n", "a slice whose bound is the null value");
}

/// A loop over a slice written as the iterated expression waits for the
/// loop, which iterates a literal, a range or a name today (and a name
/// inside a function alone); the same slice bound to a name iterates.
#[test]
fn a_loop_over_a_slice_written_as_the_iterated_expression_is_refused_by_name() {
    // A slice of a negative step is a walk, not a list the loop can read:
    // refused by name, since AZ-0165 by the body as by the gate of the top
    // level, with the same construct.
    refused("xs = [1, 2]\nfor x in xs[::-1]\n    ? x\n", "a `for` loop");
}

/// The refusal names its position: the step for a step refused (one that is
/// not an integer literal; a step of zero raises at run time), the operand
/// for an operand refused.
#[test]
fn a_refusal_names_its_position() {
    let diagnostic = refusal("xs = [1, 2]\n? xs[1:2:s]\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 10),
        "{diagnostic:?}"
    );
    let diagnostic = refusal("xs = [1, 2]\n? 5[0:1]\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 3),
        "{diagnostic:?}"
    );
}

/// The four cases of the corpus that the native entry translates: each
/// translates and its Typed IR verifies; a step of zero raises at run time
/// (`run_time_errors.rs` binds the raise).
#[test]
fn the_cases_of_the_corpus_translate_and_verify() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/L1/");
    for case in [
        "slice_list",
        "slice_empty",
        "slice_bound_type_error",
        "slice_step_zero",
    ] {
        verified(&std::fs::read_to_string(format!("{dir}{case}.az")).expect("the case"));
    }
}
