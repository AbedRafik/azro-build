//! A run-time value error with a text of its own (AZ-0155), the bare right
//! side of a pipeline (AZ-0166) and `return a, b` (AZ-0159, the decision
//! (504)) on the Typed IR, before LLVM.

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

/// The program is refused by the translation, and its first diagnostic
/// names `construct`.
fn refused(source: &str, construct: &str) {
    let diagnostic = translated(source)
        .expect_err("the program is refused")
        .remove(0);
    assert!(
        diagnostic.message.contains(construct),
        "{source:?}: {:?} does not name {construct:?}",
        diagnostic.message
    );
}

fn corpus(case: &str) -> String {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/");
    std::fs::read_to_string(format!("{dir}{case}.az")).expect("the case")
}

/// A step of zero: the path ends with `raise.err` of the code 9 and the
/// static text, and no list is built for the walk.
#[test]
fn a_step_of_zero_raises_at_run_time_with_the_code_and_the_text() {
    let text = text("xs = [0, 1, 2, 3, 4, 5]\n? xs[1:2:0]\n");
    assert!(text.contains("const.int 9"), "{text}");
    assert!(
        text.contains("const.str \"value error: slice step cannot be zero\""),
        "{text}"
    );
    assert_eq!(text.matches("raise.err").count(), 1, "{text}");
    // The list of the literal alone: the walk of the slice is not built.
    assert_eq!(text.matches("list.new").count(), 1, "{text}");
    assert_eq!(text.matches("list.append").count(), 0, "{text}");
}

/// The bounds are evaluated before the raise: both constants of the written
/// bounds stand in the block that ends with `raise.err`.
#[test]
fn the_bounds_are_evaluated_before_the_raise() {
    let printed = text("fn f(xs: list)\n    ? xs[7:8:0]\n\nf([0])\n");
    let raise = printed.find("raise.err").expect("the raise");
    let before = &printed[..raise];
    let block = before.rfind("\n\n").map_or(before, |at| &before[at..]);
    assert!(block.contains("const.int 7"), "{printed}");
    assert!(block.contains("const.int 8"), "{printed}");
    assert!(block.contains("list.len"), "{printed}");
    let printed = text("fn f(xs: list, a)\n    ? xs[a:8:0]\n\nf([0], 1)\n");
    let before = &printed[..printed.find("raise.err").expect("the raise")];
    assert!(before.contains("const.int 8"), "{printed}");
}

/// A step that is not an integer literal stays refused by name.
#[test]
fn a_step_that_is_not_an_integer_literal_is_refused_by_name() {
    for source in [
        "fn f(xs: list, s)\n    ? xs[::s]\n\nf([0], 1)\n",
        "fn f(xs: list)\n    ? xs[::1 + 1]\n\nf([0])\n",
    ] {
        refused(source, "a slice whose step is not an integer literal");
    }
}

/// The corpus case `slice_step_zero` translates and verifies.
#[test]
fn the_case_slice_step_zero_of_the_corpus_translates_and_verifies() {
    verified(&corpus("L1/slice_step_zero"));
}

/// A list of a run-time length: the length is read once, the count compared,
/// and a mismatch ends the path with the text of the retired interpreter,
/// spelled with the count read.
#[test]
fn a_list_of_a_run_time_length_is_checked_at_run_time() {
    let text = text("xs = [1, 2]\nlet [a, b] = xs\n? a + b\n");
    assert_eq!(text.matches("list.len").count(), 1, "{text}");
    assert_eq!(text.matches("list.get").count(), 2, "{text}");
    assert!(text.contains("ieq"), "{text}");
    assert!(text.contains("const.int 9"), "{text}");
    assert!(
        text.contains("const.str \"value error: list destructuring expected 2 value(s), got \""),
        "{text}"
    );
    assert_eq!(text.matches("value.text").count(), 1, "{text}");
    assert!(text.contains("AZOP_ADD"), "{text}");
    assert_eq!(text.matches("raise.err").count(), 1, "{text}");
    // The text follows the comparison of the count and the raise.
    let compare = text.find("ieq").expect("the comparison");
    let text_at = text.find("value.text").expect("the text");
    let raise = text.find("raise.err").expect("the raise");
    assert!(compare < text_at && text_at < raise, "{text}");
}

/// A rest is admitted when the length is at least the names before it, and
/// the rest is built from the length read once.
#[test]
fn a_rest_is_admitted_when_the_length_is_at_least_the_names() {
    let text = text("xs = [1, 2, 3]\nlet [a, *rest] = xs\n? rest\n");
    assert_eq!(text.matches("list.len").count(), 1, "{text}");
    assert!(text.contains("ige"), "{text}");
    assert!(
        text.contains(
            "const.str \"value error: list destructuring expected at least 1 value(s), got \""
        ),
        "{text}"
    );
    assert_eq!(text.matches("list.append").count(), 1, "{text}");
}

/// The forms of a value whose length is known at run time alone translate and
/// verify: a name, a parameter, a call, a slice, a range, a rest.
#[test]
fn the_forms_of_a_run_time_length_translate_and_verify() {
    for source in [
        "xs = [1, 2]\n[a, b] = xs\n? a + b\n",
        "fn f(xs: list)\n    let [a] = xs\n    return a\n\nf([1])\n",
        "fn make() -> list:\n    return [0, 1]\n\nlet [a] = make()\n? a\n",
        "let [a] = [1, 2][0:1]\n? a\n",
        "let [a, b] = 0..2\n? a + b\n",
        "let [a] = range(1)\n? a\n",
        "let [a, *rest] = [1, 2, 3]\nlet [b, *tail] = rest\n? tail\n",
        "t = (1, 2)\nlet [a, b] = t\n? a + b\n",
        "fn two()\n    return 1, 2\n\nlet [a, b] = two()\n? a + b\n",
        "let [] = [1, 2]\n? 1\n",
    ] {
        verified(source);
    }
}

/// A literal whose count differs keeps the refusal by name.
#[test]
fn a_literal_whose_count_differs_is_refused_by_name() {
    refused(
        "let [x, y] = [1]\n",
        "names 2 value(s) where its list holds 1",
    );
    refused("let [] = [1]\n", "names 0 value(s) where its list holds 1");
    refused("let [a, b, *r] = [1]\n", "names 2 value(s) before `*rest`");
}

/// `x |> f` is the call `f(x)`: a dynamic call through the function value.
#[test]
fn a_bare_right_side_is_the_call_of_its_callee() {
    let lambda = text("double = x => x * 2\n? 5 |> double\n");
    assert_eq!(lambda.matches("dyn.call").count(), 1, "{lambda}");
    let file = text("fn double(x)\n    return x * 2\n\n? 5 |> double\n");
    assert_eq!(file.matches("call ").count(), 1, "{file}");
    assert_eq!(file.matches("dyn.call").count(), 0, "{file}");
    let module = text("import list\n? [1, 2] |> list.sum\n");
    assert_eq!(module.matches("list.len").count(), 1, "{module}");
    assert_eq!(module.matches("list.get").count(), 1, "{module}");
    assert_eq!(module.matches("dyn.call").count(), 0, "{module}");
}

/// Anything else on the right stays refused by the rule of the call.
#[test]
fn anything_else_on_the_right_is_refused_by_name() {
    refused("? 5 |> 3\n", "a call whose callee is not a name");
    refused("? 5 |> double\n", "which is not a function of the file");
    refused(
        "v = 1\n? 5 |> v\n",
        "which is a module-level binding holding",
    );
    refused(
        "import list\n? [1] |> list.nope\n",
        "`nope` is not a name of the module",
    );
}

/// The corpus case `syntax_pipeline` translates and verifies.
#[test]
fn the_case_syntax_pipeline_of_the_corpus_translates_and_verifies() {
    verified(&corpus("L0/syntax_pipeline"));
}

/// `return a, b` builds the `tuple.new` of `return (a, b)`.
#[test]
fn a_return_of_two_values_is_a_tuple() {
    for source in [
        "fn two()\n    return 1, 2\n\n? two()\n",
        "fn two(a, b)\n    return a, b\n\n? two(1, 2)\n",
        "fn two()\n    return (1, 2)\n\n? two()\n",
    ] {
        let text = text(source);
        assert_eq!(text.matches("tuple.new").count(), 1, "{text}");
        assert_eq!(text.matches("list.new").count(), 0, "{text}");
    }
}

/// A tuple returned where the result is annotated `list` or `dict` is
/// refused by name.
#[test]
fn a_tuple_for_an_annotated_result_is_refused_by_name() {
    refused(
        "fn two() -> list:\n    return 1, 2\n\n? two()\n",
        "a tuple returned in a function whose result is annotated `list`",
    );
    refused(
        "fn two() -> dict:\n    return (1, 2)\n\n? two()\n",
        "a tuple returned in a function whose result is annotated `dict`",
    );
}
