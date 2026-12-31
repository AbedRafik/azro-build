//! `return a, b` on the Typed IR (AZ-0174, the decision (519)): the value the
//! parser builds is the tuple the parentheses build, so the translation
//! builds one `tuple.new` for either spelling and needs no change of its own.
//! A bare `return` stays, and a tuple returned where the result is annotated
//! `list` or `dict` is refused by name, at the tuple.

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

/// The Typed IR of `source` without the positions of its operations: the
/// forms of the program alone.
fn forms(source: &str) -> String {
    text(source)
        .lines()
        .map(|line| {
            line.split_whitespace()
                .filter(|token| !(token.starts_with('@') && token.contains(':')))
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The first diagnostic of a program the translation refuses.
fn refusal(source: &str) -> TranslationDiagnostic {
    translated(source)
        .expect_err("the program is refused")
        .remove(0)
}

/// The line of the Typed IR that holds `construct`.
fn line_of<'a>(text: &'a str, construct: &str) -> &'a str {
    text.lines()
        .find(|line| line.contains(construct))
        .unwrap_or_else(|| panic!("{construct:?} is not built:\n{text}"))
}

/// A comma after the first value builds one `tuple.new` of every value, at
/// the first value and on the line of the `return`: the module translates
/// and verifies, and no list is built in its place.
#[test]
fn a_return_with_commas_builds_one_tuple_new() {
    for source in [
        "fn f(a, b)\n    return a, b\n\n? f(1, 2)\n",
        "fn f()\n    return 1, 2\n\nx = f()\n? x\n",
        // A trailing comma: a tuple of one value, and a tuple of two.
        "fn f(a)\n    return a,\n\n? f(1)\n",
        "fn f(a, b)\n    return a, b,\n\n? f(1, 2)\n",
    ] {
        let text = text(source);
        assert_eq!(text.matches("tuple.new").count(), 1, "{source}\n{text}");
        assert_eq!(text.matches("list.new").count(), 0, "{source}\n{text}");
        assert!(
            line_of(&text, "tuple.new").ends_with("-> dynamic @2:12"),
            "{source}\n{text}"
        );
    }
    // Three values: one `tuple.new` of three boxes.
    let text = text("fn f(a)\n    return a, a, f(a)\n\n? f(1)\n");
    assert_eq!(text.matches("tuple.new").count(), 1, "{text}");
    assert!(
        line_of(&text, "tuple.new").contains("[%t1, %t2, %t3]"),
        "{text}"
    );
}

/// A tuple between the commas is a tuple of its own.
#[test]
fn a_nested_tuple_builds_a_tuple_new_of_its_own() {
    let text = text("fn f(a, b)\n    return (a, b), a\n\n? f(1, 2)\n");
    assert_eq!(text.matches("tuple.new").count(), 2, "{text}");
}

/// `return a, b` and `return (a, b)` build the same forms: the Typed IR of
/// the two spellings is the same once the positions are read.
#[test]
fn both_spellings_build_the_same_forms() {
    for [bare, parenthesized] in [
        [
            "fn f(a, b)\n    return a, b\n\n? f(1, 2)\n",
            "fn f(a, b)\n    return (a, b)\n\n? f(1, 2)\n",
        ],
        [
            "fn f()\n    return 1, 2\n\nx = f()\n? x\n",
            "fn f()\n    return (1, 2)\n\nx = f()\n? x\n",
        ],
        [
            "fn f(a)\n    return a,\n\n? f(1)\n",
            "fn f(a)\n    return (a,)\n\n? f(1)\n",
        ],
        [
            "fn f(a, b)\n    return a, b,\n\n? f(1, 2)\n",
            "fn f(a, b)\n    return (a, b,)\n\n? f(1, 2)\n",
        ],
        [
            "fn f(a, b)\n    return (a, b), a\n\n? f(1, 2)\n",
            "fn f(a, b)\n    return ((a, b), a)\n\n? f(1, 2)\n",
        ],
        [
            "fn f(a, b)\n    return a if b else a, a + b\n\n? f(1, 2)\n",
            "fn f(a, b)\n    return (a if b else a, a + b)\n\n? f(1, 2)\n",
        ],
    ] {
        // The positions alone differ: the parenthesis shifts every value.
        assert_ne!(text(bare), text(parenthesized), "{bare:?}");
        assert_eq!(forms(bare), forms(parenthesized), "{bare:?}");
    }
}

/// The caller destructures the tuple as it destructures a list (`let [a, b]`
/// is the form the language admits; `let a, b` is refused by the parser).
#[test]
fn the_caller_destructures_the_tuple_as_a_list() {
    let text = text("fn f()\n    return 1, 2\n\nlet [a, b] = f()\n? a + b\n");
    assert_eq!(text.matches("tuple.new").count(), 1, "{text}");
    assert_eq!(text.matches("list.get").count(), 2, "{text}");
    assert_eq!(text.matches("list.len").count(), 1, "{text}");
}

/// A tuple returned where the result is annotated `list` or `dict` is
/// refused by name, in the function, at its first value.
#[test]
fn a_tuple_for_an_annotated_result_is_refused_by_name() {
    for (annotation, kind) in [("list", "list"), ("dict", "dict")] {
        let source = format!("fn two() -> {annotation}:\n    return 1, 2\n\n? two()\n");
        let diagnostic = refusal(&source);
        assert_eq!(diagnostic.function, "two", "{source}");
        assert_eq!(diagnostic.line, 2, "{source}");
        assert_eq!(diagnostic.column, 12, "{source}");
        assert!(
            diagnostic.message.contains(&format!(
                "a tuple returned in a function whose result is annotated `{kind}`"
            )),
            "{source}: {:?}",
            diagnostic.message
        );
        // The refusal is the same for the tuple between parentheses.
        let parenthesized = format!("fn two() -> {annotation}:\n    return (1, 2)\n\n? two()\n");
        assert_eq!(
            refusal(&parenthesized).message,
            diagnostic.message,
            "{source}"
        );
    }
}

/// A bare `return` stays: the function returns no value and no tuple is built.
#[test]
fn a_bare_return_stays() {
    let text = text("fn f()\n    return\n\n? f()\n");
    assert_eq!(text.matches("tuple.new").count(), 0, "{text}");
    assert!(text.contains("fn @f() -> none"), "{text}");
}
