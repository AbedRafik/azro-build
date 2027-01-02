//! AZ-0171: the five methods of a string value — `upper`, `split`,
//! `contains`, `find` and `repeat` — on a receiver the translation types
//! `str` build their Typed IR forms through R60 to R62, R55 and R36, and
//! every refusal is by name, at its position: a receiver of another kind, a
//! method a string does not have, a wrong count of arguments, an argument of
//! another type, the empty separator and every form under `mem explicit`.

use azro_ir::{Module, verify::verify_module};
use azro_verify_pipeline::TranslationDiagnostic;

fn translated(name: &str, source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    azro_verify_pipeline::translate_module(
        &azro_parser::parse(source).expect("the program parses"),
        name,
        source,
    )
}

/// The program translates and its Typed IR verifies.
fn accepted(source: &str) -> Module {
    let module = translated("string_methods", source).unwrap_or_else(|diagnostics| {
        panic!("{source:?} is refused: {diagnostics:?}");
    });
    verify_module(&module).unwrap_or_else(|error| panic!("{source:?} does not verify: {error}"));
    module
}

/// The text of the Typed IR of `source`.
fn text(source: &str) -> String {
    azro_ir::printer::print_module(&accepted(source))
}

/// The lines of `text` that define a value with the form `form`, with their
/// written result type.
fn results<'t>(text: &'t str, form: &str) -> Vec<&'t str> {
    text.lines()
        .filter(|line| line.contains(&format!("= {form} ")))
        .collect()
}

/// The forms the corpus case builds, with their rows and the lines of the
/// case that build them.
const FORMS: [(&str, &str, u32); 5] = [
    ("str.upper", "-> dynamic", 1),
    ("str.split", "-> dynamic", 2),
    ("dyn.binop", "-> bool", 3),
    ("str.find", "-> int", 4),
    ("str.repeat", "-> dynamic", 5),
];

/// The recording of the corpus case `syntax_string_methods`: each call builds
/// its form, on a literal receiver boxed once, and no call reaches R50.
#[test]
fn the_five_methods_of_a_literal_receiver_translate_and_verify() {
    let text = text(
        "? \"abc\".upper()\n? \"a,b,c\".split(\",\")\n? \"abc\".contains(\"b\")\n? \"abc\".find(\"b\")\n? \"ab\".repeat(3)\n",
    );
    for (form, row, line) in FORMS {
        let lines = results(&text, form);
        assert_eq!(lines.len(), 1, "{form}: {text}");
        assert!(
            lines[0].starts_with("  %t") && lines[0].ends_with(&format!("{row} @{line}:3")),
            "{}",
            lines[0]
        );
    }
    assert!(
        results(&text, "dyn.binop")[0].contains("dyn.binop AZOP_IN"),
        "{text}"
    );
    assert_eq!(results(&text, "instance.call").len(), 0, "{text}");
    // Five receivers and three `str` arguments: one box each; the `bool` of
    // `contains` and the `int` of `find` are boxed once each for the print.
    assert_eq!(
        text.matches("= box ").count(),
        10,
        "each receiver and each `str` argument is boxed once: {text}"
    );
}

/// The five methods on a binding typed `str`: the same forms, the receiver
/// boxed once per call.
#[test]
fn the_five_methods_of_a_str_binding_translate_and_verify() {
    let text = text(
        "s = \"abc\"\n? s.upper()\n? s.split(\",\")\n? s.contains(\"b\")\n? s.find(\"b\")\n? s.repeat(2)\n",
    );
    for (form, row, line) in FORMS {
        let lines = results(&text, form);
        assert_eq!(lines.len(), 1, "{form}: {text}");
        let at = format!("{row} @{}:3", line + 1);
        assert!(lines[0].ends_with(&at), "{form}: {}", lines[0]);
    }
    // The binding is boxed once per call: five receivers, three arguments,
    // and the `bool` and the `int` printed.
    assert_eq!(text.matches("= box ").count(), 10, "{text}");
}

/// A parameter annotated `str`, a slice, a concatenation and an
/// interpolation are receivers the translation types `str`: the forms chain
/// on their results.
#[test]
fn the_methods_chain_on_a_parameter_a_slice_a_concatenation_and_an_interpolation() {
    let text = text(
        "fn shout(s: str)\n    ? s.upper()\n    ? s.split(\",\")\n    ? s.contains(\"a\")\n    ? s.find(\"a\")\n    ? s.repeat(2)\nshout(\"a,bc\")\n? (\"a\" + \"bc\").upper()\n? (\"a\" + \"bc\")[0:2].find(\"b\")\n? \"abc\"[0:2].split(\"a\")\n? (\"ab\" * 2).repeat(2)\nname = \"ab\"\n? $\"x$name\".contains(\"b\")\n",
    );
    for form in ["str.upper", "str.split", "str.find", "str.repeat"] {
        assert!(results(&text, form).len() >= 2, "{form}: {text}");
    }
    assert!(results(&text, "dyn.binop").len() >= 3, "{text}");
}

/// The corpus case translates and verifies.
#[test]
fn the_case_syntax_string_methods_of_the_corpus_translates_and_verifies() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/");
    let source =
        std::fs::read_to_string(format!("{dir}L1/syntax_string_methods.az")).expect("the case");
    accepted(&source);
}

/// The program is refused: its first diagnostic names `construct` at
/// `line`:`column`.
fn refused(source: &str, construct: &str, line: u32, column: u32) {
    let mut diagnostics = translated("string_methods", source).expect_err("the program is refused");
    let first = diagnostics.remove(0);
    assert!(
        first.message.contains(construct) && first.line == line && first.column == column,
        "{source:?}: {}:{}: {:?} does not name {construct:?} at {line}:{column}",
        first.line,
        first.column,
        first.message
    );
}

/// A receiver of another kind that holds no managed object (AZ-0353, the
/// decision (B-63)): one of the five methods on it is boxed and called
/// through R50, which raises the error 19 at run time. A receiver the IR
/// states to be a list or a dict is called the same way, its box as it is
/// (AZ-0358, the decision (B-69)): the rule V16 e of the verifier admits the
/// call alone on such a box.
#[test]
fn a_receiver_of_another_kind_is_boxed_and_called_through_r50() {
    for (source, method, line) in [
        ("? 1.upper()\n", "upper", 1),
        ("? 1.5.split(\",\")\n", "split", 1),
        ("? true.contains(\"a\")\n", "contains", 1),
        ("n = 2\n? n.foo()\n", "foo", 2),
        ("x = null\n? x.foo()\n", "foo", 2),
    ] {
        let text = text(source);
        let call = results(&text, "instance.call");
        assert_eq!(call.len(), 1, "{source:?}: {text}");
        assert!(
            call[0].contains(&format!("\"{method}\"")) && call[0].ends_with(&format!("@{line}:3")),
            "{}",
            call[0]
        );
        assert!(text.contains("= box "), "{text}");
        for form in ["str.upper", "str.split", "str.find"] {
            assert!(results(&text, form).is_empty(), "{form}: {text}");
        }
    }
    // The receiver is boxed before its arguments, and the call follows them.
    let text = text("n = 2\n? n.split(\",\")\n");
    let ops: Vec<&str> = text
        .lines()
        .filter(|line| line.contains(" = "))
        .map(|line| line.trim_start().split(' ').nth(2).unwrap_or(""))
        .collect();
    assert_eq!(
        ops,
        ["const.int", "box", "const.str", "box", "instance.call"],
        "{text}"
    );
}

/// A receiver the IR states to be a list or a dict is called through R50 the
/// same way (AZ-0358, the decision (B-69)): its box as it is, then the boxed
/// arguments, then `instance.call` naming the method at the line of the call;
/// no string form is built, as the rule V16 e of the verifier admits the call
/// alone on such a box.
#[test]
fn a_receiver_of_a_stated_list_or_dict_is_called_through_r50() {
    for (source, method, line) in [
        ("? [1, 2].find(1)\n", "find", 1),
        ("? {\"a\": 1}.repeat(2)\n", "repeat", 1),
        ("xs = [1]\n? xs.upper()\n", "upper", 2),
        ("d = {\"k\": 1}\n? d.upper()\n", "upper", 2),
    ] {
        let text = text(source);
        let call = results(&text, "instance.call");
        assert_eq!(call.len(), 1, "{source:?}: {text}");
        assert!(
            call[0].contains(&format!("\"{method}\"")) && call[0].ends_with(&format!("@{line}:3")),
            "{}",
            call[0]
        );
        assert!(
            text.contains("= list.new ") || text.contains("= dict.new "),
            "{text}"
        );
        for form in ["str.upper", "str.split", "str.find", "str.repeat"] {
            assert!(results(&text, form).is_empty(), "{form}: {text}");
        }
    }
}

/// A method a string does not have follows the same path (AZ-0353): the
/// string is boxed and R50 raises the error 19 at run time; no string form
/// is built.
#[test]
fn a_method_a_string_does_not_have_is_called_through_r50() {
    for source in [
        "? \"abc\".lower()\n",
        "? \"abc\".strip()\n",
        "? \"abc\".replace(\"a\", \"b\")\n",
        "s = \"ab\"\n? s.reverse()\n",
    ] {
        let text = text(source);
        let call = results(&text, "instance.call");
        assert_eq!(call.len(), 1, "{source:?}: {text}");
        assert!(
            call[0].contains("= instance.call %t") && text.contains("= box "),
            "{text}"
        );
        for form in ["str.upper", "str.split", "str.find", "str.repeat"] {
            assert!(results(&text, form).is_empty(), "{form}: {text}");
        }
    }
}

/// A wrong count of arguments is refused by name at the call; the form of
/// `split` without its argument names what it does in the language, and a
/// keyword argument too.
#[test]
fn a_wrong_count_of_arguments_is_refused_by_name_at_the_call() {
    for (source, construct) in [
        (
            "? \"abc\".upper(1)\n",
            "a call of `upper` of a string with 1 argument, where the method takes none",
        ),
        (
            "? \"abc\".upper(1, 2)\n",
            "a call of `upper` of a string with 2 arguments, where the method takes none",
        ),
        (
            "? \"abc\".split()\n",
            "`split` of a string without an argument, which splits on whitespace in the \
             language: that form is outside the native subset",
        ),
        (
            "? \"a,b\".split(\",\", \"c\")\n",
            "a call of `split` of a string with 2 arguments, where the method takes one separator",
        ),
        (
            "? \"abc\".contains()\n",
            "a call of `contains` of a string with 0 arguments, where the method takes one",
        ),
        (
            "? \"abc\".find(\"a\", \"b\")\n",
            "a call of `find` of a string with 2 arguments, where the method takes one",
        ),
        (
            "? \"ab\".repeat()\n",
            "a call of `repeat` of a string with 0 arguments, where the method takes one",
        ),
        (
            "? \"ab\".repeat(1, 2)\n",
            "a call of `repeat` of a string with 2 arguments, where the method takes one",
        ),
        (
            "? \"abc\".upper(x = 1)\n",
            "the method `upper` of a string with a keyword argument",
        ),
        (
            "? \"abc\".split(sep = \",\")\n",
            "the method `split` of a string with a keyword argument",
        ),
    ] {
        refused(source, construct, 1, 3);
    }
}

/// An argument of another type is refused by name at the call: the separator
/// and the part are `str`, the count is `int`.
#[test]
fn an_argument_of_another_type_is_refused_by_name() {
    for (source, construct) in [
        (
            "? \"abc\".split(1)\n",
            "argument 1 of `split` of a string: expected str, got int",
        ),
        (
            "? \"abc\".split([1])\n",
            "argument 1 of `split` of a string: expected str, got list",
        ),
        (
            "? \"abc\".find(1)\n",
            "argument 1 of `find` of a string: expected str, got int",
        ),
        (
            "? \"abc\".contains(1)\n",
            "argument 1 of `contains` of a string: expected str, got int",
        ),
        (
            "? \"ab\".repeat(\"2\")\n",
            "argument 1 of `repeat` of a string: expected int, got str",
        ),
        (
            "? \"ab\".repeat(true)\n",
            "argument 1 of `repeat` of a string: expected int, got bool",
        ),
        (
            "? \"ab\".repeat(1.5)\n",
            "argument 1 of `repeat` of a string: expected int, got float",
        ),
    ] {
        refused(source, construct, 1, 3);
    }
}

/// The empty separator of `split` is refused by name: outside the native
/// subset, the refusal says so. A separator a binding holds is not read at
/// the call: the service answers it.
#[test]
fn an_empty_literal_separator_is_refused_by_name() {
    refused(
        "? \"abc\".split(\"\")\n",
        "`split` of a string with an empty separator: the empty separator gives the list of the \
         characters in the language, which is outside the native subset",
        1,
        3,
    );
    for source in [
        "sep = \",\"\n? \"a,b\".split(sep)\n",
        "fn f(sep: str)\n    ? \"a,b\".split(sep)\nf(\",\")\n",
        "? \"a,b\".split(\",\" + \"\")\n",
    ] {
        assert_eq!(results(&text(source), "str.split").len(), 1, "{source:?}");
    }
}

/// Inside a `mem explicit` function every method is refused by name, as each
/// creates a managed object or reads one through its handle.
#[test]
fn every_method_is_refused_by_name_inside_a_mem_explicit_function() {
    for (call, construct) in [
        ("\"abc\".upper()", "`upper` of a string"),
        ("\"a,b\".split(\",\")", "`split` of a string"),
        ("\"abc\".contains(\"b\")", "`contains` of a string"),
        ("\"abc\".find(\"b\")", "`find` of a string"),
        ("\"ab\".repeat(2)", "`repeat` of a string"),
    ] {
        let source = format!("fn f() mem explicit\n    return {call}\nf()\n");
        refused(&source, construct, 2, 12);
        let diagnostics = translated("string_methods", &source).expect_err("refused");
        assert!(
            diagnostics[0].message.contains("E-MEM-MANAGED"),
            "{diagnostics:?}"
        );
    }
}

/// An instance keeps its method when a string bears the same name: the call
/// reaches R50, never a string form; the method of a class applies to its
/// arguments as before.
#[test]
fn an_instance_and_a_class_keep_their_method_of_the_name_of_a_string_method() {
    let instance_text = text(
        "class K\n    fn upper(self)\n        return 1\n    fn find(self, x)\n        return x\nlet k = K()\n? k.upper()\n? k.find(2)\n",
    );
    assert_eq!(
        results(&instance_text, "instance.call").len(),
        2,
        "{instance_text}"
    );
    for form in ["str.upper", "str.find"] {
        assert!(
            results(&instance_text, form).is_empty(),
            "{form}: {instance_text}"
        );
    }
    let module_text = text("class K\n    fn upper(self, x)\n        return x\n? K.upper(1, 2)\n");
    assert!(
        results(&module_text, "str.upper").is_empty(),
        "{module_text}"
    );
    assert!(
        module_text.contains("call @") || module_text.contains("dyn.call"),
        "{module_text}"
    );
}

/// The result of `find` is an `int` the arithmetic reads, the result of
/// `split` a list the built-ins and the loop read, and `contains` a `bool`.
#[test]
fn the_results_are_read_as_the_language_reads_them() {
    let text = text(
        "? \"abc\".find(\"b\") + 1\n? len(\"a,b\".split(\",\"))\n? \"a,b\".split(\",\")[0]\nparts = \"a,b\".split(\",\")\nfor p in parts\n    ? p\nif \"abc\".contains(\"b\")\n    ? \"yes\"\n",
    );
    assert!(text.contains("iadd"), "{text}");
    assert_eq!(results(&text, "str.split").len(), 3, "{text}");
    assert_eq!(text.matches("list.len").count(), 2, "{text}");
    assert_eq!(text.matches("list.get").count(), 2, "{text}");
    assert!(text.contains("br %"), "{text}");
    // No walk of a string and no call of R50: the parts are a list, the
    // membership a `bool`.
    assert_eq!(results(&text, "str.get").len(), 0, "{text}");
    assert_eq!(results(&text, "instance.call").len(), 0, "{text}");
}

/// The receiver is evaluated before the argument, and both before the
/// service: the calls of the functions that build them precede the form,
/// the receiver's first.
#[test]
fn the_receiver_then_the_argument_are_evaluated_before_the_service() {
    let text = text(
        "fn part()\n    return \"b\"\nfn whole()\n    return \"abc\"\n? whole().find(part())\n? whole().split(part())\n? whole().contains(part())\n",
    );
    /// The callee of every call of the text, in its order.
    fn callees(text: &str) -> Vec<&str> {
        text.lines()
            .filter(|line| line.contains("call @"))
            .map(|line| line.trim_start().split(' ').nth(3).unwrap_or(""))
            .collect()
    }
    // Each line of the body calls the receiver's function first and the
    // argument's second.
    let all = callees(&text);
    assert_eq!(all.len(), 6, "{text}");
    for pair in all.chunks(2) {
        assert!(
            pair[0].contains("whole") && pair[1].contains("part"),
            "{text}"
        );
    }
    for (seen, form) in ["str.find", "str.split", "dyn.binop"].iter().enumerate() {
        let at = text.find(&format!("= {form} ")).expect("the form is built");
        assert_eq!(
            callees(&text[..at]).len(),
            2 * (seen + 1),
            "{form}: its receiver and its argument are called before it: {text}"
        );
    }
}
