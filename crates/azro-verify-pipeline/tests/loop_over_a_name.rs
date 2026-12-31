//! AZ-0188: a `for` loop over a name the translation cannot take is refused
//! by a text that names the name and the kind of its value (the decision
//! (550)): a parameter without an annotation is an integer (D0025), and the
//! refusal names the two annotations that translate; no call site decides the
//! kind of an argument. The refusal of a loop variable that already names a
//! local names the head of the loop, a list or a string. Any other iterable
//! keeps ``a `for` loop``.

use azro_ir::verify::verify_module;
use azro_ir::{Module, Op};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

const NEEDS: &str = "the loop needs a list, a dict or a string the compiler knows";

/// The refusal of a loop over the parameter `name` written without an
/// annotation.
fn parameter(name: &str) -> String {
    format!(
        "a `for` loop over `{name}`, a parameter without an annotation, which is an integer: \
         annotate it `{name}: str` to loop over its characters, or `{name}: list` to loop over its \
         elements"
    )
}

/// The refusal of a loop over `name`, whose kind the translation knows.
fn of_kind(name: &str, kind: &str) -> String {
    format!("a `for` loop over `{name}`, which is {kind}: {NEEDS}")
}

/// The refusal of a loop over `name`, whose kind the translation cannot tell.
fn untold(name: &str) -> String {
    format!("a `for` loop over `{name}`, whose kind the compiler cannot tell: {NEEDS}")
}

/// The refusal of a loop variable that already names a local.
fn loop_variable(name: &str, head: &str) -> String {
    format!(
        "the loop variable `{name}` of a `for` loop over {head}, which is already a local of the \
         function: the loop variable lives in the body of the loop alone in this slice"
    )
}

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    translate_module(&ast, "loop_over_a_name", source)
}

/// The diagnostics of the refusal of `source`; the first is the one of the
/// loop, in function `function` at `line` and `column` (from 1), and reads
/// `text` exactly.
fn refused(source: &str, function: &str, line: u32, column: u32, text: &str) {
    let diagnostics = translated(source).expect_err("the program is refused");
    let first = &diagnostics[0];
    assert!(
        first.function == function
            && first.line == line
            && first.column == column
            && first.message == text,
        "{source:?}: expected the refusal of `{function}` at {line}:{column}:\n{text}\ngot {}:{} `{}`:\n{}",
        first.line,
        first.column,
        first.function,
        first.message
    );
}

/// The module `source` translates to; the verifier admits it.
fn accepted(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the verifier admits it");
    module
}

fn ops(module: &Module) -> Vec<Op> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(|instruction| instruction.op.clone())
        .collect()
}

fn count(ops: &[Op], is: fn(&Op) -> bool) -> usize {
    ops.iter().filter(|op| is(op)).count()
}

fn is_str_get(op: &Op) -> bool {
    matches!(op, Op::StrGet { .. })
}

fn is_str_len(op: &Op) -> bool {
    matches!(op, Op::StrLen { .. })
}

fn is_list_get(op: &Op) -> bool {
    matches!(op, Op::ListGet { .. })
}

fn is_list_len(op: &Op) -> bool {
    matches!(op, Op::ListLen { .. })
}

/// `for c in s` over a parameter without an annotation is refused by the
/// text of the decision, at the position of the loop: the name, its integer
/// kind and the annotation that translates. The call decides nothing (D0025):
/// an argument that is a string is refused on its own.
#[test]
fn a_loop_over_a_parameter_without_an_annotation_names_the_annotations() {
    const S: &str = "fn f(s)\n    for c in s\n        ? c\n    return 0\nf(1)\n";
    refused(S, "f", 2, 5, &parameter("s"));
    // The program of the card: the string argument is a static type error of
    // its own, and the loop is refused as it is for an integer argument.
    let card = "fn f(s)\n    for c in s\n        ? c\nf(\"abc\")\n";
    refused(card, "f", 2, 5, &parameter("s"));
    let diagnostics = translated(card).expect_err("refused");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.function == "module"
                && diagnostic.line == 4
                && diagnostic.column == 3
                && diagnostic
                    .message
                    .contains("a str for a parameter of type int")),
        "{diagnostics:?}"
    );
    // The second parameter of a signature, and a parameter of a nested
    // function, are named the same way.
    refused(
        "fn f(xs, n)\n    for c in n\n        ? c\n    return 0\nf(1, 2)\n",
        "f",
        2,
        5,
        &parameter("n"),
    );
    refused(
        "fn outer()\n    fn inner(items)\n        for c in items\n            ? c\n    inner(1)\nouter()\n",
        "outer",
        3,
        9,
        &parameter("items"),
    );
    refused(
        "fn f(s) mem explicit -> int:\n    for c in s\n        ? c\n    return 1\nf(1)\n",
        "f",
        2,
        5,
        &parameter("s"),
    );
}

/// The two annotations the refusal names translate: a loop over a parameter
/// annotated `str` reads the length and the characters through R54 and R52;
/// over a parameter annotated `list` it reads the count and the elements
/// through R24 and R25.
#[test]
fn the_two_annotations_the_refusal_names_translate() {
    let string = ops(&accepted(
        "fn f(s: str)\n    for c in s\n        ? c\n    return 0\nf(\"abc\")\n",
    ));
    assert_eq!(count(&string, is_str_len), 1, "{string:?}");
    assert_eq!(count(&string, is_str_get), 1, "{string:?}");
    assert_eq!(count(&string, is_list_len), 0, "{string:?}");
    let list = ops(&accepted(
        "fn f(xs: list)\n    for x in xs\n        ? x\n    return 0\nf([1, 2])\n",
    ));
    assert_eq!(count(&list, is_list_len), 1, "{list:?}");
    assert_eq!(count(&list, is_list_get), 1, "{list:?}");
    assert_eq!(count(&list, is_str_len), 0, "{list:?}");
}

/// A loop over a name whose kind the translation knows names the kind: a
/// local of a scalar kind, a parameter annotated `int` (the text of a kind,
/// never the text of a parameter without an annotation), an instance, a
/// class box, a function value, and the same kinds through a module-level
/// binding read inside a function or bound at the top level of the file.
#[test]
fn a_loop_over_a_name_of_a_known_kind_names_the_kind() {
    for (source, function, line, column, name, kind) in [
        (
            "fn f()\n    n = 5\n    for x in n\n        ? x\n    return 0\nf()\n",
            "f",
            3,
            5,
            "n",
            "an `int`",
        ),
        (
            "fn f()\n    x = 1.5\n    for v in x\n        ? v\n    return 0\nf()\n",
            "f",
            3,
            5,
            "x",
            "a `float`",
        ),
        (
            "fn f()\n    b = true\n    for v in b\n        ? v\n    return 0\nf()\n",
            "f",
            3,
            5,
            "b",
            "a `bool`",
        ),
        (
            "fn f(n: int)\n    for x in n\n        ? x\n    return 0\nf(1)\n",
            "f",
            2,
            5,
            "n",
            "an `int`",
        ),
        // An unannotated parameter, assigned a value of another kind: named as
        // the local it then is.
        (
            "fn f(s)\n    s = 1.5\n    for v in s\n        ? v\n    return 0\nf(1)\n",
            "f",
            3,
            5,
            "s",
            "a `float`",
        ),
        (
            "class Point:\n    pass\nfn f()\n    p = Point()\n    for v in p\n        ? v\n    return 0\nf()\n",
            "f",
            5,
            5,
            "p",
            "an instance",
        ),
        (
            "class Point:\n    pass\nfn f()\n    k = Point\n    for v in k\n        ? v\n    return 0\nf()\n",
            "f",
            5,
            5,
            "k",
            "a class",
        ),
        (
            "fn g()\n    return 1\nfn f()\n    h = g\n    for v in h\n        ? v\n    return 0\nf()\n",
            "f",
            5,
            5,
            "h",
            "a function",
        ),
        (
            "class C:\n    fn m(self)\n        for x in self\n            ? x\nc = C()\nc.m()\n",
            "<class C>.m",
            3,
            9,
            "self",
            "an instance",
        ),
        (
            "n = 5\nfn f()\n    for x in n\n        ? x\n    return 0\nf()\n",
            "f",
            3,
            5,
            "n",
            "an `int`",
        ),
        (
            "class Point:\n    pass\np = Point()\nfn f()\n    for v in p\n        ? v\n    return 0\nf()\n",
            "f",
            5,
            5,
            "p",
            "an instance",
        ),
        (
            "class Point:\n    pass\nfn f()\n    for v in Point\n        ? v\n    return 0\nf()\n",
            "f",
            4,
            5,
            "Point",
            "a class",
        ),
        (
            "fn g()\n    return 1\nh = g\nfn f()\n    for v in h\n        ? v\n    return 0\nf()\n",
            "f",
            5,
            5,
            "h",
            "a function",
        ),
        (
            "n = 5\nfor x in n\n    ? x\n",
            "module",
            2,
            1,
            "n",
            "an `int`",
        ),
        (
            "x = 1.5\nfor v in x\n    ? v\n",
            "module",
            2,
            1,
            "x",
            "a `float`",
        ),
        (
            "b = true\nfor v in b\n    ? v\n",
            "module",
            2,
            1,
            "b",
            "a `bool`",
        ),
        (
            "fn g()\n    return 1\nh = g\nfor v in h\n    ? v\n",
            "module",
            4,
            1,
            "h",
            "a function",
        ),
        (
            "fn g()\n    return 5\nn = g()\nfor x in n\n    ? x\n",
            "module",
            4,
            1,
            "n",
            "an `int`",
        ),
    ] {
        refused(source, function, line, column, &of_kind(name, kind));
    }
}

/// A loop over a name whose kind the translation cannot tell says so: a
/// module-level binding whose value a call returns under two kinds, read
/// inside a function, and a name bound nowhere.
#[test]
fn a_loop_over_a_name_the_translation_cannot_classify_says_so() {
    refused(
        "fn pick(k)\n    if k\n        return [1, 2]\n    return \"ab\"\nxs = pick(1)\nfn f()\n    for x in xs\n        ? x\n    return 0\nf()\n",
        "f",
        7,
        5,
        &untold("xs"),
    );
    refused(
        "fn f()\n    for x in s\n        ? x\n    return 0\nf()\n",
        "f",
        2,
        5,
        &untold("s"),
    );
}

/// The refusal of a loop variable that already names a local names the head
/// of the loop: a string for a literal and for a parameter annotated `str`,
/// a list for a literal and for a parameter annotated `list`, inside a
/// function and at the top level.
#[test]
fn the_refusal_of_a_loop_variable_names_the_head_of_the_loop() {
    for (source, function, line, column, head) in [
        (
            "fn f()\n    c = 1\n    for c in \"abc\"\n        ? c\n    return 0\nf()\n",
            "f",
            3,
            5,
            "a string",
        ),
        (
            "fn f(s: str)\n    c = 1\n    for c in s\n        ? c\n    return 0\nf(\"ab\")\n",
            "f",
            3,
            5,
            "a string",
        ),
        (
            "c = 1\nfor c in \"abc\"\n    ? c\n",
            "module",
            2,
            1,
            "a string",
        ),
        (
            "fn f()\n    c = 1\n    for c in [1, 2]\n        ? c\n    return 0\nf()\n",
            "f",
            3,
            5,
            "a list",
        ),
        (
            "fn f(xs: list)\n    c = 1\n    for c in xs\n        ? c\n    return 0\nf([1, 2])\n",
            "f",
            3,
            5,
            "a list",
        ),
        (
            "c = 1\nfor c in [1, 2]\n    ? c\n",
            "module",
            2,
            1,
            "a list",
        ),
    ] {
        refused(source, function, line, column, &loop_variable("c", head));
    }
}

/// Any other iterable keeps the name of the statement: a literal of another
/// kind, an expression, a call, and the corpus case `for_not_iterable`.
#[test]
fn any_other_iterable_keeps_the_name_of_the_statement() {
    for source in [
        "fn f()\n    for x in 5\n        ? x\n    return 0\nf()\n",
        "fn f()\n    for x in \"a\" + \"b\"\n        ? x\n    return 0\nf()\n",
        "fn f()\n    for x in \"abc\"[0:2]\n        ? x\n    return 0\nf()\n",
    ] {
        refused(source, "f", 2, 5, "a `for` loop");
    }
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/L1/");
    let case = std::fs::read_to_string(format!("{dir}for_not_iterable.az")).expect("the case");
    refused(&case, "module", 2, 1, "a `for` loop");
}
