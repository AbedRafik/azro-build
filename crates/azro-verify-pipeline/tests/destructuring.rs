//! The destructuring assignment (AZ-0156): `let [a, b] = xs`, `[a, b] = xs`
//! without `let` and `let {k: v} = d` are a sequence of bindings read from
//! the collection at run time, with the forms the Typed IR already holds:
//! each name to `list.get` at its index, a rest to a new list built by
//! `list.new` of no element and a walk of `list.get` and `list.append`, each
//! value of a dict pattern to `dict.get` by its key. Every program translates
//! and its Typed IR passes the verifier. A count that differs, a list whose
//! length is not known before run time (no entry of the runtime raises the
//! error of the count), a pattern inside an arm of an `if` and a value of
//! another kind are refused by name.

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

/// The three cases of the corpus the native entry translates: each
/// translates and its Typed IR verifies.
#[test]
fn the_cases_of_the_corpus_translate_and_verify() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/L1/");
    for case in [
        "syntax_destructure_list",
        "syntax_destructure_dict",
        "syntax_rest_destructure",
    ] {
        verified(&std::fs::read_to_string(format!("{dir}{case}.az")).expect("the case"));
    }
}

#[test]
fn the_forms_translate_and_verify() {
    for source in [
        // A list pattern on a list literal, with `let` and without.
        "let [a, b] = [10, 20]\n? a + b\n",
        "m = 1\nn = 2\n[m, n] = [n, m]\n? m\n? n\n",
        // A tuple literal: the pattern binds its elements.
        "let [x, y] = (1, 2)\n? x + y\n",
        "let [x] = (7,)\n? x\n",
        // A rest: the elements that follow the names, a new list.
        "let [first, second, *rest] = [1, 2, 3, 4]\n? first + second\n? rest\n",
        "let [*all] = [1, 2]\n? all\n",
        "let [a, b, *rest] = [1, 2]\n? rest\n",
        "let [a, *rest] = (1, 2, 3)\n? a\n? rest\n",
        // The rest is a list the translation knows.
        "let [a, *rest] = [1, 2, 3]\nrest.append(4)\n? rest\n? len(rest)\n",
        // An empty pattern binds nothing.
        "let [] = []\n? 1\n",
        // A dict pattern: the shorthand, an alias, the keys it does not name
        // ignored.
        "let {name, age: years} = {\"name\": \"Ada\", \"age\": 36}\n? name\n? years\n",
        "{\"name\": who} = {\"name\": \"Ada\", \"age\": 36}\n? who\n",
        "d = {\"a\": 1, \"b\": 2}\n{a: x} = d\n? x\n",
        "let {a, b} = {\"b\": 2, \"a\": 1}\n? a + b\n",
        // A dict a parameter, a callee or a module-level binding gives.
        "fn f(d: dict)\n    let {k: v} = d\n    return v\n\n? f({\"k\": 3})\n",
        "fn make() -> dict:\n    return {\"k\": 4}\n\nlet {k: v} = make()\n? v\n",
        "d = {\"k\": 5}\nfn read()\n    let {k: v} = d\n    return v\n\n? read()\n",
        // A box of an unknown kind: R30 refuses it at run time when it is no
        // dict, as the index by a string key does.
        "fn pick(n)\n    if n\n        return {\"k\": 6}\n    return 7\n\nlet {k: v} = pick(1)\n? v\n",
        "d = {\"in\": {\"k\": 7}}\nlet {k: v} = d[\"in\"]\n? v\n",
        // Inside a function, in a loop, and a value of mixed kinds.
        "fn swap()\n    let [a, b] = (1, 2)\n    return b * 10 + a\n\n? swap()\n",
        "let [a, b] = [\"x\", [1, 2]]\n? a\n? b\n",
        "i = 0\nwhile i < 2\n    let [a, b] = [i, i + 1]\n    ? a + b\n    i = i + 1\n? i\n",
        "for x in [0, 1]\n    let [a, b] = [x, x]\n    ? a + b\n",
        // A list pattern after a dict pattern, on the same names.
        "let {a: n} = {\"a\": 3}\nlet [n, m] = [n, 4]\n? n + m\n",
    ] {
        verified(source);
    }
}

/// A list pattern is one `list.new` for the value, then one `list.get` per
/// name at a constant index; a rest adds one `list.new` of no element, one
/// `list.len` and the walk of a `list.get` and a `list.append`.
#[test]
fn a_list_pattern_is_a_list_new_and_one_get_per_name() {
    let plain = text("let [a, b] = [10, 20]\n? a + b\n");
    assert_eq!(plain.matches("list.new").count(), 1, "{plain}");
    assert_eq!(plain.matches("list.get").count(), 2, "{plain}");
    assert_eq!(plain.matches("list.len").count(), 0, "{plain}");
    assert!(plain.contains("list.new [%"), "{plain}");
    assert!(!plain.contains("list.append"), "{plain}");

    let rest = text("let [a, b, *rest] = [1, 2, 3]\n? rest\n");
    // The value, then the new list of the rest.
    assert!(rest.contains("list.new []"), "{rest}");
    assert_eq!(rest.matches("list.new").count(), 2, "{rest}");
    assert_eq!(rest.matches("list.len").count(), 1, "{rest}");
    // The two names, then the read of the walk.
    assert_eq!(rest.matches("list.get").count(), 3, "{rest}");
    assert_eq!(rest.matches("list.append").count(), 1, "{rest}");
}

/// A dict pattern is one `dict.new` for a literal value, then one
/// `dict.get` per entry, by the key written as a `const.str`.
#[test]
fn a_dict_pattern_is_one_dict_get_per_entry() {
    let text = text("let {name, age: years} = {\"name\": \"Ada\", \"age\": 36}\n? years\n");
    assert_eq!(text.matches("dict.new").count(), 1, "{text}");
    assert_eq!(text.matches("dict.get").count(), 2, "{text}");
    assert!(text.contains("const.str \"name\""), "{text}");
    assert!(text.contains("const.str \"age\""), "{text}");
}

/// The value is built once, from the values the names hold before the
/// statement: the swap reads the element of the new list, never the name.
#[test]
fn the_value_is_evaluated_once_before_the_names_are_bound() {
    let swap = text("m = 1\nn = 2\n[m, n] = [n, m]\n? m\n");
    let built = swap.find("list.new").expect("the value is built");
    let first = swap.find("list.get").expect("the first name is read");
    let second = swap.rfind("list.get").expect("the second name is read");
    assert!(built < first && first < second, "{swap}");
    // A function that reads the swapped names finds the module-level slots
    // the body stored.
    let stored =
        text("m = 1\nn = 2\n[m, n] = [n, m]\nfn read()\n    return m * 10 + n\n? read()\n");
    assert!(stored.contains("store.box $global.m"), "{stored}");
    assert!(stored.contains("store.box $global.n"), "{stored}");
}

/// A count that differs is refused by name, with the text of the language
/// reference, since no entry of the runtime raises it.
#[test]
fn a_count_that_differs_is_refused_by_name() {
    let short = "a destructuring `let` that names 3 value(s) where its list holds 2: the program stops with `list destructuring expected 3 value(s), got 2`";
    refused("let [x, y, z] = [1, 2]\n", short);
    refused("let [x, y, z] = (1, 2)\n", short);
    refused(
        "let [] = [1]\n",
        "a destructuring `let` that names 0 value(s)",
    );
    let long = "a destructuring `let` that names 2 value(s) where its list holds 3: the program stops with `list destructuring expected 2 value(s), got 3`";
    refused("let [a, b] = [1, 2, 3]\n", long);
    refused("[a, b] = [1, 2, 3]\n", long);
    // Too few before the rest.
    refused(
        "let [a, b, *rest] = [1]\n",
        "a destructuring `let` that names 2 value(s) before `*rest` where its list holds 1",
    );
    refused(
        "let [a, *rest] = []\n",
        "a destructuring `let` that names 1 value(s) before `*rest` where its list holds 0",
    );
}

/// A list whose length is known at run time alone is refused by name: the
/// count cannot be checked, since no entry of the runtime raises its error.
#[test]
fn a_list_whose_length_is_not_known_is_refused_by_name() {
    let unknown = "a destructuring `let` of a list pattern on a list whose length is not known before run time";
    refused("xs = [1, 2]\nlet [a, b] = xs\n", unknown);
    refused("xs = [1, 2]\n[a, b] = xs\n", unknown);
    refused("fn f(xs: list)\n    let [a] = xs\n\nf([1])\n", unknown);
    refused("let [a, b] = 0..2\n", unknown);
    refused("let [a] = [1, 2][0:1]\n", unknown);
    refused("let [a] = range(1)\n", unknown);
    refused(
        "fn make() -> list:\n    return [0, 1]\n\nlet [a] = make()\n",
        unknown,
    );
    // A value read from a dict, and a list a rest bound to a name.
    refused("d = {\"a\": [1, 2]}\nlet [x] = d[\"a\"]\n", unknown);
    refused(
        "let [a, *rest] = [1, 2, 3]\nlet [b, *tail] = rest\n? tail\n",
        unknown,
    );
}

#[test]
fn a_value_of_another_kind_is_refused_by_name() {
    // A dict pattern on a list, a list pattern on a dict.
    refused(
        "let {a: x} = [1]\n",
        "a destructuring `let` of a dict pattern on a list",
    );
    refused(
        "let [a] = {\"a\": 1}\n",
        "a destructuring `let` of a list pattern on a dict",
    );
    refused(
        "d = {\"a\": 1}\nlet [a] = d\n",
        "a destructuring `let` of a list pattern on a dict",
    );
    // A scalar or a string.
    refused(
        "let [a] = 5\n",
        "a destructuring `let` of a list pattern on an `int`",
    );
    refused(
        "let {a: x} = \"abc\"\n",
        "a destructuring `let` of a dict pattern on a `str`",
    );
    refused(
        "let {a: x} = 1.5\n",
        "a destructuring `let` of a dict pattern on a `float`",
    );
    refused(
        "let [a] = true\n",
        "a destructuring `let` of a list pattern on a `bool`",
    );
    // A parameter without annotation is an `int` (decision D0025).
    refused(
        "fn f(x)\n    let [a] = x\n\nf([1])\n",
        "a destructuring `let` of a list pattern on an `int`",
    );
}

/// A pattern inside an arm of an `if` is refused by name, on either arm.
#[test]
fn a_pattern_inside_an_arm_of_an_if_is_refused_by_name() {
    let inside = "a destructuring `let` inside an arm of an `if`";
    refused("if 1\n    let [a] = [1]\n    ? a\n", inside);
    refused(
        "if 0\n    ? 0\nelse:\n    let {a: v} = {\"a\": 1}\n    ? v\n",
        inside,
    );
    refused(
        "if 1\n    let [a] = [1]\nelse:\n    let [a] = [2]\n? a\n",
        inside,
    );
    refused("unless 0\n    [a] = [1]\n? a\n", inside);
    // The condition of the `if` may read a name a pattern bound before it.
    verified("let [a] = [1]\nif 1\n    ? a\n");
}

/// A name a loop carries cannot hold the box a pattern read: the rule of the
/// loop on a boxed value refuses the rebinding, as it refuses any assignment
/// of a box to a carried name.
#[test]
fn a_rebinding_inside_a_loop_is_refused_by_the_rule_of_the_loop() {
    refused(
        "let [m, n] = [1, 2]\nwhile 1\n    [m, n] = [n, m]\n    ? m\n",
        "the local `m`, which the loop assigns and which holds a boxed value",
    );
}

/// A destructuring inside a `mem explicit` function is a managed construct
/// of the domain: refused by name, with E-MEM-MANAGED.
#[test]
fn a_destructuring_inside_a_mem_explicit_function_is_refused_by_name() {
    refused(
        "fn f() mem explicit\n    let [a] = [1]\n    return a\n\n? f()\n",
        "E-MEM-MANAGED",
    );
    refused(
        "fn f() mem explicit\n    let {a: v} = {\"a\": 1}\n    return v\n\n? f()\n",
        "E-MEM-MANAGED",
    );
}

/// The refusal names its position: the statement, inside a function or at
/// the top level.
#[test]
fn a_refusal_names_its_position() {
    let diagnostic = refusal("let [x, y, z] = [1, 2]\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (1, 1),
        "{diagnostic:?}"
    );
    let diagnostic = refusal("fn f(xs: list)\n    let [a] = xs\n\nf([1])\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 5),
        "{diagnostic:?}"
    );
    assert_eq!(diagnostic.function, "f", "{diagnostic:?}");
    let diagnostic = refusal("if 1\n    let [a] = [1]\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 5),
        "{diagnostic:?}"
    );
}

/// A nested pattern and a default value do not parse: the parser refuses
/// them before the translation.
#[test]
fn a_nested_pattern_and_a_default_value_do_not_parse() {
    for source in [
        "let [[a], b] = [[1], 2]\n",
        "let [a = 1] = []\n",
        "let [a, b, *rest, c] = [1, 2, 3, 4]\n",
        "let {a: [b]} = {\"a\": [1]}\n",
    ] {
        assert!(azro_parser::parse(source).is_err(), "{source:?} parses");
    }
}
