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

/// A module-level binding named `range`, `len` or `float` wins over the
/// built-in inside a function (BIND-7; the decision on F3 of the review of
/// LANG-28), as it does at the top level: a call of a binding that holds no
/// function is refused by name, and a `for` loop over a binding the module
/// body knows to be a list iterates that list.
#[test]
fn a_module_level_binding_named_like_a_built_in_wins_inside_a_function() {
    refused(
        "range = 5\nfn f()\n    return range(1, 2)\n? f()\n",
        "a call of `range`, which is a module-level binding holding an `int`",
    );
    refused(
        "float = 3\nfn f()\n    return float(3)\n? f()\n",
        "a call of `float`, which is a module-level binding holding an `int`",
    );
    refused(
        "len = 5\nxs = [1, 2]\nfn f()\n    return len(xs)\n? f()\n",
        "a call of `len`, which is a module-level binding holding an `int`",
    );
    refused(
        "range = [1, 2]\nfn f()\n    for x in range(2)\n        ? x\nf()\n",
        "a call of `range`, which is a module-level binding holding a list",
    );
    // The loop over the binding iterates the list the binding holds: the
    // function reads the module-level slot and its service of the lists.
    let text = azro_ir::printer::print_module(&verified(
        "range = [1, 2]\nfn f()\n    for x in range\n        ? x\nf()\n",
    ));
    let f = text
        .split("fn @f()")
        .nth(1)
        .unwrap_or_default()
        .split("fn @module")
        .next()
        .unwrap_or_default();
    assert!(f.contains("load.global $global.range"), "{text}");
    assert!(f.contains("list.len") && f.contains("list.get"), "{text}");
    assert!(!f.contains("list.new"), "{text}");
    // Without a binding of that name the built-in answers, as before.
    verified("fn f()\n    return range(1, 2)\n? f()\n");
}

/// A module-level binding that holds a function value is called through its
/// value inside a function (the lambda case of F-3 of the review of
/// VERIFY-74): `range = x => x * 2` / `fn f()` / `return range(3)` holds a
/// `dyn.call` in `fn @f`, on the box of `load.global`, and builds no list: the
/// built-in `range` does not answer. Before, the binding was not published to
/// the functions and the call built the list `[0, 1, 2]`.
#[test]
fn a_module_level_binding_that_holds_a_lambda_is_called_inside_a_function() {
    let text = azro_ir::printer::print_module(&verified(
        "range = x => x * 2\nfn f()\n    return range(3)\n? f()\n",
    ));
    let f = text
        .split("fn @f()")
        .nth(1)
        .unwrap_or_default()
        .split("fn @module")
        .next()
        .unwrap_or_default();
    assert!(f.contains("load.global $global.range"), "{text}");
    assert!(f.contains("dyn.call"), "{text}");
    assert!(!f.contains("list.new"), "{text}");
    // The statement form and the import of an alias of a built-in name
    // change nothing: the binding is called through its value.
    verified("len = xs => xs[0]\nfn f()\n    ? len([7, 8])\nf()\n");
    verified("float = x => x\nfn f()\n    return float(3)\n? f()\n");
}

/// A module-level binding named `print` wins over the print service inside a
/// function, as a statement and as a value (BIND-7: `print` is the print
/// service only when no statement binds the name): a binding that holds no
/// function is refused by name, as a call of a non-function value, and one
/// that holds a function is called through its value. The top level refuses
/// a `?` statement of its own after such a binding, as before. `release` is
/// recognised by its name as `print` is, inside a `mem explicit` function
/// alone, and a module-level binding of that name wins there too.
#[test]
fn a_module_level_binding_named_print_wins_over_the_print_service_inside_a_function() {
    for source in [
        "print = 5\nfn f()\n    print(3)\nf()\n",
        "print = 5\nfn f()\n    return print(3)\nf()\n",
        "print = [3]\nfn f()\n    ? print(3)\nf()\n",
    ] {
        let diagnostics = translated(source).expect_err("the program is refused");
        assert!(
            diagnostics[0]
                .message
                .contains("a call of `print`, which is a module-level binding"),
            "{source:?}: {:?}",
            diagnostics[0].message
        );
        assert_eq!(diagnostics[0].function, "f", "{source:?}");
    }
    // Neither form is the print service: the statement drops the value of
    // the call and the `return` hands it to the caller; the only `print` in
    // the function is the name of the slot of the binding.
    for source in [
        "print = x => x * 2\nfn f()\n    print(3)\nf()\n",
        "print = x => x * 2\nfn f()\n    return print(3)\n? f()\n",
    ] {
        let text = azro_ir::printer::print_module(&verified(source));
        let f = text
            .split("fn @f()")
            .nth(1)
            .unwrap_or_default()
            .split("fn @module")
            .next()
            .unwrap_or_default();
        assert!(f.contains("dyn.call"), "{source:?}: {text}");
        assert!(
            !f.lines()
                .any(|line| line.trim_start().starts_with("print ")),
            "{source:?}: {text}"
        );
    }
    // Without a binding of the name the print service answers, as before.
    verified("fn f()\n    print(3)\nf()\n");
    // `release` in a `mem explicit` function: the statement without a
    // binding of the name, a call of the binding with one.
    verified("fn f() mem explicit:\n    own o = alloc int(1)\n    release(o)\n    return 0\n");
    let diagnostics =
        translated("release = 5\nfn f() mem explicit:\n    own o = alloc int(1)\n    release(o)\n    return 0\n")
            .expect_err("the program is refused");
    assert!(
        diagnostics[0]
            .message
            .contains("a call of `release`, which is a module-level binding holding an `int`"),
        "{diagnostics:?}"
    );
}
