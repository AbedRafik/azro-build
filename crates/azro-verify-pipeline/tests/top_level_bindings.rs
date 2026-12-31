//! The bindings of the top level of a file around a function of the same
//! name (AZ-0192; the decision (548)). A function stays callable before its
//! text; a binding written after its definition is admitted and shadows the
//! function from then on; a function defined after a binding of its name is
//! refused by name at its definition, by a `let`, a plain assignment, a
//! destructuring `let` or a `for` variable.

use azro_ir::verify::verify_module;
use azro_verify_pipeline::TranslationDiagnostic;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The first diagnostic of the refusal of `source`, which must be refused.
fn refused(source: &str) -> TranslationDiagnostic {
    azro_verify_pipeline::translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The refusal of a function `name` defined after a binding of `name`.
fn refusal_of(name: &str) -> String {
    format!(
        "the function `{name}` is defined after a binding of `{name}` at the top level of the file: \
         the binding shadows the function from the binding on; declare the function under another \
         name, or bind the name after its definition"
    )
}

/// The definition is refused by name at its position, for the four kinds
/// of binding of the top level.
#[test]
fn a_function_defined_after_a_binding_of_its_name_is_refused_at_its_definition() {
    for (source, line, name) in [
        ("let g = 5\nfn g(a)\n    return a\n? g(1)\n", 2, "g"),
        ("g = 5\nfn g(a)\n    return a\n? g(1)\n", 2, "g"),
        (
            "let [g, x] = [1, 2]\nfn g(a)\n    return a + x\n? g(1)\n",
            2,
            "g",
        ),
        (
            "for g in [1, 2]\n    ? g\nfn g()\n    return 1\n? g()\n",
            3,
            "g",
        ),
        ("let h = 1\nfn h()\n    return 1\n? h()\n", 2, "h"),
        // Two bindings, the second a plain assignment, then the definition.
        ("let g = 5\ng = 6\n? g\nfn g(a)\n    return a\n", 4, "g"),
    ] {
        let diagnostic = refused(source);
        assert_eq!(diagnostic.function, "module", "{source}");
        assert_eq!((diagnostic.line, diagnostic.column), (line, 1), "{source}");
        assert_eq!(diagnostic.message, refusal_of(name), "{source}");
    }
}

/// The program of the finding: `v` would hold the lambda while the
/// interpreter read the function; refused at the definition, before `v`.
#[test]
fn a_binding_then_a_definition_of_the_name_is_refused_before_the_read_of_the_name() {
    let diagnostic = refused(
        "let f = (a, b = 10) => a + b\nfn f(a, b = 2)\n    return a * b\nlet v = f\n? v(5)\n",
    );
    assert_eq!((diagnostic.line, diagnostic.column), (2, 1));
    assert_eq!(diagnostic.message, refusal_of("f"));
}

/// A function of the file is callable before its text.
#[test]
fn a_function_stays_callable_before_its_text() {
    translated("? g(21)\nfn g(a)\n    return a\n? g(1)\n");
}

/// A binding written after the definition is admitted; from then on the
/// name is a local, and a call of it is refused as a call of a local. A read
/// of the name gives the bound value.
#[test]
fn a_binding_after_a_definition_is_admitted_and_the_name_becomes_a_local() {
    let diagnostic = refused("fn g(a)\n    return a\nlet g = 5\n? g(1)\n");
    assert!(
        diagnostic
            .message
            .contains("a call of `g`, which is a local of the function"),
        "{}",
        diagnostic.message
    );
    translated("fn g(a)\n    return a\nlet g = 5\ng = 6\n? g\n");
}
