//! The return types that translate (AZ-0191; the decision (544)): `-> str`
//! joins `int`, `list` and `dict`. Every `return` of a `-> str` function
//! gives a `str`: a literal, a parameter typed `str`, a call of a `-> str`
//! function. A `return` of another type, a computed string (a string box the
//! Typed IR types `dynamic`, which no `ret` of a result `str` admits) and a
//! `return` without a value are refused by name. The result of a call of a
//! `-> str` function is typed `str` for its callers. `-> float` and `-> bool`
//! stay refused by name.

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// A literal, a parameter typed `str`, and a call of a `-> str` function
/// given to another.
const HELLO: &str = "fn greet() -> str\n    return \"Hello\"\nfn shout(g: str) -> str\n    \
                     return g\nfn chain() -> str\n    return shout(greet())\n? greet()\n? \
                     chain()\n";

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

fn refused(source: &str) -> TranslationDiagnostic {
    translated(source)
        .expect_err("the program is refused")
        .remove(0)
}

fn module(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

fn ops(module: &Module, name: &str, kept: impl Fn(&Op) -> bool) -> usize {
    function(module, name)
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| kept(&instruction.op))
        .count()
}

#[test]
fn a_function_annotated_str_translates_verifies_and_its_callers_read_a_str() {
    let module = module(HELLO);
    for name in ["greet", "shout", "chain"] {
        assert_eq!(function(&module, name).result, Type::Str, "{name}");
    }
    assert_eq!(ops(&module, "greet", |op| matches!(op, Op::ConstStr(_))), 1);
    assert_eq!(ops(&module, "chain", |op| matches!(op, Op::Call { .. })), 2);
    // The result of a call is typed `str`: each call is written `-> str`,
    // and the call inside `chain` gives the `str` its `return` gives.
    let calls: Vec<String> = print_module(&module)
        .lines()
        .filter(|line| line.contains("call @greet(") || line.contains("call @shout("))
        .map(str::to_owned)
        .collect();
    assert_eq!(calls.len(), 3, "{calls:?}");
    assert!(
        calls.iter().all(|line| line.contains("-> str")),
        "{calls:?}"
    );
}

#[test]
fn every_return_of_a_str_function_gives_a_str_or_is_refused_by_name() {
    let tail =
        "in `f`, a function annotated `-> str`: every `return` of the function gives a `str`";
    for (source, starts) in [
        ("fn f() -> str\n    return 1\n", "`return` of"),
        ("fn f() -> str\n    return [1]\n", "`return` of"),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.starts_with(starts) && diagnostic.message.ends_with(tail),
            "{source:?}: {}",
            diagnostic.message
        );
        assert_eq!(
            (diagnostic.line, diagnostic.function.as_str()),
            (2, "f"),
            "{source:?}"
        );
    }
    // A computed string is a `dynamic` box: refused by name, with its cause.
    {
        let source = "fn f(x: str) -> str\n    return x + \"!\"\n";
        let diagnostic = refused(source);
        assert!(
            diagnostic
                .message
                .starts_with("`return` of a computed string in `f`")
                && diagnostic.message.contains(tail),
            "{source:?}: {}",
            diagnostic.message
        );
        assert_eq!(
            (diagnostic.line, diagnostic.function.as_str()),
            (2, "f"),
            "{source:?}"
        );
    }
    // A `return` without a value, and a body that ends without one.
    for source in ["fn f() -> str\n    return\n", "fn f() -> str\n    ? 1\n"] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.ends_with(tail) && diagnostic.function == "f",
            "{source:?}: {diagnostic:?}"
        );
    }
}

#[test]
fn float_and_bool_stay_refused_by_name_and_a_str_parameter_crosses_as_it_does() {
    for source in [
        "fn f() -> float\n    return 1\n",
        "fn f() -> bool\n    return 1\n",
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message == "a return type other than `int`, `list`, `dict` and `str`",
            "{source:?}: {}",
            diagnostic.message
        );
        assert_eq!((diagnostic.line, diagnostic.function.as_str()), (1, "f"));
    }
    // A `str` parameter crosses a function boundary as it did (AZ-0140).
    let module = module("fn echo(s: str) -> str\n    return s\n? echo(\"a\")\n");
    assert_eq!(function(&module, "echo").result, Type::Str);
}
