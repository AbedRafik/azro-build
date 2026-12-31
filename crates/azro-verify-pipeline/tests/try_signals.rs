//! The signals that leave the blocks of a `try` are refused by name at the
//! position of the construct (AZ-0157): a `return`, a `break` or a
//! `continue` in the lifted body or in the `catch` clause, and a `raise`, a
//! `return`, a `break` or a `continue` in the body of a `finally`. The
//! translation admits none of the latter, which ended before in the refusal
//! V5 of the verifier (the merge of the two dead paths of the `try`). A
//! `raise` the `try` handles and a `break` in a loop of the `finally`
//! translate to a module the verifier accepts.

use azro_ir::verify::verify_module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

fn admitted(source: &str) {
    let module = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
}

#[test]
fn a_signal_in_the_body_of_a_finally_is_refused_by_name_at_its_position() {
    for (source, construct, line, column) in [
        (
            "? \"a\"\ntry\n    ? 1 // 0\ncatch e\n    ? \"caught\"\nfinally\n    raise \"in \
             finally\"\n",
            "a `raise` inside the body of a `finally`",
            7,
            5,
        ),
        (
            "fn f()\n    try\n        ? 1 // 0\n    finally\n        return 7\nf()\n",
            "a `return` inside the body of a `finally`",
            5,
            9,
        ),
        (
            "while 1\n    try\n        ? \"a\"\n    finally\n        break\n",
            "a `break` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
        (
            "while 1\n    try\n        ? \"a\"\n    finally\n        continue\n",
            "a `continue` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
        (
            "try\n    ? 1 // 0\nfinally\n    if 1\n        raise \"under an if\"\n",
            "a `raise` inside the body of a `finally`",
            5,
            9,
        ),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (line, column),
            "{source:?}: {}:{}: {}",
            diagnostic.line,
            diagnostic.column,
            diagnostic.message
        );
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
    }
}

#[test]
fn a_signal_in_the_body_or_the_clause_is_refused_by_name() {
    for (source, construct) in [
        (
            "fn f()\n    try\n        return 1\n    catch e\n        ? e\nf()\n",
            "a `return` inside the body of a `try`",
        ),
        (
            "fn f()\n    try\n        ? 1 // 0\n    catch e\n        return 1\nf()\n",
            "a `return` inside the body of a `catch`: the clause stands on the caught path of its \
             `try`",
        ),
        (
            "while 1\n    try\n        continue\n    catch e\n        ? e\n",
            "a `continue` inside the body of a `try`, outside a loop of the block",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
    }
}

#[test]
fn a_raise_the_try_handles_and_a_break_in_a_loop_of_the_finally_verify() {
    // A `raise` of the body reaches the clause.
    admitted("try\n    raise \"caught\"\ncatch e\n    ? e\n");
    // A `raise` of the clause ends the caught path alone.
    admitted("try\n    raise \"a\"\ncatch e\n    raise \"in catch\"\n");
    // A `try` nested in a `finally` is not admitted here: the `finally`
    // is translated on both paths of its `try`, the nested body is lifted
    // twice under one name, and the verifier refuses the module (V4).
    // The loop of the `finally` takes the `break` of its own body.
    admitted("try\n    ? 1\nfinally\n    while 1\n        break\n");
}
