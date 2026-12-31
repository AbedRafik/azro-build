//! `return a, b` is `return (a, b)` (AZ-0174, the decision (519)): the parser
//! builds the tuple the parentheses build, with the forms the parentheses
//! admit (a trailing comma, one value, a nested tuple). A `return` of one
//! value stays as it was, and a bare `return` stays `Return(None)`, ended
//! where its list is, at the end of the line, of the file or of the block
//! (AZ-0176, the decision (525)). A comma without its value is refused by
//! name at the comma, and no other statement changed.

use azro_ast::{Expr, ExprKind, Module, Span, Stmt, StmtKind};
use azro_parser::parse;

/// The one statement of the body of the function `f` of `source`: the file
/// holds that function.
fn return_statement(source: &str) -> Stmt {
    let module: Module = parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    let [statement] = &module.stmts[..] else {
        panic!("{source:?}: the file holds one function");
    };
    let StmtKind::FnDef(def) = &statement.node else {
        panic!("{source:?}: the statement is not a function");
    };
    let [statement] = &def.body[..] else {
        panic!("{source:?}: the body holds one statement");
    };
    statement.clone()
}

/// The value of the one `return` of the function `f` of `source`.
fn returned(source: &str) -> Expr {
    let statement = return_statement(source);
    let StmtKind::Return(value) = statement.node else {
        panic!("{source:?}: `{:?}` is not a `return`", statement.node);
    };
    value.unwrap_or_else(|| panic!("{source:?}: `return` carries no value"))
}

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

/// The offset of `part` in `source`, the first time it is written.
fn offset(source: &str, part: &str) -> usize {
    source
        .find(part)
        .unwrap_or_else(|| panic!("{part:?} is written in {source:?}"))
}

const NO_VALUE_BEFORE: &str = concat!(
    "expected a value before the comma after `return` (`return a, b` returns `(a, b)`), ",
    "got Comma"
);
const NO_VALUE_BETWEEN: &str = concat!(
    "expected a value between two commas after `return` (`return a, b` returns `(a, b)`), ",
    "got Comma"
);

/// The tuple of `return a, b` is the tuple of `return (a, b)`.
///
/// The first spelling is written with two spaces after `return`, so that every
/// value is at the offset it has between the parentheses: the two tuples are
/// compared with the spans of their values.
#[test]
fn a_return_with_commas_builds_the_tuple_the_parentheses_build() {
    for [bare, parenthesized] in [
        [
            "fn f(a, b)\n    return  a, b\n",
            "fn f(a, b)\n    return (a, b)\n",
        ],
        ["fn f()\n    return  1, 2\n", "fn f()\n    return (1, 2)\n"],
        [
            "fn f(a, b)\n    return  a, b, a\n",
            "fn f(a, b)\n    return (a, b, a)\n",
        ],
        // One value and a trailing comma: a tuple of one value.
        [
            "fn f(a, b)\n    return  a,\n",
            "fn f(a, b)\n    return (a,)\n",
        ],
        [
            "fn f(a, b)\n    return  a, b,\n",
            "fn f(a, b)\n    return (a, b,)\n",
        ],
        // A tuple between the commas stays nested.
        [
            "fn f(a, b)\n    return  (a, b), a\n",
            "fn f(a, b)\n    return ((a, b), a)\n",
        ],
        [
            "fn f(a, b)\n    return  a, (a, b)\n",
            "fn f(a, b)\n    return (a, (a, b))\n",
        ],
        // A value is the whole expression up to its comma.
        [
            "fn f(a, b)\n    return  a if b else a, a + b, f(a, b)\n",
            "fn f(a, b)\n    return (a if b else a, a + b, f(a, b))\n",
        ],
        [
            "fn f(a, b)\n    return  a, b if a else b\n",
            "fn f(a, b)\n    return (a, b if a else b)\n",
        ],
    ] {
        let bare_value = returned(bare);
        let parenthesized_value = returned(parenthesized);
        assert_eq!(bare_value.node, parenthesized_value.node, "{bare:?}");
        assert!(
            matches!(bare_value.node, ExprKind::Tuple(_)),
            "{bare:?}: `{:?}`",
            bare_value.node
        );
    }
}

/// The spans: the tuple covers its values alone (there is no parenthesis to
/// cover), from its first value to its last token, a trailing comma included;
/// the statement starts at `return`.
#[test]
fn the_tuple_spans_its_values_and_the_statement_starts_at_return() {
    for values in ["a, b", "a, b,", "a, b, a + b"] {
        let source = format!("fn f(a, b)\n    return {values}\n");
        let statement_text = format!("return {values}");
        let statement_at = offset(&source, &statement_text);
        let first = statement_at + "return ".len();

        let value = returned(&source);
        assert_eq!(
            value.span,
            Span::new(first, first + values.len()),
            "{values}"
        );

        let statement = return_statement(&source);
        assert_eq!(
            statement.span,
            Span::new(statement_at, statement_at + statement_text.len())
        );
        assert_eq!(statement.span.end, value.span.end);
    }
}

/// One value and no comma: the value is the expression it is, not a tuple; the
/// statement is `return` to the value, as before.
#[test]
fn a_return_of_one_value_stays_the_value() {
    let source = "fn f(a, b)\n    return a\n";
    let value = returned(source);
    assert_eq!(value.node, ExprKind::Name("a".to_owned()));
    let a = offset(source, "a\n");
    assert_eq!(value.span, Span::new(a, a + 1));

    let statement = return_statement(source);
    let r#return = offset(source, "return");
    assert_eq!(statement.span, Span::new(r#return, a + 1));
}

/// A bare `return` stays: no value, the span of the word alone.
#[test]
fn a_bare_return_stays() {
    let source = "fn f(a, b)\n    return\n";
    let statement = return_statement(source);
    assert_eq!(statement.node, StmtKind::Return(None));
    let r#return = offset(source, "return");
    assert_eq!(
        statement.span,
        Span::new(r#return, r#return + "return".len())
    );
}

/// The end of the file ends the list, with or without a final newline: the
/// lexer emits a `Dedent` before `Eof` when the file ends inside a block, and
/// the list ends there too. The file without its final newline has the AST
/// of the file with it.
#[test]
fn the_end_of_the_file_ends_the_list() {
    for source in [
        "fn f(a, b)\n    return a, b",
        "fn f(a, b)\n    return a, b,",
        "fn f(a, b)\n    if a\n        return a, b",
        "fn f(a, b)\n    if a\n        return a, b,",
    ] {
        let at_end = parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
        let on_a_line = parse(&format!("{source}\n"))
            .unwrap_or_else(|error| panic!("{source:?} with a final newline: {error}"));
        assert_eq!(at_end, on_a_line, "{source:?}");
    }
}

/// The end of a file ends a bare `return` as it ends its list (AZ-0176, the
/// decision (525)): the lexer emits a `Dedent` before `Eof` when the file ends
/// inside a block, and the bare form ends there too. In the body of the
/// function or in a block nested under it, the statement is `Return(None)` of
/// the span of the word, and the file without its final newline has the AST of
/// the file with it.
#[test]
fn the_end_of_the_file_ends_a_bare_return() {
    for source in [
        "fn f(a, b)\n    return",
        "fn f(a, b)\n    if a\n        return",
        "fn f(a, b)\n    while a\n        return",
        "fn f(a, b)\n    if a\n        if b\n            return",
    ] {
        let at_end = parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
        let on_a_line = parse(&format!("{source}\n"))
            .unwrap_or_else(|error| panic!("{source:?} with a final newline: {error}"));
        assert_eq!(at_end, on_a_line, "{source:?}");
    }

    // The last line of the body: no value, the span of the word alone.
    let source = "fn f(a, b)\n    return";
    let statement = return_statement(source);
    assert_eq!(statement.node, StmtKind::Return(None));
    let r#return = offset(source, "return");
    assert_eq!(
        statement.span,
        Span::new(r#return, r#return + "return".len())
    );

    // In a block nested in the body: the one statement of the `if`.
    let module: Module = parse("fn f(a, b)\n    if a\n        return")
        .unwrap_or_else(|error| panic!("a bare `return` in an `if` at the end of a file: {error}"));
    let [statement] = &module.stmts[..] else {
        panic!("the file holds one function");
    };
    let StmtKind::FnDef(def) = &statement.node else {
        panic!("the statement is a function");
    };
    let [statement] = &def.body[..] else {
        panic!("the body holds the `if`");
    };
    let StmtKind::If { then_body, .. } = &statement.node else {
        panic!("the statement of the body is an `if`");
    };
    assert_eq!(then_body.len(), 1);
    assert_eq!(then_body[0].node, StmtKind::Return(None));
    let r#return = offset("fn f(a, b)\n    if a\n        return", "return");
    assert_eq!(
        then_body[0].span,
        Span::new(r#return, r#return + "return".len())
    );
}

/// A bare `return` in a one-line file is outside every function: refused at
/// the word, with or without a final newline, as one at the end of a block of
/// the top level of a file is, where the lexer emits its `Dedent`. The check
/// of the function comes first.
#[test]
fn a_bare_return_in_a_one_line_file_stays_outside_every_function() {
    for (source, line, column) in [
        ("return", 1, 1),
        ("return\n", 1, 1),
        ("if a\n    return", 2, 5),
        ("if a\n    return\n    pass\n", 2, 5),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {line}:{column}: `return` outside function"),
            "{source:?}"
        );
    }
}

/// At the end of a file without its newline, the bare form alone is admitted:
/// what follows `return` is refused as it is on a line, at its position.
#[test]
fn the_end_of_the_file_refuses_what_a_line_refuses() {
    for (source, line, column, message) in [
        ("fn f()\n    return ,", 2, 12, NO_VALUE_BEFORE),
        ("fn f()\n    return 1,, 2", 2, 14, NO_VALUE_BETWEEN),
        ("fn f()\n    return )", 2, 12, "unexpected token `RParen`"),
        (
            "fn f()\n    return 1, )",
            2,
            15,
            "unexpected token `RParen`",
        ),
        (
            "fn f()\n    return ;",
            2,
            12,
            "unexpected token `Semicolon`",
        ),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {line}:{column}: {message}"),
            "{source:?}"
        );
    }
}

/// The list is a loop: a long list is read without a depth of recursion.
#[test]
fn a_long_list_is_read_without_recursion() {
    const COUNT: usize = 10_000;
    let values = vec!["a + b"; COUNT].join(", ");
    let source = format!("fn f(a, b)\n    return {values}\n");
    let value = returned(&source);
    let ExprKind::Tuple(items) = value.node else {
        panic!("a tuple");
    };
    assert_eq!(items.len(), COUNT);
}

/// A comma without its value is refused by name, at the comma.
#[test]
fn a_comma_without_its_value_is_refused_by_name_at_the_comma() {
    for (source, line, column, message) in [
        ("fn f()\n    return , 1\n", 2, 12, NO_VALUE_BEFORE),
        ("fn f()\n    return ,\n", 2, 12, NO_VALUE_BEFORE),
        ("fn f()\n    return ,,,,,\n", 2, 12, NO_VALUE_BEFORE),
        ("fn f()\n    return 1,, 2\n", 2, 14, NO_VALUE_BETWEEN),
        ("fn f()\n    return 1, , 2\n", 2, 15, NO_VALUE_BETWEEN),
        ("fn f()\n    return 1,,,,\n", 2, 14, NO_VALUE_BETWEEN),
        // In a block: the position of the comma, on its line.
        (
            "fn f(a)\n    if a\n        return 1,, 2\n    return 0\n",
            3,
            18,
            NO_VALUE_BETWEEN,
        ),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {line}:{column}: {message}"),
            "{source:?}"
        );
    }
}

/// A token that is no value after a comma is refused at its position, as any
/// expression that does not start is.
#[test]
fn a_token_that_is_no_value_is_refused_at_its_position() {
    for (source, line, column, token) in [
        ("fn f()\n    return 1, 2)\n", 2, 16, "RParen"),
        ("fn f()\n    return 1, 2; ? 3\n", 2, 16, "Semicolon"),
        ("fn f()\n    return 1, )\n", 2, 15, "RParen"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {line}:{column}: unexpected token `{token}`"),
            "{source:?}"
        );
    }
}

/// No other statement changed: a comma is a token of `return` alone, and
/// `return` outside a function is refused as before.
#[test]
fn no_other_statement_changed() {
    assert_eq!(
        diagnostic("return 1, 2\n"),
        "parse error: 1:1: `return` outside function"
    );
    assert_eq!(
        diagnostic("? 1, 2\n"),
        "parse error: 1:4: unexpected token `Comma`"
    );
    assert_eq!(
        diagnostic("raise 1, 2\n"),
        "parse error: 1:8: unexpected token `Comma`"
    );
    assert_eq!(
        diagnostic("let a, b = 1, 2\n"),
        "parse error: 1:6: expected `=`, got Comma"
    );
}
