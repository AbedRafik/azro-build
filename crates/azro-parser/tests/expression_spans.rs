//! The span of a bracketed or postfix expression, and of a statement, is the
//! text of that construct (card AZ-0098): it ends where the construct ends,
//! never with the token that follows it. `Parser::span` gives the next token
//! that was not consumed yet, so the end is taken from the last token of the
//! construct itself.

use azro_ast::{ExprKind, Module, Span, StmtKind};
use azro_parser::parse;

fn parsed(source: &str) -> Module {
    parse(source).unwrap_or_else(|error| panic!("{source:?} must parse: {error}"))
}

/// The initializer of the first statement of the source, a `let`.
fn initializer(source: &str) -> Span {
    let module = parsed(source);
    let StmtKind::Let { value, .. } = &module.stmts[0].node else {
        panic!("the first statement of {source:?} is not a `let`");
    };
    value.span
}

/// The statement written before the last one; the last one is `let b = 3`.
fn statement_before_the_last(source: &str) -> Span {
    let module = parsed(source);
    let count = module.stmts.len();
    assert!(count >= 2, "{source:?} has one statement only");
    module.stmts[count - 2].span
}

/// The span covers exactly `expected`: nothing of the token that follows.
fn covers(source: &str, span: Span, expected: &str) {
    assert_eq!(
        &source[span.start..span.end],
        expected,
        "the span of {expected:?} in {source:?}"
    );
}

/// Runs `pick` on the span and the kind of the initializer of the first
/// statement of the source, a `let`.
fn in_initializer<T>(source: &str, pick: impl FnOnce(Span, &ExprKind) -> T) -> T {
    let module = parsed(source);
    let StmtKind::Let { value, .. } = &module.stmts[0].node else {
        panic!("the first statement of {source:?} is not a `let`");
    };
    pick(value.span, &value.node)
}

#[test]
fn the_initializer_of_the_table_of_the_card_is_the_text_of_the_expression() {
    // The source, the span of its initializer and the text that span covers.
    // A newline or a statement follows every expression but the first.
    let sources = [
        ("let a = [1, 2]", Span::new(8, 14), "[1, 2]"),
        ("let a = [1, 2]\nlet b = 3", Span::new(8, 14), "[1, 2]"),
        ("let a = {x: 1}\nlet b = 3", Span::new(8, 14), "{x: 1}"),
        ("let a = (1, 2)\nlet b = 3", Span::new(8, 14), "(1, 2)"),
        ("let a = ()\nlet b = 3", Span::new(8, 10), "()"),
        ("let a = f(1)\nlet b = 3", Span::new(8, 12), "f(1)"),
        (
            "let a = f(1).g(2)\nlet b = 3",
            Span::new(8, 17),
            "f(1).g(2)",
        ),
        ("let a = f[1]\nlet b = 3", Span::new(8, 12), "f[1]"),
        ("let a = f.x\nlet b = 3", Span::new(8, 11), "f.x"),
        // A parenthesised expression was already measured correct.
        ("let a = (1)\nlet b = 3", Span::new(9, 10), "1"),
        ("let a = (1 + 2)\nlet b = 3", Span::new(9, 14), "1 + 2"),
    ];
    for (source, expected, text) in sources {
        let measured = initializer(source);
        assert_eq!(measured, expected, "the initializer of {source:?}");
        covers(source, measured, text);
    }
}

#[test]
fn an_expression_inside_another_ends_before_the_closing_token_of_the_other() {
    // The list is the argument of the call: its span stops at `]`, before the
    // `)` of the call.
    let source = "let a = f([1, 2])\nlet b = 3";
    let (call, argument) = in_initializer(source, |span, kind| match kind {
        ExprKind::Call { args, .. } => (span, args[0].span),
        _ => panic!("the initializer of {source:?} is not a call"),
    });
    assert_eq!(argument, Span::new(10, 16));
    covers(source, argument, "[1, 2]");
    assert_eq!(call, Span::new(8, 17));
    covers(source, call, "f([1, 2])");

    // A list in a list: the inner one stops before the comma that follows it.
    let source = "let a = [[1], 2]\nlet b = 3";
    let (outer, inner) = in_initializer(source, |span, kind| match kind {
        ExprKind::List(items) => (span, items[0].span),
        _ => panic!("the initializer of {source:?} is not a list"),
    });
    assert_eq!(inner, Span::new(9, 12));
    covers(source, inner, "[1]");
    assert_eq!(outer, Span::new(8, 16));
    covers(source, outer, "[[1], 2]");

    // A field access that is indexed stops at its name, before the bracket.
    let source = "let a = f.x[0]\nlet b = 3";
    let (index, object) = in_initializer(source, |span, kind| match kind {
        ExprKind::Index { object, .. } => (span, object.span),
        _ => panic!("the initializer of {source:?} is not an index"),
    });
    assert_eq!(object, Span::new(8, 11));
    covers(source, object, "f.x");
    assert_eq!(index, Span::new(8, 14));
    covers(source, index, "f.x[0]");
}

#[test]
fn a_statement_ends_where_its_last_token_ends() {
    // Every statement is followed by another one, `let b = 3`; the span of the
    // statement is everything before the newline that separates the two.
    let sources = [
        ("export", "export a\nlet b = 3"),
        ("import", "import math as m\nlet b = 3"),
        ("from import", "from strings import upper as up\nlet b = 3"),
        ("function", "fn f(x):\n    return 1\nlet b = 3"),
        ("class", "class A(B):\n    let x = 0\nlet b = 3"),
        ("if", "if x:\n    pass\nlet b = 3"),
        (
            "if, elif and else",
            "if x:\n    pass\nelif y:\n    pass\nelse:\n    pass\nlet b = 3",
        ),
        ("while", "while x:\n    break\nlet b = 3"),
        ("until", "until x:\n    break\nlet b = 3"),
        ("unless", "unless x:\n    pass\nelse:\n    pass\nlet b = 3"),
        ("for", "for i in [1, 2]:\n    pass\nlet b = 3"),
        ("repeat", "repeat 2:\n    pass\nlet b = 3"),
        (
            "match",
            "match x:\n    1:\n        pass\n    else:\n        pass\nlet b = 3",
        ),
        (
            "try",
            "try:\n    pass\ncatch e:\n    pass\nfinally:\n    pass\nlet b = 3",
        ),
    ];
    for (name, source) in sources {
        let expected = source
            .strip_suffix("\nlet b = 3")
            .expect("the statement `let b = 3` follows");
        let span = statement_before_the_last(source);
        assert_eq!(
            &source[span.start..span.end],
            expected,
            "the span of the {name} statement"
        );
    }
    // The spans the relaunch of the card measured.
    assert_eq!(
        statement_before_the_last("fn f(x):\n    return 1\nlet b = 3"),
        Span::new(0, 21)
    );
    assert_eq!(
        statement_before_the_last("if x:\n    pass\nlet b = 3"),
        Span::new(0, 14)
    );
}

#[test]
fn the_spans_that_were_correct_stay_correct() {
    // The directive ends at the last name of its list of profiles.
    let source = "@verify memory, bounds\nlet a = [1, 2]\n";
    let directive = parsed(source).verify.expect("the directive");
    assert_eq!(directive.span, Span::new(0, 22));
    covers(source, directive.span, "@verify memory, bounds");

    // The block of `mem explicit` ends at its last statement.
    let source = "mem explicit:\n    let x = 1\nlet b = 3";
    let module = parsed(source);
    let block = &module.mem_explicit_blocks[0];
    covers(source, block.keyword, "mem explicit");
    covers(source, block.span, "mem explicit:\n    let x = 1");

    // The statements of the body of a function end where they end, also when
    // the value of a `let` is a list.
    let source = "fn f(x):\n    let y = [1]\n    return y\nlet b = 3";
    let module = parsed(source);
    let StmtKind::FnDef(def) = &module.stmts[0].node else {
        panic!("the first statement of {source:?} is not a function");
    };
    assert_eq!(def.body[0].span, Span::new(13, 24));
    covers(source, def.body[0].span, "let y = [1]");
    assert_eq!(def.body[1].span, Span::new(29, 37));
    covers(source, def.body[1].span, "return y");
}
