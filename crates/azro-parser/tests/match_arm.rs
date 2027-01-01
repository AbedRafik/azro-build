//! The arm of a `match` (AZ-0217, the decision (577)): its optional guard,
//! `1 if n > 0:`, read on the pattern at the level below the conditional
//! expression; several patterns are the `|` expression; `_` is a name. A
//! bare conditional expression in a pattern or in a guard is a parse error.

use azro_parser::parse;

/// The AST of a source that must parse, as its `Debug` writes it.
fn debug(source: &str) -> String {
    format!("{:?}", parse(source).expect("the source parses"))
}

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn a_guard_is_read_on_its_arm() {
    let text = debug("fn f(n)\n    match n:\n        1 if n > 0:\n            ? 1\n");
    assert!(text.contains("guard: Some("), "{text}");
    assert!(text.contains("Int(1)"), "{text}");
    // The guard is not an `if` statement nested in the body.
    assert!(!text.contains("If {"), "{text}");
}

#[test]
fn several_patterns_take_a_guard_and_an_arm_may_have_none() {
    let text = debug(
        "fn f(x)\n    match x:\n        (1 | 2) if x:\n            ? 1\n        _ if x > 2:\n            ? 2\n        _:\n            ? 3\n",
    );
    assert_eq!(text.matches("guard: Some(").count(), 2, "{text}");
    assert_eq!(text.matches("guard: None").count(), 1, "{text}");
    // Parentheses add no node: the pattern of the first arm is one `|`.
    assert_eq!(text.matches("op: BitOr").count(), 1, "{text}");
    assert_eq!(text.matches("node: Name(\"_\")").count(), 2, "{text}");
}

#[test]
fn a_bare_conditional_expression_in_a_pattern_or_a_guard_is_a_parse_error() {
    assert_eq!(
        diagnostic("fn f(n)\n    match n:\n        1 if n > 0 else 2:\n            ? 1\n"),
        "parse error: 3:20: expected indented block, got Else"
    );
    assert_eq!(
        diagnostic(
            "fn f(n)\n    match n:\n        1:\n            ? 1\n        else if n > 0:\n            ? 2\n"
        ),
        "parse error: 5:14: expected indented block, got If"
    );
    assert_eq!(
        diagnostic("fn f(n)\n    match n:\n        1, 2:\n            ? 1\n"),
        "parse error: 3:10: expected indented block, got Comma"
    );
    // Between parentheses the conditional expression is a pattern (which
    // the translation refuses by name).
    assert!(
        debug("fn f(n)\n    match n:\n        (1 if n else 2):\n            ? 1\n")
            .contains("IfExpr"),
        "the parenthesized conditional expression is a pattern"
    );
}
