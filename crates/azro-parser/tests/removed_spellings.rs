//! The spellings that left the language (card AZ-0049): `def`, a parameter list
//! without parentheses, `True` and `False`, `none` and `None`. Each is rejected by
//! the parser with a diagnostic that names it and gives the form that stays. The
//! colon after a block head stays optional.

use azro_parser::parse;

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

/// The position of the token that starts at `column` on the first line.
fn at(column: usize) -> String {
    format!("parse error: 1:{column}: ")
}

#[test]
fn def_is_rejected_with_fn_at_the_head_of_a_statement() {
    assert_eq!(
        diagnostic("def add(a, b):\n    return a + b\n"),
        format!(
            "{}expected `fn` (`def` left the language), got `def`",
            at(1)
        ),
        "a block head keeps its colon"
    );
    // `async def` is the same spelling, at the same token.
    assert_eq!(
        diagnostic("async def f():\n    pass\n"),
        format!(
            "{}expected `fn` (`def` left the language), got `def`",
            at(7)
        )
    );
    assert_eq!(
        diagnostic("let x = 1\nif x\n    def f()\n        pass\n"),
        format!(
            "{}expected `fn` (`def` left the language), got `def`",
            "parse error: 3:5: "
        )
    );
}

#[test]
fn true_false_none_and_none_capitalised_are_rejected_in_expressions() {
    for (source, column, spelling, kept) in [
        ("? True", 3, "True", "true"),
        ("? False", 3, "False", "false"),
        ("? none", 3, "none", "null"),
        ("? None", 3, "None", "null"),
        ("x = True", 5, "True", "true"),
        ("if False\n    pass\n", 4, "False", "false"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "{at}expected `{kept}` (`{spelling}` left the language), got `{spelling}`",
                at = at(column)
            ),
            "{source:?}"
        );
    }
}

#[test]
fn the_spellings_are_rejected_as_names() {
    for (source, column, spelling, kept) in [
        ("let none = 1\n", 5, "none", "null"),
        ("fn f(True):\n    pass\n", 6, "True", "true"),
        ("class None:\n    pass\n", 7, "None", "null"),
        ("for True in [1]\n    pass\n", 5, "True", "true"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "{at}expected `{kept}` (`{spelling}` left the language), got `{spelling}`",
                at = at(column)
            ),
            "{source:?}"
        );
    }
}

#[test]
fn a_parameter_list_without_parentheses_is_rejected_with_the_kept_header() {
    assert_eq!(
        diagnostic("fn add a, b\n    return a + b\n"),
        format!(
            "{}invalid function parameters: the parameters of a function are written between parentheses: `fn add a, b` left the language; write `fn add(a, b)`",
            at(8)
        )
    );
    // A function without parameter writes its parentheses too.
    assert_eq!(
        diagnostic("fn zero\n    return 0\n"),
        format!(
            "{}invalid function parameters: the parentheses of a function are required, also for a function without parameter: write `fn zero()`",
            at(8)
        )
    );
    for source in [
        "fn zero:",
        "async fn f a\n    pass\n",
        "fn f a: int\n    pass\n",
    ] {
        assert!(
            diagnostic(source).contains("invalid function parameters: "),
            "{source:?} gives {}",
            diagnostic(source)
        );
    }
    // A type or a default makes the message general: the kept form is not the
    // list of the names.
    assert_eq!(
        diagnostic("fn f a: int\n    pass\n"),
        format!(
            "{}invalid function parameters: the parameters of `fn f` are written between parentheses",
            at(6)
        )
    );
}

#[test]
fn a_header_without_parentheses_at_the_end_of_a_block_in_a_file_without_its_final_newline_gives_the_kept_form()
 {
    // AZ-0189: the lexer closes a block with a `Dedent` before `Eof` when a
    // file ends without its final newline, so the message of a header
    // without parentheses names the kept form there too, as it does after a
    // line ending: the end of the line, of the file or of the block
    // (`Parser::at_end_of_line`).
    let kept = "invalid function parameters: the parameters of a function are written between parentheses: `fn inner a, b` left the language; write `fn inner(a, b)`";
    assert_eq!(
        diagnostic("fn outer()\n    fn inner a, b"),
        format!("parse error: 2:14: {kept}"),
        "a function nested in a function"
    );
    assert_eq!(
        diagnostic("fn outer()\n    fn inner a, b\n"),
        format!("parse error: 2:14: {kept}"),
        "the same file with its final newline"
    );
    assert_eq!(
        diagnostic("class C:\n    fn m a, b"),
        format!(
            "{}invalid function parameters: the parameters of a function are written between parentheses: `fn m a, b` left the language; write `fn m(a, b)`",
            "parse error: 2:10: "
        ),
        "a method of a class"
    );
    // A type still makes the message general, with or without the final
    // newline.
    for source in [
        "fn outer()\n    fn inner a: int",
        "fn outer()\n    fn inner a: int\n",
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "{}invalid function parameters: the parameters of `fn inner` are written between parentheses",
                "parse error: 2:14: "
            ),
            "{source:?}"
        );
    }
}

#[test]
fn a_variable_of_an_interpolated_string_is_rejected_like_the_spelling() {
    // The error sits at the string, whose token carries the name.
    assert_eq!(
        diagnostic("? $\"value: $None\""),
        format!(
            "{}expected `null` (`None` left the language), got `None`",
            at(3)
        )
    );
    assert!(parse("? $\"value: $none_value\"").is_ok());
}

#[test]
fn the_kept_forms_and_the_optional_colon_still_parse() {
    for source in [
        "fn add(a, b)\n    return a + b\n",
        "fn add(a, b):\n    return a + b\n",
        "fn zero()\n    return 0\n",
        "fn zero():\n    pass\n",
        "async fn f()\n    pass\n",
        "? true\n? false\n? null\n",
        "if true:\n    pass\n",
        "let none_value = 1\n? none_value\n",
        "? lambda x, y: x + y\n",
        "? [1, 2].map(x => x * 2)\n",
    ] {
        assert!(parse(source).is_ok(), "{source:?} must parse");
    }
}

#[test]
fn every_rejection_is_a_parse_error() {
    for source in [
        "def f()\n    pass\n",
        "? True",
        "? False",
        "? none",
        "? None",
        "fn f a\n    pass\n",
        "fn f\n    pass\n",
    ] {
        let text = diagnostic(source);
        assert!(text.starts_with("parse error: "), "{source:?} gives {text}");
        assert!(!text.contains("type error"), "{source:?} gives {text}");
    }
}

/// A `Removed` token of a spelling the lexer never emits, which a caller of
/// `Parser::new` may build, is a parse error and never a panic: the reduced
/// case of the token soup of the fuzz target of the front end (AZ-0163).
#[test]
fn a_removed_spelling_the_lexer_never_emits_is_a_parse_error() {
    use azro_diagnostics::{Location, ParseError};
    use azro_lexer::{Token, TokenKind};
    use azro_parser::Parser;

    for spelling in ["", "x", "true", "NULL"] {
        let tokens = vec![Token::new(TokenKind::Removed(spelling), 0, 0)];
        let mut parser = Parser::new(tokens, "");
        match parser.parse_module() {
            Err(ParseError::Expected { loc, expected, got }) => {
                assert_eq!(loc, Location { line: 1, column: 1 }, "{spelling:?}");
                assert_eq!(
                    expected,
                    format!("a spelling of the language (`{spelling}` is not one)"),
                    "{spelling:?}"
                );
                assert_eq!(got, format!("`{spelling}`"), "{spelling:?}");
            }
            other => panic!("{spelling:?} gives {other:?}"),
        }
    }
}
