//! The file-level `@verify` directive (card AZ-0088, decision D-02): the first
//! node of a file, at most one, with the names of the profiles. A directive
//! that is not the first node, or that comes after a first one, is the error
//! E-VFY-DIR at its own position. The same text in a comment or in a string
//! literal is not a directive.

use azro_ast::{Module, Span, VerifyProfile};
use azro_diagnostics::{AzroError, ParseError};
use azro_parser::parse;

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

/// The parse error at the line and the column of the token at fault.
fn parse_error(source: &str) -> ParseError {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(AzroError::Parse(error)) => error,
        Err(other) => panic!("{source:?} gives another error, {other:?}"),
    }
}

/// The span of the first occurrence of `needle` in the source.
fn span_of(source: &str, needle: &str) -> Span {
    let start = source
        .find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"));
    Span::new(start, start + needle.len())
}

fn profiles_of(module: &Module) -> Vec<VerifyProfile> {
    module
        .verify
        .as_ref()
        .expect("the file carries the directive")
        .node
        .profiles
        .iter()
        .map(|profile| profile.node)
        .collect()
}

#[test]
fn the_directive_is_the_first_node_of_the_file_with_its_profiles_and_their_spans() {
    let source = "@verify memory, init, bounds, contracts\nlet x = 1\n";
    let module = parse(source).unwrap();
    assert_eq!(
        profiles_of(&module),
        vec![
            VerifyProfile::Memory,
            VerifyProfile::Init,
            VerifyProfile::Bounds,
            VerifyProfile::Contracts,
        ]
    );
    let directive = module.verify.as_ref().unwrap();
    assert_eq!(
        directive.span,
        span_of(source, "@verify memory, init, bounds, contracts")
    );
    let spans: Vec<Span> = directive
        .node
        .profiles
        .iter()
        .map(|profile| profile.span)
        .collect();
    assert_eq!(
        spans,
        vec![
            span_of(source, "memory"),
            span_of(source, "init"),
            span_of(source, "bounds"),
            span_of(source, "contracts"),
        ]
    );
    // The statements of the file follow, unchanged.
    assert_eq!(module.stmts.len(), 1);
    assert_eq!(module.stmts[0].span, span_of(source, "let x = 1"));
    assert!(module.mem_explicit_blocks.is_empty());
}

#[test]
fn every_profile_name_the_short_form_and_a_file_that_ends_with_the_directive_are_admitted() {
    use VerifyProfile::*;
    for (names, expected) in [
        ("memory", vec![Memory]),
        ("init", vec![Init]),
        ("bounds", vec![Bounds]),
        ("int", vec![Int]),
        ("contracts", vec![Contracts]),
        // The profile of decision D-08 (proposal section 6.6 and case 14).
        ("unsafe", vec![Unsafe]),
        ("all", vec![All]),
        ("memory, unsafe", vec![Memory, Unsafe]),
        (
            "memory,init,bounds,contracts",
            vec![Memory, Init, Bounds, Contracts],
        ),
    ] {
        let module = parse(&format!("@verify {names}")).unwrap();
        assert_eq!(profiles_of(&module), expected, "@verify {names}");
        assert_eq!(module.stmts.len(), 0, "@verify {names}");
    }
    // A profile written twice is carried twice; the set is the consumer's.
    let module = parse("@verify memory, memory\n").unwrap();
    assert_eq!(profiles_of(&module), vec![Memory, Memory]);
}

#[test]
fn blank_lines_and_comments_may_precede_the_directive() {
    let source = "# the file asks for verification\n\n@verify memory, contracts\n\nlet x = 1\n";
    let module = parse(source).unwrap();
    assert_eq!(
        profiles_of(&module),
        vec![VerifyProfile::Memory, VerifyProfile::Contracts]
    );
    assert_eq!(
        module.verify.as_ref().unwrap().span,
        span_of(source, "@verify memory, contracts")
    );
    assert_eq!(module.stmts.len(), 1);
}

#[test]
fn a_file_without_the_directive_carries_none() {
    for source in ["", "\n\n", "# @verify all\n", "let x = 1\n"] {
        let module = parse(source).unwrap();
        assert!(module.verify.is_none(), "{source:?}");
    }
}

#[test]
fn a_second_directive_is_the_error_e_vfy_dir_at_the_second_one() {
    assert_eq!(
        diagnostic("@verify memory\nlet x = 1\n@verify init\n"),
        "parse error: 3:1: E-VFY-DIR: misplaced or repeated `@verify` directive: \
         a file carries at most one directive, and the first one is at 1:1"
    );
    // The position of the first one counts the comment and the blank line before it.
    assert_eq!(
        diagnostic("# @verify all\n\n@verify memory\n@verify all\n"),
        "parse error: 4:1: E-VFY-DIR: misplaced or repeated `@verify` directive: \
         a file carries at most one directive, and the first one is at 3:1"
    );
    assert!(matches!(
        parse_error("@verify\n@verify\n"),
        ParseError::Expected { .. }
    ));
}

#[test]
fn a_directive_after_a_statement_is_the_error_e_vfy_dir() {
    let reason = "the directive is the first node of the file, before every statement";
    for (source, at) in [
        ("let x = 1\n@verify memory\n", "2:1"),
        ("pass\n@verify all\n", "2:1"),
        ("? 1\n? 2\n@verify bounds\n", "3:1"),
        ("fn f():\n    pass\n@verify init\n", "3:1"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "parse error: {at}: E-VFY-DIR: misplaced or repeated `@verify` directive: {reason}"
            ),
            "{source:?}"
        );
    }
}

#[test]
fn a_directive_inside_a_block_or_an_expression_is_the_error_e_vfy_dir() {
    let reason = "the directive is the first node of the file, before every statement";
    for (source, at) in [
        // The body of a function.
        ("fn f():\n    @verify contracts\n    pass\n", "2:5"),
        // The body of a class.
        ("class C:\n    @verify all\n", "2:5"),
        // The body of a control structure.
        ("if true:\n    pass\n    @verify memory\n", "3:5"),
        ("while true:\n    @verify memory\n", "2:5"),
        // An expression, an argument, a parameter and a type.
        ("let x = @verify memory\n", "1:9"),
        ("let x = f(@verify)\n", "1:11"),
        ("fn f(@verify):\n    pass\n", "1:6"),
        ("let x: @verify = 1\n", "1:8"),
        ("fn f(x: int) -> @verify:\n    pass\n", "1:17"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "parse error: {at}: E-VFY-DIR: misplaced or repeated `@verify` directive: {reason}"
            ),
            "{source:?}"
        );
    }
}

#[test]
fn the_same_text_in_a_comment_or_in_a_string_literal_is_not_a_directive() {
    // A comment that holds the text changes nothing.
    let module = parse("# @verify all\nlet x = 1\n").unwrap();
    assert!(module.verify.is_none());
    assert_eq!(module.stmts.len(), 1);

    // The text in a string literal is the value of the string.
    let module = parse("let s = \"@verify all\"\n").unwrap();
    assert!(module.verify.is_none());
    let azro_ast::StmtKind::Let { value, .. } = &module.stmts[0].node else {
        panic!("expected the binding of the string");
    };
    assert_eq!(
        value.node,
        azro_ast::ExprKind::Str("@verify all".to_string())
    );

    // The literal parts of an interpolated string, and the text of an
    // interpolation, are parts of the string.
    for source in [
        "? $\"@verify all\"",
        "? $\"$verify\"",
        "? $\"value: ${verify}\"",
    ] {
        let module = parse(source).unwrap();
        assert!(module.verify.is_none(), "{source:?}");
        assert_eq!(module.stmts.len(), 1, "{source:?}");
    }

    // After them, the directive is still the first node of the file.
    let module = parse("# @verify all\n@verify memory\n").unwrap();
    assert_eq!(profiles_of(&module), vec![VerifyProfile::Memory]);
}

#[test]
fn a_malformed_list_is_an_error_at_the_token_at_fault() {
    let names = "`memory`, `init`, `bounds`, `int`, `contracts`, `unsafe` or `all`";
    for (source, at, got) in [
        ("@verify foo\n", "1:9", "Ident(\"foo\")"),
        ("@verify\n", "1:8", "Newline"),
        ("@verify()\n", "1:8", "LParen"),
        ("@verify memory, foo\n", "1:17", "Ident(\"foo\")"),
        ("@verify memory,, init\n", "1:16", "Comma"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {at}: expected a profile of `@verify`: {names}, got {got}"),
            "{source:?}"
        );
    }
    // A list ends at the end of its line; a comment may close the line.
    for (source, at, got) in [
        ("@verify memory init\n", "1:16", "Ident(\"init\")"),
        ("@verify memory memory, init\n", "1:16", "Ident(\"memory\")"),
        ("@verify memory @verify init\n", "1:16", "Verify"),
    ] {
        let expected = format!(
            "parse error: {at}: expected the end of the directive (a line ending), got {got}"
        );
        assert_eq!(diagnostic(source), expected, "{source:?}");
    }
    assert_eq!(
        profiles_of(&parse("@verify memory # the profiles of this file\n").unwrap()),
        vec![VerifyProfile::Memory]
    );
    // The short form is written alone: the name at fault is reported.
    let alone =
        "expected the end of the directive: `all` selects every profile and is written alone";
    for (source, at, got) in [
        ("@verify all, memory\n", "1:14", "Ident(\"memory\")"),
        ("@verify memory, all\n", "1:17", "Ident(\"all\")"),
        ("@verify all, all\n", "1:14", "Ident(\"all\")"),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {at}: {alone}, got {got}"),
            "{source:?}"
        );
    }
}
