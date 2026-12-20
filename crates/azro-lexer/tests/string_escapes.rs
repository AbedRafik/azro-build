//! String escapes of string literals (card AZ-0059): the value of each of the six forms, one
//! diagnostic per rejection rule, the boundary values, and the escapes that stay as they were.

use azro_lexer::{TokenKind, lex};

/// The kinds of the tokens of a source, without the line ends and the end of the file.
fn kinds(source: &str) -> Vec<TokenKind> {
    let tokens =
        lex(source).unwrap_or_else(|error| panic!("{source:?}: expected tokens, got {error}"));
    tokens
        .into_iter()
        .map(|token| token.kind)
        .filter(|kind| !matches!(kind, TokenKind::Newline | TokenKind::Eof))
        .collect()
}

/// The value of the only string literal of a source.
fn string(source: &str) -> String {
    match kinds(source).pop() {
        Some(TokenKind::Str(value)) => value,
        other => panic!("{source:?}: expected one string literal, got {other:?}"),
    }
}

/// The parts of the only interpolated string of a source: the literal and expression texts as
/// the token carries them.
fn parts(source: &str) -> Vec<String> {
    match kinds(source).pop() {
        Some(TokenKind::InterpStr(parts)) => parts,
        other => panic!("{source:?}: expected one interpolated string, got {other:?}"),
    }
}

/// The text of the lex error of a source: `<line>:<column>: <text>`.
fn error(source: &str) -> String {
    match lex(source) {
        Err(error) => error.to_string(),
        Ok(tokens) => panic!("{source:?}: expected a lex error, got {tokens:?}"),
    }
}

const SHORT: &str = "escape `\\u` takes exactly 4 hexadecimal digits, 3 found";
const NON_HEX: &str = "takes only hexadecimal digits, and `G` is not one";
const SURROGATE: &str = "names a surrogate value (U+D800 to U+DFFF), not a character";
const ABOVE: &str = "is above U+10FFFF, the largest character";

#[test]
fn the_six_forms_give_their_characters() {
    for (source, value) in [
        ("\"\\b\"", "\u{0008}"),
        ("\"\\f\"", "\u{000C}"),
        ("\"\\v\"", "\u{000B}"),
        ("\"\\x41\"", "A"),
        ("\"\\u0041\"", "A"),
        ("\"\\U00000041\"", "A"),
        ("'\\x41'", "A"),
        ("\"\\x61\\u0062\\U00000063\"", "abc"),
        ("\"a\\bb\"", "a\u{8}b"),
    ] {
        assert_eq!(string(source), value, "{source}");
    }
}

#[test]
fn the_digits_are_ascii_hexadecimal_of_either_case_and_the_letters_are_fixed() {
    assert_eq!(string("\"\\x4a\\x4A\""), "JJ");
    assert_eq!(string("\"\\u00e9\\u00E9\""), "éé");
    assert_eq!(string("\"\\U000000e9\\U000000E9\""), "éé");
    assert_eq!(string("\"\\U0001F600\""), "\u{1F600}");
    // `x` and `u` are lower case and `U` is upper case: another letter is not a form.
    for introducer in ['X', 'B', 'F', 'V'] {
        assert_eq!(
            error(format!("\"\\{introducer}41\"").as_str()),
            format!("1:4: invalid escape `\\{introducer}`")
        );
    }
}

#[test]
fn xhh_names_the_character_u_00hh_and_never_a_byte() {
    for value in 0..=0xFFu32 {
        let source = format!("\"\\x{value:02X}\"");
        let expected = char::from_u32(value).unwrap().to_string();
        assert_eq!(string(&source), expected, "{source}");
    }
    assert_eq!(string("\"\\xE9\""), "é");
    assert_eq!(string("\"\\xE9\""), string("\"\\u00E9\""));
    // Two escapes are two characters: they do not make the two bytes of UTF-8 of one.
    assert_eq!(string("\"\\xC3\\xA9\""), "Ã©");
}

#[test]
fn the_boundary_values_are_characters() {
    assert_eq!(string("\"\\x00\\u0000\\U00000000\\0\""), "\0\0\0\0");
    assert_eq!(string("\"\\x7F\\x80\\xFF\""), "\u{7F}\u{80}\u{FF}");
    for (source, value) in [
        ("\"\\uFFFF\"", "\u{FFFF}"),
        ("\"\\uD7FF\"", "\u{D7FF}"),
        ("\"\\uE000\"", "\u{E000}"),
        ("\"\\U0000D7FF\"", "\u{D7FF}"),
        ("\"\\U0000E000\"", "\u{E000}"),
        ("\"\\U0010FFFE\"", "\u{10FFFE}"),
        ("\"\\U0010FFFF\"", "\u{10FFFF}"),
    ] {
        assert_eq!(string(source), value, "{source}");
    }
}

#[test]
fn a_surrogate_is_rejected() {
    for escape in [
        "uD800",
        "uDFFF",
        "ud800",
        "U0000D800",
        "U0000DFFF",
        "U0000dBfF",
    ] {
        assert_eq!(
            error(format!("\"\\{escape}\"").as_str()),
            format!("1:2: escape `\\{escape}` {SURROGATE}"),
            "{escape}"
        );
    }
}

#[test]
fn a_value_above_the_largest_character_is_rejected() {
    for escape in ["U00110000", "U00110001", "UFFFFFFFF", "Uffffffff"] {
        assert_eq!(
            error(format!("\"\\{escape}\"").as_str()),
            format!("1:2: escape `\\{escape}` {ABOVE}"),
            "{escape}"
        );
    }
}

#[test]
fn a_digit_count_below_the_count_of_the_form_is_rejected() {
    for (source, text) in [
        (
            "\"\\x4\"",
            "1:2: escape `\\x` takes exactly 2 hexadecimal digits, 1 found",
        ),
        (
            "\"\\x\"",
            "1:2: escape `\\x` takes exactly 2 hexadecimal digits, 0 found",
        ),
        (
            "\"\\u041\"",
            "1:2: escape `\\u` takes exactly 4 hexadecimal digits, 3 found",
        ),
        (
            "\"\\u\"",
            "1:2: escape `\\u` takes exactly 4 hexadecimal digits, 0 found",
        ),
        (
            "\"\\U0041\"",
            "1:2: escape `\\U` takes exactly 8 hexadecimal digits, 4 found",
        ),
        (
            "\"\\U\"",
            "1:2: escape `\\U` takes exactly 8 hexadecimal digits, 0 found",
        ),
    ] {
        assert_eq!(error(source), text, "{source}");
    }
}

#[test]
fn the_digits_end_at_the_closing_quote_a_line_break_a_backslash_and_the_end_of_the_source() {
    for (source, position) in [
        ("\"\\u04\"", "1:2"),
        ("\"a\\u04\"", "1:3"),
        // A line ending inside the literal is a character of it, after the escape.
        ("\"a\\u04\nb\"", "1:3"),
        ("\"a\\u04\r\nb\"", "1:3"),
        ("\"a\\u04\rb\"", "1:3"),
        // The backslash of the next escape.
        ("\"a\\u04\\nb\"", "1:3"),
        ("\"a\\u04\\\"", "1:3"),
        // The end of the source.
        ("\"a\\u04", "1:3"),
    ] {
        assert_eq!(
            error(source),
            format!("{position}: escape `\\u` takes exactly 4 hexadecimal digits, 2 found"),
            "{source:?}"
        );
    }
    assert_eq!(
        error("\"\\U0000004"),
        "1:2: escape `\\U` takes exactly 8 hexadecimal digits, 7 found"
    );
    assert_eq!(
        error("\"\\x"),
        "1:2: escape `\\x` takes exactly 2 hexadecimal digits, 0 found"
    );
}

#[test]
fn a_character_that_is_not_a_hexadecimal_digit_is_rejected() {
    for (source, text) in [
        ("\"\\x4G\"", "1:2: escape `\\x` {NON_HEX}"),
        (
            "\"\\xg1\"",
            "1:2: escape `\\x` takes only hexadecimal digits, and `g` is not one",
        ),
        ("\"\\u004G\"", "1:2: escape `\\u` {NON_HEX}"),
        ("\"\\u4G12\"", "1:2: escape `\\u` {NON_HEX}"),
        (
            "\"\\u{41}\"",
            "1:2: escape `\\u` takes only hexadecimal digits, and `{` is not one",
        ),
        (
            "\"\\u $\"",
            "1:2: escape `\\u` takes only hexadecimal digits, and ` ` is not one",
        ),
        (
            "\"\\U0000004g\"",
            "1:2: escape `\\U` takes only hexadecimal digits, and `g` is not one",
        ),
        (
            "\"\\u\u{0661}\":",
            "1:2: escape `\\u` takes only hexadecimal digits, and `\u{0661}` is not one",
        ),
        // A quote that does not close the literal stands among the digits.
        (
            "'\\u041\"'",
            "1:2: escape `\\u` takes only hexadecimal digits, and `\"` is not one",
        ),
    ] {
        let expected = text.replace("{NON_HEX}", NON_HEX);
        assert_eq!(error(source), expected, "{source}");
    }
}

#[test]
fn the_characters_after_the_digits_of_a_form_belong_to_the_literal() {
    for (source, value) in [
        ("\"\\x412\"", "A2"),
        ("\"\\x41A\"", "AA"),
        ("\"\\u0041B\"", "AB"),
        ("\"\\u10FFFF\"", "\u{10FF}FF"),
        ("\"\\U00000041B\"", "AB"),
    ] {
        assert_eq!(string(source), value, "{source}");
    }
}

#[test]
fn a_diagnostic_names_the_line_and_the_column_of_the_backslash() {
    // One character is one column, whatever the number of its bytes in UTF-8.
    assert_eq!(error("? 1\n? \"\\u041\"\n"), format!("2:4: {SHORT}"));
    assert_eq!(error("? 1\r\n? \"\\u041\"\r\n"), format!("2:4: {SHORT}"));
    assert_eq!(error("? \"é\\u041\""), format!("1:5: {SHORT}"));
    assert_eq!(error("? \"\u{1F600}x\\u041\""), format!("1:6: {SHORT}"));
    for (source, text) in [
        (
            "? 1\n? \"\\xg\"",
            "2:4: escape `\\x` takes only hexadecimal digits, and `g` is not one",
        ),
        (
            "? 1\n? \"\\uD800\"",
            "2:4: escape `\\uD800` names a surrogate value (U+D800 to U+DFFF), not a character",
        ),
        (
            "? 1\n? \"\\U00110000\"",
            "2:4: escape `\\U00110000` is above U+10FFFF, the largest character",
        ),
    ] {
        assert_eq!(error(source), text, "{source}");
    }
    // The first escape that breaks a rule is the one diagnosed.
    assert_eq!(
        error("\"\\x41\\x4\""),
        "1:6: escape `\\x` takes exactly 2 hexadecimal digits, 1 found"
    );
    assert_eq!(
        error("\"\\uD800\\u0041\""),
        "1:2: escape `\\uD800` names a surrogate value (U+D800 to U+DFFF), not a character"
    );
}

#[test]
fn the_literal_parts_of_an_interpolated_string_follow_the_same_rules() {
    assert_eq!(
        parts("$\"\\b\\f\\v\\x41\\u0042\\U00000043 \\$\""),
        vec!["\u{8}\u{C}\u{B}ABC $".to_string()]
    );
    assert_eq!(
        parts("$\"x $name\\u0041\""),
        vec!["x ".to_string(), "name".to_string(), "A".to_string()]
    );
    for (source, text) in [
        (
            "$\"\\uD800\"",
            "1:3: escape `\\uD800` names a surrogate value (U+D800 to U+DFFF), not a character",
        ),
        (
            "$\"\\x4\"",
            "1:3: escape `\\x` takes exactly 2 hexadecimal digits, 1 found",
        ),
        (
            "$\"\\xg\"",
            "1:3: escape `\\x` takes only hexadecimal digits, and `g` is not one",
        ),
        (
            "$\"\\U00110000\"",
            "1:3: escape `\\U00110000` is above U+10FFFF, the largest character",
        ),
        (
            "$\"\\$\\u\"",
            "1:5: escape `\\u` takes exactly 4 hexadecimal digits, 0 found",
        ),
    ] {
        assert_eq!(error(source), text, "{source}");
    }
}

#[test]
fn the_escapes_of_before_and_the_unknown_escape_keep_their_behaviour() {
    assert_eq!(string("\"\\n\\t\\r\\\\\\\"\\'\\0\""), "\n\t\r\\\"'\0");
    // No octal form: a digit after `\0` is a character.
    assert_eq!(string("\"\\01\""), "\u{0}1");
    assert_eq!(
        parts("$\"\\n\\r\\t\\\\\\\"\\'\\0\\$\""),
        vec!["\n\r\t\\\"'\0$".to_string()]
    );
    // The diagnostic of an unknown escape stays one position past the escaped character.
    assert_eq!(error("\"\\q\""), "1:4: invalid escape `\\q`");
    assert_eq!(error("$\"\\q\""), "1:5: invalid escape `\\q`");
    assert_eq!(error("\"\\$\""), "1:4: invalid escape `\\$`");
    // A backslash that ends the source.
    assert_eq!(error("\"\\"), "1:3: unterminated string");
    assert_eq!(error("$\"\\"), "1:1: unterminated string");
}

#[test]
fn raw_characters_and_escapes_make_one_utf8_string() {
    assert_eq!(string("\"é\\x41\\u0042\\U00000043😀\""), "éABC😀");
    // The string of an expression in `${ }` is read again by the interpreter, with this lexer:
    // the token carries its text.
    assert_eq!(
        parts("$\"x ${\"\\u0041\"} y\""),
        vec![
            "x ".to_string(),
            "\"\\u0041\"".to_string(),
            " y".to_string()
        ]
    );
}
