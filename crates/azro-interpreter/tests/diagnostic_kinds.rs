//! A diagnostic keeps the kind of the error that produced it (card AZ-0033).
//!
//! `azro_interpreter::run` used to wrap the error of the lexer and of the parser in a type
//! error, so a program with a syntax error was reported as `type error: parse error: ...`.
//! These tests run programs through the entry point of the interpreter; the cases L1
//! `parse_chained_comparison`, `parse_adjacent_literals` and `parse_type_before_name` of the
//! corpus hold the same three programs.

use azro_interpreter::{ProgramError, RuntimeError, RuntimeLimits, run, run_with};

/// A program of the corpus that does not parse, and the beginning of its diagnostic.
const PARSE_ERROR_PROGRAMS: [(&str, &str); 3] = [
    (
        "? 1 < 2 < 3",
        "parse error: 1:9: chained comparison: a comparison takes two operands",
    ),
    (
        "? \"a\" \"b\"",
        "parse error: 1:7: adjacent string literals:",
    ),
    (
        "type Pair = 3\n? Pair",
        "parse error: 1:6: `type` followed by a name:",
    ),
];

/// The program of the corpus case L0 `int_add_type_error`, and the text of its diagnostic.
const TYPE_ERROR_PROGRAM: &str = "? 1 + \"1\"";
const TYPE_ERROR_TEXT: &str = "type error: unsupported operator on int and str: Add";

/// Runs the program and returns the error it fails with; a program that runs is a failure.
fn failure(source: &str) -> ProgramError {
    match run(source) {
        Ok(_) => panic!("the program {source:?} must fail"),
        Err(error) => error,
    }
}

#[test]
fn a_parse_error_is_reported_as_a_parse_error() {
    for (source, expected_start) in PARSE_ERROR_PROGRAMS {
        let error = failure(source);
        let text = error.to_string();
        assert!(
            text.starts_with(expected_start),
            "the diagnostic of {source:?} was {text:?}"
        );
        assert!(
            !text.contains("type error"),
            "the diagnostic of {source:?} was {text:?}"
        );
        assert!(
            matches!(error, ProgramError::Syntax(_)),
            "the error of {source:?} was {error:?}"
        );
    }
}

#[test]
fn a_lexer_error_is_reported_as_a_lexer_error() {
    let text = failure("x = 1 $ 2").to_string();
    assert!(
        text.starts_with("lex error: 1:7: unexpected character"),
        "the diagnostic was {text:?}"
    );
    assert!(!text.contains("type error"), "the diagnostic was {text:?}");
}

#[test]
fn a_run_time_type_error_keeps_its_text() {
    let error = failure(TYPE_ERROR_PROGRAM);
    assert!(
        matches!(error, ProgramError::Runtime(RuntimeError::TypeError { .. })),
        "the error was {error:?}"
    );
    assert_eq!(error.to_string(), TYPE_ERROR_TEXT);

    // The program of the corpus case L1 `list_index_type_error`.
    let text = failure("nums = [1, 2, 3]\n? nums[0.5]").to_string();
    assert_eq!(text, "type error: expected int, got float");
}

#[test]
fn run_with_reports_the_same_kinds_as_run() {
    let limits = RuntimeLimits::default();
    let run_with_failure = |source: &str| match run_with(source, limits.clone()) {
        Ok(_) => panic!("the program {source:?} must fail"),
        Err(error) => error,
    };

    let text = run_with_failure("? 1 < 2 < 3").to_string();
    assert!(
        text.starts_with("parse error: 1:9: chained comparison:"),
        "the diagnostic was {text:?}"
    );
    assert!(!text.contains("type error"), "the diagnostic was {text:?}");

    let text = run_with_failure(TYPE_ERROR_PROGRAM).to_string();
    assert_eq!(text, TYPE_ERROR_TEXT);
}

/// The interpolation expression `x +` does not parse; `x $` is rejected by the lexer
/// (card AZ-0050). The diagnostic names the expression and has no location: the source
/// parsed for it is synthesized.
const INTERPOLATION_ERROR_PROGRAMS: [(&str, &str); 2] = [
    (
        "x = 1\n? $\"${x +}\"",
        "parse error: invalid interpolation expression 'x +': unexpected token `Eof`",
    ),
    (
        "x = 1\n? $\"${x $}\"",
        "lex error: invalid interpolation expression 'x $': unexpected character `$`",
    ),
];

#[test]
fn an_interpolation_expression_that_does_not_parse_keeps_the_kind_of_its_error() {
    for (source, text) in INTERPOLATION_ERROR_PROGRAMS {
        let error = failure(source);
        assert!(
            matches!(
                error,
                ProgramError::Runtime(RuntimeError::SyntaxError { .. })
            ),
            "the error of {source:?} was {error:?}"
        );
        assert_eq!(error.to_string(), text, "the diagnostic of {source:?}");
    }
}
