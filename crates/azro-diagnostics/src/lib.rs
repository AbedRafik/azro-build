use std::fmt;
use thiserror::Error;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Location {
    pub line: usize,
    pub column: usize,
}
impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.column)
    }
}

pub fn offset_to_location(src: &str, offset: usize) -> Location {
    // Offsets produced by the lexer are UTF-8 byte offsets, but callers may
    // pass an arbitrary offset. Clamp to a valid boundary rather than slicing
    // through the middle of a multibyte character.
    let mut byte_offset = offset.min(src.len());
    while !src.is_char_boundary(byte_offset) {
        byte_offset -= 1;
    }
    let before = &src[..byte_offset];
    let line = before.bytes().filter(|&byte| byte == b'\n').count() + 1;
    let column_start = before.rfind('\n').map_or(0, |index| index + 1);
    let column = before[column_start..].chars().count() + 1;
    Location { line, column }
}

#[derive(Debug, Error, Clone)]
pub enum LexError {
    #[error("{loc}: unexpected character `{ch}`")]
    UnexpectedChar { loc: Location, ch: char },
    #[error("{loc}: invalid numeric literal `{literal}`")]
    InvalidNumber { loc: Location, literal: String },
    #[error("{loc}: source exceeds the {limit}-byte lexer limit")]
    SourceTooLarge { loc: Location, limit: usize },
    #[error("{loc}: token count exceeds the {limit}-token lexer limit")]
    TokenLimitExceeded { loc: Location, limit: usize },
    #[error("{loc}: delimiter nesting exceeds the {limit}-level lexer limit")]
    NestingLimitExceeded { loc: Location, limit: usize },
    #[error("{loc}: unterminated string")]
    UnterminatedString { loc: Location },
    #[error("{loc}: invalid escape `\\{ch}`")]
    InvalidEscape { loc: Location, ch: char },
    #[error("{loc}: escape `\\{form}` takes exactly {required} hexadecimal digits, {found} found")]
    EscapeDigitCount {
        loc: Location,
        form: char,
        required: usize,
        found: usize,
    },
    #[error("{loc}: escape `\\{form}` takes only hexadecimal digits, and `{ch}` is not one")]
    EscapeNonHexDigit { loc: Location, form: char, ch: char },
    #[error(
        "{loc}: escape `\\{form}{digits}` names a surrogate value (U+D800 to U+DFFF), not a character"
    )]
    EscapeSurrogate {
        loc: Location,
        form: char,
        digits: String,
    },
    #[error("{loc}: escape `\\{form}{digits}` is above U+10FFFF, the largest character")]
    EscapeOutOfRange {
        loc: Location,
        form: char,
        digits: String,
    },
    #[error("{loc}: inconsistent indentation")]
    IndentError { loc: Location },
}

#[derive(Debug, Error, Clone)]
pub enum ParseError {
    #[error("{loc}: invalid call arguments: {message}")]
    InvalidCallArguments { loc: Location, message: String },
    #[error("{loc}: invalid function parameters: {message}")]
    InvalidFunctionParameters { loc: Location, message: String },
    #[error("{loc}: parser block nesting exceeds the {limit}-level limit")]
    NestingLimitExceeded { loc: Location, limit: usize },
    #[error("{loc}: parser recursion exceeds the {limit}-level limit")]
    ParserRecursionLimitExceeded { loc: Location, limit: usize },
    #[error("{loc}: expected {expected}, got {got}")]
    Expected {
        loc: Location,
        expected: String,
        got: String,
    },
    #[error("{loc}: unexpected token `{token}`")]
    UnexpectedToken { loc: Location, token: String },
    #[error("{loc}: invalid assignment target")]
    InvalidAssignTarget { loc: Location },
    #[error("{loc}: `break` outside loop")]
    BreakOutsideLoop { loc: Location },
    #[error("{loc}: `continue` outside loop")]
    ContinueOutsideLoop { loc: Location },
    #[error("{loc}: `return` outside function")]
    ReturnOutsideFunction { loc: Location },
    #[error(
        "{loc}: chained comparison: a comparison takes two operands; write `a < b and b < c` instead of `a < b < c`"
    )]
    ChainedComparison { loc: Location },
    #[error(
        "{loc}: adjacent string literals: string literals written one after the other are not joined; to concatenate them, write `\"a\" + \"b\"`"
    )]
    AdjacentStringLiterals { loc: Location },
    #[error(
        "{loc}: `type` followed by a name: `type` is a function, and a declaration of a type is not part of the language; write `type(x)` to get the type of `x`"
    )]
    TypeBeforeName { loc: Location },
    /// E-VFY-DIR (proposal AZ-0083, section 7.3): the `@verify` directive is
    /// the first node of a file and a file carries at most one. `loc` is the
    /// position of the `@` of the directive at fault.
    #[error("{loc}: E-VFY-DIR: misplaced or repeated `@verify` directive: {reason}")]
    VerifyDirective { loc: Location, reason: String },
    /// E-VFY-CLAUSE (card AZ-0097): a contract clause is written on a line of
    /// the body of a function. `loc` is the position of the first word of a
    /// clause written elsewhere; `clause` names the clause.
    #[error(
        "{loc}: E-VFY-CLAUSE: a contract clause is written on a line of the body of a function; this `{clause}` is outside every function"
    )]
    ContractOutsideFunction { loc: Location, clause: String },
    #[error("lex error: {0}")]
    LexError(#[from] LexError),
}

#[derive(Debug, Error, Clone)]
pub enum RuntimeError {
    #[error("name `{name}` is not defined")]
    UndefinedName { name: String },
    #[error("type error: {msg}")]
    TypeError { msg: String },
    /// The lexer or the parser rejected a program while the running program needed it: an
    /// interpolation expression or an imported module. The diagnostic is `text`: it starts
    /// with the kind of that error (`lex error` or `parse error`) and shows that kind once.
    #[error("{text}")]
    SyntaxError { text: String },
    #[error("value error: {msg}")]
    ValueError { msg: String },
    #[error("arithmetic error: {msg}")]
    ArithmeticError { msg: String },
    #[error("index out of range: {index}, length {len}")]
    IndexOutOfRange { index: i64, len: usize },
    #[error("key not found: `{key}`")]
    KeyNotFound { key: String },
    #[error("attribute `{attr}` not found on `{ty}`")]
    AttributeNotFound { attr: String, ty: String },
    #[error("`{name}` is not callable")]
    NotCallable { name: String },
    #[error("wrong number of arguments: expected {expected}, got {got}")]
    WrongArgCount { expected: usize, got: usize },
    #[error("stack overflow: max depth {max}")]
    StackOverflow { max: usize },
    #[error("assertion failed: {msg}")]
    AssertionError { msg: String },
    #[error("time limit exceeded ({secs}s)")]
    TimeLimitExceeded { secs: u64 },
    #[error("size limit exceeded: {limit}")]
    SizeLimitExceeded { limit: usize },
    #[error("instruction limit exceeded: {limit}")]
    InstructionLimitExceeded { limit: u64 },
    #[error("operation failed: {msg}")]
    OperationFailed { msg: String },
    #[error("process requested exit with code {code}")]
    ProcessExit { code: i32 },
    #[error("break")]
    Break,
    #[error("continue")]
    Continue,
    #[error("return")]
    Return,
}

#[derive(Debug, Error, Clone)]
pub enum AzroError {
    #[error("lex error: {0}")]
    Lex(#[from] LexError),
    #[error("parse error: {0}")]
    Parse(#[from] ParseError),
    #[error("runtime error: {0}")]
    Runtime(#[from] RuntimeError),
}

/// The source line of `loc` and a second line of spaces with a caret under
/// the span of `len` characters that starts there; nothing else, no style.
///
/// A tab of the line is written as spaces up to the next column that is a
/// multiple of 8, on both lines, so that the caret stays under its
/// character whatever the width of a tab on the terminal. Other control
/// characters are not written. A column past the end of its line puts the
/// caret after the last character, at least one; a line past the end of the
/// source returns an empty string.
pub fn source_excerpt(src: &str, loc: Location, len: usize) -> String {
    const TAB_WIDTH: usize = 8;
    let Some(line) = src.lines().nth(loc.line.saturating_sub(1)) else {
        return String::new();
    };
    let column = loc.column.saturating_sub(1);
    let end = column.saturating_add(len.max(1));
    let mut shown = String::with_capacity(line.len());
    // The column of `shown` as the terminal counts it, where the carets
    // start and where they end.
    let mut width = 0;
    let mut caret = None;
    let mut caret_end = None;
    for (index, character) in line.chars().enumerate() {
        if index >= column && caret.is_none() {
            caret = Some(width);
        }
        if index >= end && caret_end.is_none() {
            caret_end = Some(width);
        }
        match character {
            '\t' => {
                let spaces = TAB_WIDTH - width % TAB_WIDTH;
                shown.push_str(&" ".repeat(spaces));
                width += spaces;
            }
            character if character.is_control() => {}
            character => {
                shown.push(character);
                width += 1;
            }
        }
    }
    let caret = caret.unwrap_or(width);
    let caret_end = caret_end.unwrap_or(width).max(caret + 1);
    format!(
        "{shown}\n{}{}",
        " ".repeat(caret),
        "^".repeat(caret_end - caret)
    )
}

#[cfg(test)]
mod location_tests {
    use super::{Location, offset_to_location};

    #[test]
    fn offsets_count_unicode_characters_not_utf8_bytes() {
        let source = "aé\n猫x";
        assert_eq!(
            offset_to_location(source, 3),
            Location { line: 1, column: 3 }
        );
        assert_eq!(
            offset_to_location(source, 7),
            Location { line: 2, column: 2 }
        );
    }

    #[test]
    fn offsets_inside_multibyte_characters_are_clamped_safely() {
        let source = "éx";
        assert_eq!(
            offset_to_location(source, 1),
            Location { line: 1, column: 1 }
        );
        assert_eq!(
            offset_to_location(source, usize::MAX),
            Location { line: 1, column: 3 }
        );
    }
}
