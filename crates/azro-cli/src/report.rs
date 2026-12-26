//! One way to report a failure of `azroc`: what failed, where (the file, with
//! the line and the column when they are known), the likely cause and one
//! concrete next step introduced by `→`.
//!
//! The first line keeps the message of the failure, as it was always
//! reported; what follows places it and says what to do. Every text is
//! sanitized, as the errors of the CLI always were.
//!
//! The exit codes of the program, in one place: [`EXIT_SUCCESS`] when the
//! command succeeds, [`EXIT_FAILURE`] when it fails, [`EXIT_USAGE`] when the
//! command line is not well formed. An `exit` of the program keeps its code.
//! `tests/output_contracts.rs` binds them.

use std::path::Path;

use azro_diagnostics::{AzroError, LexError, Location, ParseError, RuntimeError, source_excerpt};

use crate::term::{NEXT_STEP, Styles, plain};

/// The exit code of a command that succeeds.
pub const EXIT_SUCCESS: i32 = 0;
/// The exit code of every failure of the program.
pub const EXIT_FAILURE: i32 = 1;
/// The exit code of a command line that is not well formed; clap answers it.
pub const EXIT_USAGE: i32 = 2;

/// The most a piece of a report shows, in characters, as the errors of the
/// CLI always did.
const MAX_CHARS: usize = 4096;

/// A failure as the user reads it: a first line `error: <what>`, then
/// where, the source under the location, the cause when the first line does
/// not say it, and the next step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Failure {
    /// What failed, with the likely cause when the message explains it.
    pub what: String,
    /// Where: the file, with the line and the column when they are known.
    pub place: Option<String>,
    /// The source line at the location and a caret under the span, one line
    /// each.
    pub excerpt: Option<String>,
    /// The likely cause in plain language, when the first line does not say
    /// it.
    pub cause: Option<String>,
    /// One concrete next step.
    pub next_step: String,
}

impl Failure {
    /// A failure whose next step is not yet said.
    pub fn new(what: impl Into<String>) -> Self {
        Self {
            what: what.into(),
            place: None,
            excerpt: None,
            cause: None,
            next_step: String::new(),
        }
    }

    /// The same failure, at `place`.
    pub fn at(mut self, place: impl Into<String>) -> Self {
        self.place = Some(place.into());
        self
    }

    /// The same failure, with the source line and the caret of `excerpt`.
    pub fn with_excerpt(mut self, excerpt: String) -> Self {
        self.excerpt = Some(excerpt);
        self
    }

    /// The same failure, with a likely cause the first line does not say.
    pub fn with_cause(mut self, cause: impl Into<String>) -> Self {
        self.cause = Some(cause.into());
        self
    }

    /// The same failure, with its one next step.
    pub fn with_next_step(mut self, next_step: impl Into<String>) -> Self {
        self.next_step = next_step.into();
        self
    }

    /// The failure as the error stream prints it: one `→` ends it. With the
    /// color off, no byte 0x1B is written.
    pub fn render(&self, styles: &Styles) -> String {
        let mut lines = vec![format!(
            "{} {}",
            styles.error("error:"),
            safe(&self.what, MAX_CHARS)
        )];
        if let Some(place) = &self.place {
            lines.push(format!(
                "  {}",
                styles.heading(&format!("in {}", safe(place, MAX_CHARS)))
            ));
        }
        if let Some(excerpt) = &self.excerpt {
            for line in excerpt.lines() {
                let line = safe(line, 16 * MAX_CHARS);
                let line = if line.chars().all(|character| matches!(character, ' ' | '^')) {
                    styles.accent(&line)
                } else {
                    line
                };
                lines.push(format!("  {line}"));
            }
        }
        if let Some(cause) = &self.cause {
            lines.push(format!("  {}", safe(cause, MAX_CHARS)));
        }
        lines.push(format!(
            "  {}",
            styles.accent(&format!("{NEXT_STEP} {}", safe(&self.next_step, MAX_CHARS)))
        ));
        lines.join("\n")
    }
}

/// `text` without the characters the terminal must not receive.
fn safe(text: &str, max_chars: usize) -> String {
    azro_pkg::sanitize_terminal_text(text, max_chars)
}

/// The directory the command runs in, as the user sees it.
fn current_directory() -> String {
    std::env::current_dir()
        .map(|directory| directory.display().to_string())
        .unwrap_or_else(|_| ".".to_owned())
}

/// A file that cannot be read. `message` is the message of the reader; it
/// names the file and what the system answered.
pub fn unreadable_file(message: &str) -> Failure {
    let next_step = if message.contains("No such file or directory") {
        format!(
            "check the name of the file and the current directory ({})",
            current_directory()
        )
    } else if message.contains("Is a directory") {
        "give the path of a file: this path names a directory".to_owned()
    } else if message.contains("Permission denied") {
        "check that this user can read the file".to_owned()
    } else if message.contains("exceeds the configured") {
        "move part of the file into a module and import it: the file is above the string limit of the interpreter"
            .to_owned()
    } else if message.contains("valid UTF-8") {
        "save the file as UTF-8 text".to_owned()
    } else {
        "check that the path names a file of UTF-8 text".to_owned()
    };
    Failure::new(message).with_next_step(next_step)
}

/// An error of the lexer or of the parser in the source `src` of `path`.
/// `command` names the command that was asked for, to run it again.
pub fn syntax_error(path: &Path, src: &str, error: &AzroError, command: &str) -> Failure {
    syntax_error_as("azroc", path, src, error, command)
}

/// An error of the lexer or of the parser for the program `program` (the stem
/// of its file): the same report as [`syntax_error`], whose next step names
/// the command of that program to run again.
pub fn syntax_error_as(
    program: &str,
    path: &Path,
    src: &str,
    error: &AzroError,
    command: &str,
) -> Failure {
    let (loc, hint) = location_and_hint(error);
    Failure::new(error.to_string())
        .at(format!("{}:{loc}", path.display()))
        .with_excerpt(source_excerpt(
            src,
            loc,
            span_len(line_at(src, loc), loc.column, hint),
        ))
        .with_next_step(syntax_next_step(program, error, path, command))
}

/// An error of the lexer or of the parser on one input of the REPL: there
/// is no file, and the source line is the input itself.
pub fn repl_syntax_error(src: &str, error: &AzroError) -> Failure {
    let (loc, hint) = location_and_hint(error);
    Failure::new(error.to_string())
        .with_excerpt(source_excerpt(
            src,
            loc,
            span_len(line_at(src, loc), loc.column, hint),
        ))
        .with_next_step("correct the input under the caret and send it again")
}

/// A verified file that the verification refuses: the report of the
/// pipeline is printed before this error.
pub fn verification_refused(path: &Path, reason: &str, consequence: &str) -> Failure {
    Failure::new(format!(
        "{}: a verified file that the verification refuses ({reason}); {consequence}",
        path.display()
    ))
    .with_next_step(
        "read the lines of the report, starting with the first: each names a function and a position",
    )
}

/// The error E-VFY-DIRECTIVE: the function `fn_name` carries a `{clause}`
/// clause in a file without the directive `@verify`. `loc` is the position
/// of the clause in `src`.
pub fn clause_without_directive(
    path: &Path,
    src: &str,
    loc: Location,
    span_len: usize,
    article: &str,
    clause: &str,
    fn_name: &str,
) -> Failure {
    Failure::new(format!(
        "{}:{loc}: E-VFY-DIRECTIVE: the function `{fn_name}` carries {article} `{clause}` clause and the file carries no `@verify` directive: a contract clause requires the directive `@verify`, written as the first node of the file",
        path.display()
    ))
    .with_excerpt(source_excerpt(src, loc, span_len))
    .with_next_step(format!(
        "write `@verify` as the first node of the file, or remove the `{clause}` clause of `{fn_name}`"
    ))
}

/// A syntax profile that cannot be applied: `message` is the message of the
/// loader; it names the file of the profile.
pub fn profile_error(message: &str) -> Failure {
    Failure::new(format!("syntax profile error: {message}")).with_next_step(
        "correct the syntax profile named above, then rerun the command; `azro syntax validate` says what is wrong in it",
    )
}

/// The interpreter cannot start its thread.
pub fn cannot_spawn(error: std::io::Error) -> Failure {
    Failure::new(format!("spawn: {error}")).with_next_step(
        "close other programs and rerun the command: the system refuses a new thread",
    )
}

/// A thread of the interpreter ended without an answer.
pub fn thread_panicked(what: &str) -> Failure {
    Failure::new(format!("{what} panicked")).with_next_step(
        "rerun the command; if it fails again, report the problem with the source file",
    )
}

/// A failure of what surrounds the program (the line editor, the input of a
/// pipe) that names its own cause; the next step is to start again.
pub fn other(what: impl Into<String>) -> Failure {
    Failure::new(what).with_next_step(
        "rerun the command; if it fails again, report the problem with the source file",
    )
}

/// A runtime error of the program `path`: the interpreter reports no
/// position, so the file is what is known.
pub fn runtime_error(path: &Path, error: &RuntimeError) -> Failure {
    runtime_failure("", error).at(path.display().to_string())
}

/// A runtime error of one input of the REPL: there is no file, and the
/// first line keeps the kind `runtime error` the REPL always reported.
pub fn repl_runtime_error(error: &RuntimeError) -> Failure {
    runtime_failure("runtime error: ", error)
}

/// The failure of a runtime error; `prefix` names its kind when the
/// message does not.
fn runtime_failure(prefix: &str, error: &RuntimeError) -> Failure {
    let failure = Failure::new(format!("{prefix}{error}"));
    if let RuntimeError::TypeError { msg } = error
        && let Some((cause, next_step)) = native_refusal(msg)
    {
        return failure.with_cause(cause).with_next_step(next_step);
    }
    failure.with_next_step(runtime_next_step(error))
}

/// The cause and the next step of the refusal of a native module. The
/// interpreter hands the refusal over as a type error whose text is the
/// message of the confirmation (`native_consent.rs`).
fn native_refusal(message: &str) -> Option<(String, String)> {
    if message.starts_with("refusing to load native module") {
        Some((
            "the confirmation prompt cannot be shown: the input and the error stream are not both a terminal".to_owned(),
            "review the package and its source named in the warning above, then rerun with --yes to load it".to_owned(),
        ))
    } else if message.contains("was not loaded (approval not given)") {
        Some((
            "the answer at the confirmation prompt was not `y`".to_owned(),
            "rerun the command and answer `y` at the prompt, or pass --yes".to_owned(),
        ))
    } else {
        None
    }
}

/// What to do next about an error of the lexer or of the parser.
fn syntax_next_step(program: &str, error: &AzroError, path: &Path, command: &str) -> String {
    match error {
        AzroError::Lex(LexError::UnexpectedChar { ch, .. }) => format!(
            "remove or replace the character `{ch}` under the caret: no token of the language starts with it"
        ),
        AzroError::Lex(LexError::UnterminatedString { .. }) => {
            "add the closing `\"` of the string".to_owned()
        }
        AzroError::Lex(LexError::IndentError { .. }) => {
            "check the indentation of the line against the lines above it".to_owned()
        }
        AzroError::Parse(ParseError::Expected { expected, got, .. })
            if expected.contains("left the language") =>
        {
            // `expected` names the kept spelling, then the one that left.
            let kept = expected.split(" (").next().unwrap_or_default();
            format!("write {kept} instead of {got}")
        }
        _ => format!(
            "correct the file under the caret, then rerun `{program} {command} {}`",
            path.display()
        ),
    }
}

/// What to do next about a runtime error, from its kind.
fn runtime_next_step(error: &RuntimeError) -> String {
    use RuntimeError::*;
    match error {
        UndefinedName { name } => {
            format!("check the spelling of `{name}`, or define it before its first use")
        }
        TypeError { .. } => "check the types of the values of the failing expression with `type(...)`".to_owned(),
        ValueError { .. } => "check the value named in the message and how it was built".to_owned(),
        ArithmeticError { msg } if msg.contains("zero") => "check that the divisor is not zero".to_owned(),
        ArithmeticError { .. } => "check the operands of the operation: the result leaves the range of the integers".to_owned(),
        IndexOutOfRange { len, .. } => {
            if *len == 0 {
                "fill the value before the access: it is empty".to_owned()
            } else {
                format!("use an index from 0 to {}: the value has {len} elements", len - 1)
            }
        }
        KeyNotFound { key } => format!("check the key `{key}`, or add it to the dictionary before the access"),
        AttributeNotFound { attr, .. } => format!("check the spelling of `{attr}`: this type has no such attribute"),
        NotCallable { name } => format!("call a function in place of `{name}`, which is not callable"),
        WrongArgCount { expected, got } => format!("pass {expected} argument{} to the function: the call has {got}", if *expected == 1 { "" } else { "s" }),
        StackOverflow { max } => format!("check that the recursive calls reach a case that returns before {max} nested calls"),
        AssertionError { .. } => "check the condition of the assertion and the values it compares".to_owned(),
        TimeLimitExceeded { secs } => format!("check that the loops of the program end well before {secs} seconds"),
        SizeLimitExceeded { limit } => format!("reduce the size of what the program builds: the limit is {limit}"),
        InstructionLimitExceeded { limit } => format!("reduce the work of the loops: the limit is {limit} instructions"),
        OperationFailed { .. } => "check the operation and its arguments named in the message".to_owned(),
        SyntaxError { .. } => "correct the syntax error named in the message: it is in an interpolated text or an imported file".to_owned(),
        ProcessExit { .. } | Break | Continue | Return => "rerun the command; if it fails again, report the problem with the source file".to_owned(),
    }
}

/// The line of `loc` in `src`, or an empty line past the end.
fn line_at(src: &str, loc: Location) -> &str {
    src.lines().nth(loc.line.saturating_sub(1)).unwrap_or("")
}

/// The number of characters under the caret: those of `hint` when the line
/// has `hint` at `column`, else the word that starts there, else one.
fn span_len(line: &str, column: usize, hint: Option<String>) -> usize {
    let rest = line
        .chars()
        .skip(column.saturating_sub(1))
        .collect::<String>();
    if let Some(hint) = hint
        && !hint.is_empty()
        && rest.starts_with(&hint)
    {
        return hint.chars().count();
    }
    let word = rest
        .chars()
        .take_while(|character| character.is_alphanumeric() || *character == '_')
        .count();
    word.max(1)
}

/// The location of the error and, when the error carries the text of its
/// span, that text.
fn location_and_hint(error: &AzroError) -> (Location, Option<String>) {
    match error {
        AzroError::Lex(error) => (lex_location(error), lex_hint(error)),
        AzroError::Parse(ParseError::LexError(error)) => (lex_location(error), lex_hint(error)),
        AzroError::Parse(error) => parse_location_and_hint(error),
        AzroError::Runtime(_) => (Location::default(), None),
    }
}

fn lex_location(error: &LexError) -> Location {
    use LexError::*;
    match error {
        UnexpectedChar { loc, .. }
        | InvalidNumber { loc, .. }
        | SourceTooLarge { loc, .. }
        | TokenLimitExceeded { loc, .. }
        | NestingLimitExceeded { loc, .. }
        | UnterminatedString { loc }
        | InvalidEscape { loc, .. }
        | EscapeDigitCount { loc, .. }
        | EscapeNonHexDigit { loc, .. }
        | EscapeSurrogate { loc, .. }
        | EscapeOutOfRange { loc, .. }
        | IndentError { loc } => *loc,
    }
}

/// The text of the token of an error of the lexer, when the error carries it.
fn lex_hint(error: &LexError) -> Option<String> {
    match error {
        LexError::InvalidNumber { literal, .. } => Some(literal.clone()),
        LexError::EscapeSurrogate { form, digits, .. }
        | LexError::EscapeOutOfRange { form, digits, .. } => Some(format!("\\{form}{digits}")),
        _ => None,
    }
}

fn parse_location_and_hint(error: &ParseError) -> (Location, Option<String>) {
    use ParseError::*;
    match error {
        LexError(error) => (lex_location(error), lex_hint(error)),
        Expected { loc, got, .. } => (*loc, Some(got.trim_matches('`').to_owned())),
        UnexpectedToken { loc, token } => (*loc, Some(token.trim_matches('`').to_owned())),
        InvalidCallArguments { loc, .. }
        | InvalidFunctionParameters { loc, .. }
        | NestingLimitExceeded { loc, .. }
        | ParserRecursionLimitExceeded { loc, .. }
        | InvalidAssignTarget { loc }
        | BreakOutsideLoop { loc }
        | ContinueOutsideLoop { loc }
        | ReturnOutsideFunction { loc }
        | ChainedComparison { loc }
        | AdjacentStringLiterals { loc }
        | TypeBeforeName { loc }
        | VerifyDirective { loc, .. }
        | ContractOutsideFunction { loc, .. } => (*loc, None),
    }
}

/// The text of clap for the command line, through the roles: its escape
/// sequences are removed, its `error:` label takes the role `Error` and its
/// headers the role `Heading`.
fn clap_text(text: &str, styles: &Styles) -> String {
    let plain = plain(text);
    let text = plain.strip_prefix("error: ").map_or(plain.clone(), |rest| {
        format!("{} {rest}", styles.error("error:"))
    });
    text.lines()
        .map(|line| styles.heading_line(line))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The help or the version clap answers, for the output stream.
pub fn clap_help(text: &str, styles: &Styles) -> String {
    let mut rendered = clap_text(text, styles);
    rendered.push('\n');
    rendered
}

/// A usage error clap answers for `azroc`, for the error stream: its last
/// line, `For more information, try '--help'.`, becomes the one next step.
pub fn clap_error(text: &str, styles: &Styles) -> String {
    clap_error_as("azroc", text, styles)
}

/// A usage error clap answers for the program `program` (the stem of its
/// file): the same text as [`clap_error`], whose next step names the help of
/// that program.
pub fn clap_error_as(program: &str, text: &str, styles: &Styles) -> String {
    const TRY_HELP: &str = "For more information, try '--help'.\n";
    let plain = plain(text);
    let body = plain.strip_suffix(TRY_HELP).unwrap_or(&plain).trim_end();
    // The usage names the command of the error, when it is a subcommand. The
    // first word of the line is the program, named by its file on Windows
    // (`azroc.exe`): it is skipped, whatever its name.
    let subcommand = body
        .lines()
        .find_map(|line| line.strip_prefix("Usage: "))
        .and_then(|rest| rest.split_once(' ').map(|(_, after)| after))
        .and_then(|rest| rest.split(['[', '<']).next())
        .unwrap_or("")
        .trim()
        .to_owned();
    let help = if subcommand.is_empty() {
        format!("{program} --help")
    } else {
        format!("{program} {subcommand} --help")
    };
    let mut rendered = clap_text(body, styles);
    rendered.push_str(&format!(
        "\n  {}",
        styles.accent(&format!("{NEXT_STEP} run `{help}` to read the usage"))
    ));
    rendered.push('\n');
    rendered
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{ColorChoice, Signals};

    /// Styles with the color off, as on a pipe.
    fn plain_styles() -> Styles {
        Styles::new(
            ColorChoice::Never,
            Signals {
                no_color: false,
                dumb_terminal: false,
                is_terminal: true,
            },
        )
    }

    fn colored() -> Styles {
        Styles::new(
            ColorChoice::Always,
            Signals {
                no_color: false,
                dumb_terminal: false,
                is_terminal: false,
            },
        )
    }

    #[test]
    fn a_runtime_error_says_what_where_and_what_to_do() {
        let failure = runtime_error(
            Path::new("a.az"),
            &RuntimeError::UndefinedName {
                name: "nope".to_owned(),
            },
        );
        assert_eq!(
            failure.render(&plain_styles()),
            "error: name `nope` is not defined\n  in a.az\n  → check the spelling of `nope`, or define it before its first use"
        );
        let index = runtime_error(
            Path::new("a.az"),
            &RuntimeError::IndexOutOfRange { index: 3, len: 3 },
        );
        assert!(
            index
                .render(&plain_styles())
                .ends_with("→ use an index from 0 to 2: the value has 3 elements"),
            "{}",
            index.next_step
        );
        // The REPL names the kind `runtime error`, as it always did, and
        // has no file to place it in.
        let repl = repl_runtime_error(&RuntimeError::UndefinedName {
            name: "nope".to_owned(),
        });
        assert_eq!(
            repl.render(&plain_styles()),
            "error: runtime error: name `nope` is not defined\n  → check the spelling of `nope`, or define it before its first use"
        );
    }

    #[test]
    fn a_syntax_error_shows_the_line_and_the_caret() {
        let failure = syntax_error(
            Path::new("bad.az"),
            "x = 1 $ 2\n",
            &AzroError::Lex(LexError::UnexpectedChar {
                loc: Location { line: 1, column: 7 },
                ch: '$',
            }),
            "run",
        );
        assert_eq!(
            failure.render(&plain_styles()),
            "error: lex error: 1:7: unexpected character `$`\n  in bad.az:1:7\n  x = 1 $ 2\n        ^\n  → remove or replace the character `$` under the caret: no token of the language starts with it"
        );
        // A spelling that left the language: the next step is the kept one.
        let failure = syntax_error(
            Path::new("bad.az"),
            "x = False\n",
            &AzroError::Parse(ParseError::Expected {
                loc: Location { line: 1, column: 5 },
                expected: "`false` (`False` left the language)".to_owned(),
                got: "`False`".to_owned(),
            }),
            "run",
        );
        assert_eq!(
            failure.render(&plain_styles()),
            "error: parse error: 1:5: expected `false` (`False` left the language), got `False`\n  in bad.az:1:5\n  x = False\n      ^^^^^\n  → write `false` instead of `False`"
        );
        // With the color on, the caret takes the role `Accent`.
        let caret = format!("\n  {}", colored().accent("      ^"),);
        assert!(
            syntax_error(
                Path::new("bad.az"),
                "x = 1 $ 2\n",
                &AzroError::Lex(LexError::UnexpectedChar {
                    loc: Location { line: 1, column: 7 },
                    ch: '$'
                }),
                "run"
            )
            .render(&colored())
            .contains(&caret)
        );
    }

    #[test]
    fn every_piece_is_sanitized() {
        let failure = runtime_error(
            Path::new("a\u{1b}[0mb.az"),
            &RuntimeError::UndefinedName {
                name: "a\u{1b}[0mb\nc".to_owned(),
            },
        )
        .with_next_step("a\u{202e}b".to_owned());
        let rendered = failure.render(&plain_styles());
        assert!(!rendered.contains('\u{1b}'), "{rendered:?}");
        assert!(!rendered.contains('\u{202e}'), "{rendered:?}");
        // Three lines: the failure, the place, the next step.
        assert_eq!(rendered.lines().count(), 3, "{rendered:?}");
    }

    #[test]
    fn the_refusal_of_a_native_module_says_its_cause() {
        let failure = runtime_error(
            Path::new("a.az"),
            &RuntimeError::TypeError {
                msg: "refusing to load native module 'm' without visible interactive approval; review the package and rerun with -y/--yes to proceed (the warning remains visible)".to_owned(),
            },
        );
        let rendered = failure.render(&plain_styles());
        assert!(
            rendered.contains("the confirmation prompt cannot be shown"),
            "{rendered}"
        );
        assert!(rendered.ends_with("→ review the package and its source named in the warning above, then rerun with --yes to load it"), "{rendered}");
        // A type error that is not a refusal keeps the next step of its kind.
        let failure = runtime_error(
            Path::new("a.az"),
            &RuntimeError::TypeError {
                msg: "expected int, got float".to_owned(),
            },
        );
        assert!(failure.cause.is_none());
        assert!(failure.next_step.contains("type(...)"));
    }

    #[test]
    fn a_file_that_cannot_be_read_says_what_to_check() {
        let failure = unreadable_file("cannot open m.az: No such file or directory (os error 2)");
        assert_eq!(
            failure.what,
            "cannot open m.az: No such file or directory (os error 2)"
        );
        assert!(
            failure
                .next_step
                .starts_with("check the name of the file and the current directory (")
        );
        assert!(
            unreadable_file("source file b.az exceeds the configured 1000000-byte string limit")
                .next_step
                .contains("module")
        );
        assert!(
            unreadable_file("cannot read b.az: Permission denied")
                .next_step
                .contains("read")
        );
    }

    #[test]
    fn the_other_failures_have_one_next_step() {
        assert!(
            profile_error(
                "invalid syntax profile 'syntax.toml': unsupported syntax profile version 2"
            )
            .next_step
            .contains("azro syntax validate")
        );
        assert!(
            verification_refused(
                Path::new("a.az"),
                "a required obligation is not proved",
                "no artifact is permitted"
            )
            .what
            .contains("no artifact is permitted")
        );
        let failure = clause_without_directive(
            Path::new("a.az"),
            "fn inc(x: int) -> int\n    requires x < 1000\n    x\n",
            Location { line: 2, column: 5 },
            8,
            "a",
            "requires",
            "inc",
        );
        assert!(
            failure.what.contains(
                "a.az:2:5: E-VFY-DIRECTIVE: the function `inc` carries a `requires` clause"
            ),
            "{}",
            failure.what
        );
        assert_eq!(
            failure.excerpt.as_deref(),
            Some("    requires x < 1000\n    ^^^^^^^^")
        );
        assert!(
            failure
                .next_step
                .starts_with("write `@verify` as the first node")
        );
    }

    #[test]
    fn the_program_is_named_by_the_caller() {
        let styles = plain_styles();
        // The next step of a syntax error names the program and the command to run again.
        let failure = syntax_error_as(
            "azro",
            Path::new("a.az"),
            "1 < 2 < 3\n",
            &AzroError::Parse(ParseError::ChainedComparison {
                loc: Location { line: 1, column: 7 },
            }),
            "run",
        );
        assert!(
            failure.next_step.ends_with("then rerun `azro run a.az`"),
            "{}",
            failure.next_step
        );
        // On Windows, clap names the program by its file in the usage: the
        // next step still names the stem, inside a subcommand or not.
        for (text, help) in [
            (
                "error: unexpected argument '--bogus' found\n\nUsage: azro.exe [OPTIONS] <COMMAND>\n\nFor more information, try '--help'.\n",
                "azro --help",
            ),
            (
                "error: unexpected argument '--bogus' found\n\nUsage: azro.exe syntax init [OPTIONS]\n\nFor more information, try '--help'.\n",
                "azro syntax init --help",
            ),
            (
                "error: unexpected argument '--bogus' found\n\nUsage: azro.exe native <COMMAND>\n\nFor more information, try '--help'.\n",
                "azro native --help",
            ),
        ] {
            let rendered = clap_error_as("azro", text, &styles);
            assert!(
                rendered.ends_with(&format!("  → run `{help}` to read the usage\n")),
                "{rendered}"
            );
            // The usage of clap names the file; the next step names the program.
            let next_step = rendered.lines().next_back().expect("one next step");
            assert!(!next_step.contains("azro.exe"), "{rendered}");
            assert_eq!(rendered.matches('→').count(), 1, "{rendered}");
        }
    }

    #[test]
    fn clap_answers_through_the_roles() {
        let styles = plain_styles();
        assert_eq!(
            clap_error(
                "error: unexpected argument '--bogus' found\n\nUsage: azroc [OPTIONS] [COMMAND]\n\nFor more information, try '--help'.\n",
                &styles
            ),
            "error: unexpected argument '--bogus' found\n\nUsage: azroc [OPTIONS] [COMMAND]\n  → run `azroc --help` to read the usage\n"
        );
        // The usage of a subcommand names the help to run.
        assert!(
            clap_error(
                "error: unexpected argument '--bogus' found\n\n  tip: to pass '--bogus' as a value, use '-- --bogus'\n\nUsage: azroc run [OPTIONS] <FILE>\n\nFor more information, try '--help'.\n",
                &styles
            )
            .contains("→ run `azroc run --help` to read the usage")
        );
        // On Windows, clap names the program by its file in the usage: the
        // next step still names the help of the subcommand.
        assert!(
            clap_error(
                "error: unexpected argument '--bogus' found\n\n  tip: to pass '--bogus' as a value, use '-- --bogus'\n\nUsage: azroc.exe run [OPTIONS] <FILE>\n\nFor more information, try '--help'.\n",
                &styles
            )
            .contains("→ run `azroc run --help` to read the usage")
        );
        assert!(
            clap_error(
                "error: unexpected argument '--bogus' found\n\nUsage: azroc.exe [OPTIONS] [COMMAND]\n\nFor more information, try '--help'.\n",
                &styles
            )
            .contains("→ run `azroc --help` to read the usage")
        );
        // The escape sequences of clap are removed, then its roles take ours.
        let colored = colored();
        let rendered = clap_error(
            "\x1b[1;31merror:\x1b[0m unexpected argument '--bogus' found\n\nUsage: azroc [OPTIONS] [COMMAND]\n\nFor more information, try '--help'.\n",
            &colored,
        );
        assert!(
            rendered.starts_with("\x1b[1;31merror:\x1b[0m unexpected"),
            "{rendered:?}"
        );
        assert!(rendered.contains("\x1b[1mUsage:\x1b[0m"), "{rendered:?}");
        // Piped, the help has no escape sequence and keeps its lines and its end.
        let help = clap_help(
            "azro language toolchain\n\nUsage: azroc [OPTIONS] [COMMAND]\n\nOptions:\n  -h, --help  Print help\n",
            &styles,
        );
        assert!(!help.contains('\x1b'));
        assert_eq!(
            help,
            "azro language toolchain\n\nUsage: azroc [OPTIONS] [COMMAND]\n\nOptions:\n  -h, --help  Print help\n"
        );
        // With the color on, the headers of the help are headings.
        let help = clap_help("Usage: azroc [OPTIONS] [COMMAND]\n\nOptions:\n", &colored);
        assert!(help.contains("\x1b[1mUsage:\x1b[0m"), "{help:?}");
        assert!(help.contains("\n\x1b[1mOptions:\x1b[0m\n"), "{help:?}");
    }
}
