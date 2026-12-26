//! The semantic styles of the output of `azroc` and `azro` and their decision
//! of color.
//!
//! Six roles name every label of the program ([`Role`]). One pure function
//! decides the color of one stream ([`color_on`]) from the choice of
//! `--color`, `NO_COLOR`, `TERM` and the answer of `is_terminal()` for that
//! stream: the results take the decision of the output stream, the
//! diagnostics and the notices the decision of the error stream. The escape
//! sequences are written here, with no dependency. With the color off a
//! styled text is returned unchanged, so a piped or redirected stream holds
//! no byte 0x1B.

use std::ffi::OsString;
use std::io::IsTerminal;

use clap::ValueEnum;

/// The choice of the global argument `--color <WHEN>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColorChoice {
    /// Color when the stream is a terminal and neither `NO_COLOR` nor `TERM=dumb` says otherwise.
    Auto,
    /// Color whatever the stream is, unless `NO_COLOR` is set.
    Always,
    /// Never color.
    Never,
}

impl ValueEnum for ColorChoice {
    fn value_variants<'a>() -> &'a [Self] {
        &[Self::Auto, Self::Always, Self::Never]
    }

    fn to_possible_value(&self) -> Option<clap::builder::PossibleValue> {
        Some(match self {
            Self::Auto => clap::builder::PossibleValue::new("auto"),
            Self::Always => clap::builder::PossibleValue::new("always"),
            Self::Never => clap::builder::PossibleValue::new("never"),
        })
    }
}

/// What the environment and one stream say to the decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signals {
    /// `NO_COLOR` is set and not empty.
    pub no_color: bool,
    /// `TERM` is `dumb`.
    pub dumb_terminal: bool,
    /// The stream is a terminal.
    pub is_terminal: bool,
}

impl Signals {
    /// The signals of the environment and of one stream.
    pub fn read(is_terminal: impl FnOnce() -> bool) -> Self {
        Self {
            no_color: no_color(std::env::var_os("NO_COLOR")),
            dumb_terminal: dumb_terminal(std::env::var_os("TERM")),
            is_terminal: is_terminal(),
        }
    }
}

/// `NO_COLOR` set and not empty asks for no color; an empty value says nothing.
pub fn no_color(value: Option<OsString>) -> bool {
    value.is_some_and(|value| !value.is_empty())
}

/// `TERM=dumb` names a terminal without escape sequences.
pub fn dumb_terminal(value: Option<OsString>) -> bool {
    value.is_some_and(|value| value == "dumb")
}

/// The decision of the color for one stream: `true` writes the escape
/// sequences.
///
/// The color is off with `NO_COLOR` set and not empty, with `--color never`,
/// and with `--color auto` when the stream is not a terminal or `TERM` is
/// `dumb`; it is on with `--color always`, unless `NO_COLOR` is set.
pub fn color_on(choice: ColorChoice, signals: Signals) -> bool {
    if signals.no_color {
        return false;
    }
    match choice {
        ColorChoice::Never => false,
        ColorChoice::Always => true,
        ColorChoice::Auto => signals.is_terminal && !signals.dumb_terminal,
    }
}

/// The choice of `--color` as the arguments name it, read before clap parses
/// them: the help and the errors of clap follow the decision of the output
/// of the commands. An unknown value is `Auto`: clap then says what is wrong.
pub fn requested_color<I>(args: I) -> ColorChoice
where
    I: IntoIterator<Item = OsString>,
{
    let mut args = args.into_iter();
    while let Some(argument) = args.next() {
        let argument = argument.to_string_lossy();
        let value = if let Some(value) = argument.strip_prefix("--color=") {
            value.to_owned()
        } else if argument == "--color" {
            let next = args.next().unwrap_or_default();
            next.to_string_lossy().into_owned()
        } else {
            continue;
        };
        return match value.as_str() {
            "always" => ColorChoice::Always,
            "never" => ColorChoice::Never,
            _ => ColorChoice::Auto,
        };
    }
    ColorChoice::Auto
}

/// One of the six meanings of a label of the output; each one has one color
/// and one wording.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// A failure: the `error:` label, `FAIL`.
    Error,
    /// What deserves attention without failing: the `warning:` label.
    Warning,
    /// What succeeded: `OK`, `PASS`.
    Success,
    /// What guides: the next step after `→`, the values of the REPL, `note:`.
    Accent,
    /// What structures: the titles and the headers of the help.
    Heading,
    /// What stays at the margin: the hints of the REPL, `Goodbye!`.
    Secondary,
}

impl Role {
    /// The escape sequence that opens the style: bold red, bold yellow, bold
    /// green, cyan, bold, dim.
    fn open(self) -> &'static str {
        match self {
            Self::Error => "\x1b[1;31m",
            Self::Warning => "\x1b[1;33m",
            Self::Success => "\x1b[1;32m",
            Self::Accent => "\x1b[36m",
            Self::Heading => "\x1b[1m",
            Self::Secondary => "\x1b[2m",
        }
    }
}

/// The escape sequence that closes every style.
const RESET: &str = "\x1b[0m";

/// The byte every escape sequence starts with.
const ESCAPE: char = '\x1b';

/// The arrow that introduces the one next step of every failure.
pub const NEXT_STEP: &str = "→";

/// The headers of the help of clap, painted with the role `Heading`.
const HELP_HEADERS: [&str; 4] = ["Usage:", "Arguments:", "Commands:", "Options:"];

/// The table of the semantic styles, bound to the decision of one stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Styles {
    color: bool,
}

impl Styles {
    /// The styles of the output stream, where the results go.
    pub fn stdout(choice: ColorChoice) -> Self {
        Self::new(choice, Signals::read(|| std::io::stdout().is_terminal()))
    }

    /// The styles of the error stream, where the diagnostics and the notices go.
    pub fn stderr(choice: ColorChoice) -> Self {
        Self::new(choice, Signals::read(|| std::io::stderr().is_terminal()))
    }

    /// The styles of a stream with these signals.
    pub fn new(choice: ColorChoice, signals: Signals) -> Self {
        Self {
            color: color_on(choice, signals),
        }
    }

    /// `text` in the style of `role`: the escape sequences of the role wrap
    /// it when the color is on; the text is returned unchanged otherwise.
    pub fn paint(&self, role: Role, text: &str) -> String {
        if self.color {
            format!("{}{text}{RESET}", role.open())
        } else {
            text.to_owned()
        }
    }

    /// The `error:` label and `FAIL`.
    pub fn error(&self, text: &str) -> String {
        self.paint(Role::Error, text)
    }

    /// The `warning:` label.
    pub fn warning(&self, text: &str) -> String {
        self.paint(Role::Warning, text)
    }

    /// `OK` and `PASS`.
    pub fn success(&self, text: &str) -> String {
        self.paint(Role::Success, text)
    }

    /// The next step after `→`, a value of the REPL, `note:`.
    pub fn accent(&self, text: &str) -> String {
        self.paint(Role::Accent, text)
    }

    /// A title or a header.
    pub fn heading(&self, text: &str) -> String {
        self.paint(Role::Heading, text)
    }

    /// A line that stays at the margin.
    pub fn secondary(&self, text: &str) -> String {
        self.paint(Role::Secondary, text)
    }

    /// A line of the help of clap: a header of the help, at the start of the
    /// line and followed by a space or the end of the line, takes the role
    /// `Heading`; the rest of the line and any other line are unchanged.
    pub fn heading_line(&self, line: &str) -> String {
        let header = HELP_HEADERS.iter().find(|header| {
            line.strip_prefix(**header)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
        });
        match header {
            Some(header) => format!("{}{}", self.heading(header), &line[header.len()..]),
            None => line.to_owned(),
        }
    }
}

/// `text` without its escape sequences: a text of clap can hold them.
pub fn plain(text: &str) -> String {
    let mut plain = String::with_capacity(text.len());
    let mut characters = text.chars().peekable();
    while let Some(character) = characters.next() {
        if character != ESCAPE {
            plain.push(character);
            continue;
        }
        // A sequence of the terminal starts with `[` and ends with a
        // character from 0x40 to 0x7E; an escape byte alone is dropped. The
        // `[` is part of that range: it is consumed before the scan.
        if characters.peek() == Some(&'[') {
            characters.next();
            for next in characters.by_ref() {
                if ('\x40'..='\x7e').contains(&next) {
                    break;
                }
            }
        }
    }
    plain
}

#[cfg(test)]
mod tests {
    use super::{
        ColorChoice, Signals, Styles, color_on, dumb_terminal, no_color, plain, requested_color,
    };
    use std::ffi::OsString;

    /// The signals of a terminal that can color.
    const TERMINAL: Signals = Signals {
        no_color: false,
        dumb_terminal: false,
        is_terminal: true,
    };
    /// The signals of a pipe or a redirection.
    const PIPE: Signals = Signals {
        no_color: false,
        dumb_terminal: false,
        is_terminal: false,
    };

    /// One case per rule of the decision.
    #[test]
    fn the_decision_of_the_color() {
        // `--color never`: off, even on a terminal.
        assert!(!color_on(ColorChoice::Never, TERMINAL));
        // `NO_COLOR`, set and not empty: off, and it beats `--color always`.
        let no_color = Signals {
            no_color: true,
            ..TERMINAL
        };
        assert!(!color_on(ColorChoice::Auto, no_color));
        assert!(!color_on(ColorChoice::Always, no_color));
        assert!(!color_on(ColorChoice::Never, no_color));
        // `--color always`: on, even when the stream is not a terminal.
        assert!(color_on(ColorChoice::Always, PIPE));
        assert!(color_on(ColorChoice::Always, TERMINAL));
        // `auto`: on when the stream is a terminal.
        assert!(color_on(ColorChoice::Auto, TERMINAL));
        // `auto`: off when the stream is not a terminal.
        assert!(!color_on(ColorChoice::Auto, PIPE));
        // `auto`: off with `TERM=dumb`, even on a terminal.
        let dumb = Signals {
            dumb_terminal: true,
            ..TERMINAL
        };
        assert!(!color_on(ColorChoice::Auto, dumb));
        // `--color always` is the explicit request of the user: under the
        // reading of the brief, only `NO_COLOR` defeats it, not `TERM=dumb`.
        assert!(color_on(ColorChoice::Always, dumb));
    }

    #[test]
    fn no_color_counts_when_set_and_not_empty() {
        assert!(no_color(Some("1".into())));
        assert!(no_color(Some(" ".into())));
        assert!(!no_color(Some(String::new().into())));
        assert!(!no_color(None));
    }

    #[test]
    fn only_the_exact_term_dumb_names_a_dumb_terminal() {
        assert!(dumb_terminal(Some("dumb".into())));
        assert!(!dumb_terminal(Some("dumb-xterm".into())));
        assert!(!dumb_terminal(Some("xterm-256color".into())));
        assert!(!dumb_terminal(Some(String::new().into())));
        assert!(!dumb_terminal(None));
    }

    #[test]
    fn a_pipe_and_a_terminal_do_not_take_the_same_decision() {
        // On a pipe, `auto` writes no escape sequence: the text comes back
        // unchanged.
        assert_eq!(
            Styles::new(ColorChoice::Auto, PIPE).error("error:"),
            "error:"
        );
        // `--color always` writes them on a pipe; `--color never` writes
        // none on a terminal.
        assert_eq!(
            Styles::new(ColorChoice::Always, PIPE).error("error:"),
            "\x1b[1;31merror:\x1b[0m"
        );
        assert_eq!(
            Styles::new(ColorChoice::Never, TERMINAL).error("error:"),
            "error:"
        );
    }

    #[test]
    fn every_role_writes_its_escape_sequence_when_the_color_is_on() {
        let styles = Styles::new(ColorChoice::Always, PIPE);
        assert_eq!(styles.error("error:"), "\x1b[1;31merror:\x1b[0m");
        assert_eq!(styles.warning("warning:"), "\x1b[1;33mwarning:\x1b[0m");
        assert_eq!(styles.success("OK"), "\x1b[1;32mOK\x1b[0m");
        assert_eq!(styles.accent("→"), "\x1b[36m→\x1b[0m");
        assert_eq!(styles.heading("Usage:"), "\x1b[1mUsage:\x1b[0m");
        assert_eq!(styles.secondary("hint"), "\x1b[2mhint\x1b[0m");
        assert_eq!(styles.heading_line("Options:"), "\x1b[1mOptions:\x1b[0m");
        // clap writes its headers at the start of a longer line: only the
        // header is painted.
        assert_eq!(
            styles.heading_line("Usage: azroc [OPTIONS] [COMMAND]"),
            "\x1b[1mUsage:\x1b[0m azroc [OPTIONS] [COMMAND]"
        );
        assert_eq!(
            styles.heading_line("Commands:  run   Run a file"),
            "\x1b[1mCommands:\x1b[0m  run   Run a file"
        );
        // Any other line of the help is not a header.
        assert_eq!(
            styles.heading_line("  run  Run a file"),
            "  run  Run a file"
        );
        assert_eq!(
            styles.heading_line("Usage of the tool"),
            "Usage of the tool"
        );
        assert_eq!(styles.heading_line(""), "");
    }

    #[test]
    fn a_text_is_unchanged_and_holds_no_escape_when_the_color_is_off() {
        let off = [
            Styles::new(ColorChoice::Never, TERMINAL),
            Styles::new(
                ColorChoice::Always,
                Signals {
                    no_color: true,
                    ..TERMINAL
                },
            ),
            Styles::new(ColorChoice::Auto, PIPE),
            Styles::new(
                ColorChoice::Auto,
                Signals {
                    dumb_terminal: true,
                    ..TERMINAL
                },
            ),
        ];
        for text in ["error:", "OK", "→ next", "a\nb", "é", ""] {
            for styles in off {
                let styled = [
                    styles.error(text),
                    styles.warning(text),
                    styles.success(text),
                    styles.accent(text),
                    styles.heading(text),
                    styles.secondary(text),
                ]
                .concat();
                assert_eq!(styled, text.repeat(6));
                assert!(!styled.contains('\x1b'), "{text:?} was {styled:?}");
                assert_eq!(styles.heading_line(text), text);
            }
        }
    }

    #[test]
    fn plain_removes_the_escape_sequences_and_keeps_the_text() {
        assert_eq!(plain("\x1b[1;31merror:\x1b[0m x"), "error: x");
        assert_eq!(plain("\x1b[1m\x1b[4mUsage:\x1b[0m"), "Usage:");
        assert_eq!(plain("a\x1b[2mb\x1b[Kc\x1b"), "abc");
        assert_eq!(plain("no sequence"), "no sequence");
        assert_eq!(plain(""), "");
        assert!(!plain("\x1b[1;33mwarning:\x1b[0m").contains('\x1b'));
    }

    #[test]
    fn the_requested_color_follows_the_arguments() {
        let args =
            |list: &[&str]| -> ColorChoice { requested_color(list.iter().map(OsString::from)) };
        use ColorChoice::{Always, Auto, Never};
        // Nothing named: the default.
        assert_eq!(args(&["azroc", "run", "a.az"]), Auto);
        // `--color always`, with or without `=`, before or after the command.
        assert_eq!(args(&["azroc", "--color", "always"]), Always);
        assert_eq!(args(&["azroc", "--color=never", "check", "a.az"]), Never);
        assert_eq!(args(&["azroc", "run", "a.az", "--color", "always"]), Always);
        // An unknown value is left to clap.
        assert_eq!(args(&["azroc", "--color", "sometimes"]), Auto);
        // A value that merely contains the name of the argument is not it.
        assert_eq!(args(&["azroc", "run", "--color=always.az"]), Auto);
    }
}
