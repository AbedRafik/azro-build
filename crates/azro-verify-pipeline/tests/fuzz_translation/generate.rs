//! The generator of the inputs of the translation fuzz target.
//!
//! Four families feed the lexer, the parser and the translation, each drawn
//! in a case of four:
//!
//! * [`Input::Text`] of arbitrary characters ([`text`]): mostly the ASCII of
//!   programs, one character in five from anywhere in Unicode;
//! * [`Input::Text`] of *soup* ([`soup`]): the spellings of the language
//!   (keywords, operators, literals, removed spellings, the forms of the
//!   explicit domain and of the verification) joined at random;
//! * [`Input::Text`] of a *program* ([`program`]): lines built from the
//!   shapes of the language over random expressions, with the indentation
//!   of a block structure and some of it wrong;
//! * [`Input::Tokens`] ([`tokens`]): a soup of tokens with spans of their
//!   own, given to the parser with a text the spans may not fit.

use azro_lexer::{Token, TokenKind};

use crate::rng::Rng;

/// One input of a case.
#[derive(Debug, Clone)]
pub enum Input {
    /// A source text: the lexer, the parser and the translation read it.
    Text(String),
    /// Tokens and the text their spans name: the parser reads the tokens
    /// and the translation the text.
    Tokens(Vec<Token>, String),
}

/// The characters a program is mostly made of.
const ASCII: &[char] = &[
    '\n', ' ', ' ', ' ', '\t', 'a', 'b', 'c', 'd', 'e', 'f', 'n', 'o', 'r', 's', 't', 'x', 'y',
    'i', 'j', '0', '1', '2', '5', '(', ')', '[', ']', '{', '}', ':', ',', '.', '+', '-', '*', '/',
    '=', '<', '>', '!', '@', '#', '$', '%', '^', '&', '|', '~', '?', ';', '"', '\'', '\\', '_',
    '\r', 'A', 'Z', '3', '7', '9', ' ',
];

/// Any character: a letter of a non-Latin script, a combining mark, a
/// control character, the byte order mark, a private-use character.
const UNICODE: &[char] = &[
    'é',
    '中',
    'ᄀ',
    '́',
    '\u{200B}',
    '\u{FEFF}',
    '\u{1F600}',
    '\u{00A0}',
    '\u{2028}',
    '\u{0000}',
    '\u{000B}',
    '\u{000C}',
    '\u{0085}',
    '\u{E000}',
    'ß',
    'İ',
    'ﬁ',
];

/// The spellings of the language, for the soup and the programs.
const KEYWORDS: &[&str] = &[
    "fn", "let", "return", "if", "elif", "else", "while", "for", "in", "break", "continue",
    "class", "pass", "and", "or", "not", "is", "lambda", "async", "await", "try", "catch",
    "finally", "raise", "import", "from", "as", "unless", "until", "repeat", "match", "export",
    "verify", "requires", "ensures", "unsafe", "contract", "mem", "explicit", "release", "alloc",
    "self", "result", "def", "True", "False", "none", "None",
];
const OPERATORS: &[&str] = &[
    "(", ")", "[", "]", "{", "}", ":", ",", ".", "..", "->", ";", "@", "+", "-", "*", "**", "/",
    "//", "%", "+=", "-=", "*=", "/=", "%=", "==", "!=", "<", "<=", ">", ">=", "=", "&", "|", "^",
    "~", "<<", ">>", "?", "=>", "|>", "??",
];
const LITERALS: &[&str] = &[
    "0",
    "1",
    "1.5",
    "0x1F",
    "0b101",
    "1e3",
    ".5",
    "5.",
    "\"s\"",
    "''",
    "'a'",
    "\"\\x41\"",
    "\"\\u{1F600}\"",
    "\"\\q\"",
    "$\"a $b c\"",
    "$\"${x}\"",
    "[1, 2]",
    "{1: 2}",
    "(1, 2)",
    "()",
    "[]",
    "{}",
    "null",
    "true",
    "false",
    "1..5",
    "-1",
    "9223372036854775808",
];
const NAMES: &[&str] = &[
    "x", "y", "z", "a", "b", "print", "type", "int", "float", "str", "bool", "list", "dict", "f",
    "g", "math", "result", "self", "value", "length", "name", "_", "__init__", "K", "Item",
];

/// A random character: four of five from [`ASCII`], one from [`UNICODE`].
fn character(rng: &mut Rng) -> char {
    if rng.chance(0.8) {
        *rng.pick(ASCII)
    } else {
        *rng.pick(UNICODE)
    }
}

/// A source text of arbitrary characters.
pub fn text(rng: &mut Rng) -> String {
    (0..rng.between(0, 300)).map(|_| character(rng)).collect()
}

/// A random name of one to six letters.
fn name(rng: &mut Rng) -> String {
    (0..rng.between(1, 6))
        .map(|_| {
            if rng.chance(0.95) {
                *rng.pick(&['a', 'b', 'c', 'x', 'y', 'n', 'o', 't', '_'])
            } else {
                character(rng)
            }
        })
        .collect()
}

/// A string literal, closed or not, with escapes.
fn string_literal(rng: &mut Rng) -> String {
    let quote = if rng.chance(0.8) { '"' } else { '\'' };
    let mut text = String::from(quote);
    for _ in 0..rng.between(0, 8) {
        match rng.below(6) {
            0 => text.push_str("\\n"),
            1 => text.push_str("\\x"),
            2 => text.push_str("\\u{"),
            3 => text.push('"'),
            4 => text.push(character(rng)),
            _ => text.push('\\'),
        }
    }
    if rng.chance(0.85) {
        text.push(quote);
    }
    text
}

/// A random atom of an expression: a literal or a name at depth 0, and
/// below that a list, a dict, a tuple, a call, a subscript, a slice or a
/// lambda whose own expressions are one level shallower.
fn atom(rng: &mut Rng, depth: usize) -> String {
    if depth == 0 {
        return match rng.below(5) {
            0 => rng.between(0, 99).to_string(),
            1 => format!("{}.{}", rng.between(0, 9), rng.between(0, 9)),
            2 => (*rng.pick(NAMES)).to_owned(),
            3 => string_literal(rng),
            _ => (*rng.pick(&["null", "true", "false"])).to_owned(),
        };
    }
    let inner = depth - 1;
    match rng.below(14) {
        0 => rng.between(0, 99).to_string(),
        1 => format!("{}.{}", rng.between(0, 9), rng.between(0, 9)),
        2 => (*rng.pick(NAMES)).to_owned(),
        3 => string_literal(rng),
        4 => format!("[{}]", expressions(rng, 2, inner)),
        5 => format!("{{{}}}", expressions(rng, 2, inner)),
        6 => format!("({})", expressions(rng, 2, inner)),
        7 => "null".to_owned(),
        8 => "true".to_owned(),
        9 => format!("{}({})", name(rng), expressions(rng, 2, inner)),
        10 => format!("{}[{}]", name(rng), index(rng, inner)),
        11 => format!("{}[{}:{}]", name(rng), index(rng, inner), index(rng, inner)),
        12 => format!("lambda {}: {}", name(rng), expression(rng, inner)),
        _ => format!("{} => {}", name(rng), expression(rng, inner)),
    }
}

/// A random expression of depth at most `depth`.
fn expression(rng: &mut Rng, depth: usize) -> String {
    if depth == 0 || rng.chance(0.4) {
        return atom(rng, depth);
    }
    let inner = depth - 1;
    match rng.below(8) {
        0 | 1 => format!(
            "{} {} {}",
            expression(rng, inner),
            *rng.pick(&["and", "or", "in", "not in", "is", "is not"]),
            expression(rng, inner)
        ),
        2 | 3 => format!(
            "{} {} {}",
            expression(rng, inner),
            *rng.pick(&[
                "+", "-", "*", "/", "//", "%", "**", "==", "!=", "<", "<=", ">", ">=", "&", "|",
                "^", "<<", ">>", "|>", "??", "..",
            ]),
            expression(rng, inner)
        ),
        4 => format!(
            "{}{}",
            *rng.pick(&["-", "not ", "~", "+"]),
            expression(rng, inner)
        ),
        5 => format!("({})", expression(rng, inner)),
        6 => format!(
            "{} if {} else {}",
            expression(rng, inner),
            expression(rng, inner),
            expression(rng, inner)
        ),
        _ => format!(
            "{} is not {}",
            expression(rng, inner),
            expression(rng, inner)
        ),
    }
}

/// An index: never empty, as the grammar requires.
fn index(rng: &mut Rng, depth: usize) -> String {
    if rng.chance(0.3) {
        expression(rng, depth)
    } else {
        rng.between(0, 9).to_string()
    }
}

/// Up to `count` expressions of depth at most `depth`, comma-separated.
fn expressions(rng: &mut Rng, count: usize, depth: usize) -> String {
    (0..rng.between(0, count))
        .map(|_| {
            if rng.chance(0.15) {
                format!("{} = {}", name(rng), expression(rng, depth))
            } else {
                expression(rng, depth)
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// A source text of spellings of the language joined at random.
pub fn soup(rng: &mut Rng) -> String {
    let mut text = String::new();
    for _ in 0..rng.between(1, 40) {
        let word = match rng.below(10) {
            0..=2 => (*rng.pick(KEYWORDS)).to_owned(),
            3..=4 => (*rng.pick(OPERATORS)).to_owned(),
            5 => (*rng.pick(LITERALS)).to_owned(),
            6 => string_literal(rng),
            7..=8 => name(rng),
            _ => format!(
                "@verify {}",
                *rng.pick(&["all", "contracts", "memory, int", "none"])
            ),
        };
        text.push_str(&word);
        match rng.below(6) {
            0 => text.push('\n'),
            1 => text.push_str("\n    "),
            2 => text.push_str("\n        "),
            3 => text.push(' '),
            4 => text.push_str("\r\n"),
            _ => {}
        }
    }
    text
}

/// A block of at most `depth` levels under the line that opens it, written
/// at `indent`; `in_function` tells whether a `return`, a `raise`, a `break`
/// or a `continue` may stand in it. Every line has the shape the grammar
/// admits, so that most programs parse; one line in ten loses its
/// indentation or gains a stray colon.
fn block(rng: &mut Rng, depth: usize, indent: usize, in_function: bool, text: &mut String) {
    if depth == 0 {
        return;
    }
    let pad = "    ".repeat(indent);
    let nested =
        |rng: &mut Rng, text: &mut String| block(rng, depth - 1, indent + 1, in_function, text);
    for _ in 0..rng.between(1, 4) {
        let mut line = match rng.below(11) {
            0 => format!("{} = {}", name(rng), expression(rng, 2)),
            1 => format!("let {} = {}", name(rng), expression(rng, 2)),
            2 => format!(
                "{} {}= {}",
                name(rng),
                *rng.pick(&["+", "-", "*", "/", "%"]),
                expression(rng, 1)
            ),
            3 => format!("? {}", expression(rng, 2)),
            4 => {
                text.push_str(&format!("{pad}if {}:\n", expression(rng, 2)));
                nested(rng, text);
                if rng.chance(0.3) {
                    text.push_str(&format!("{pad}elif {}:\n", expression(rng, 1)));
                    nested(rng, text);
                }
                if rng.chance(0.3) {
                    text.push_str(&format!("{pad}else:\n"));
                    nested(rng, text);
                }
                continue;
            }
            5 => {
                text.push_str(&format!("{pad}while {}:\n", expression(rng, 2)));
                nested(rng, text);
                continue;
            }
            6 => {
                text.push_str(&format!("{pad}try:\n"));
                nested(rng, text);
                text.push_str(&format!("{pad}catch {}:\n", name(rng)));
                nested(rng, text);
                if rng.chance(0.3) {
                    text.push_str(&format!("{pad}finally:\n"));
                    nested(rng, text);
                }
                continue;
            }
            7 if in_function => match rng.below(3) {
                0 => format!("return {}", expression(rng, 2)),
                1 => "return".to_owned(),
                _ => format!("raise {}", expression(rng, 1)),
            },
            8 if in_function => (*rng.pick(&["break", "continue"])).to_owned(),
            9 => format!("{}({})", name(rng), expressions(rng, 3, 2)),
            _ => (*rng.pick(&["pass", "true", "null"])).to_owned(),
        };
        // One line in ten is wrong on purpose.
        match rng.below(10) {
            0 => line.insert_str(0, "    "),
            1 => line.push(':'),
            _ => {}
        }
        text.push_str(&pad);
        text.push_str(&line);
        text.push('\n');
    }
}

/// A source text that looks like a program: a directive, then functions,
/// classes and statements of the top level.
pub fn program(rng: &mut Rng) -> String {
    let mut text = String::new();
    if rng.chance(0.2) {
        text.push_str(&format!(
            "@verify {}\n",
            *rng.pick(&["all", "contracts", "memory", "int, bounds"])
        ));
    }
    for _ in 0..rng.between(1, 8) {
        match rng.below(12) {
            0..=4 => {
                let params = (0..rng.between(0, 3))
                    .map(|_| match rng.below(3) {
                        0 => name(rng),
                        1 => format!(
                            "{}: {}",
                            name(rng),
                            *rng.pick(&["int", "float", "str", "bool", "list", "dict"])
                        ),
                        _ => format!("{} = {}", name(rng), atom(rng, 0)),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let result = if rng.chance(0.5) {
                    format!(
                        " -> {}",
                        *rng.pick(&["int", "float", "str", "bool", "none"])
                    )
                } else {
                    String::new()
                };
                let explicit = if rng.chance(0.15) {
                    " mem explicit"
                } else {
                    ""
                };
                text.push_str(&format!("fn {}({params}){result}{explicit}:\n", name(rng)));
                for clause in ["requires", "ensures"] {
                    if rng.chance(0.15) {
                        text.push_str(&format!("    {clause} {}\n", expression(rng, 1)));
                    }
                }
                let depth = rng.between(1, 3);
                block(rng, depth, 1, true, &mut text);
            }
            5 => {
                text.push_str(&format!("class {}:\n", name(rng)));
                let mut body = String::new();
                block(rng, 2, 1, false, &mut body);
                if rng.chance(0.5) {
                    body.push_str(&format!(
                        "    fn {}(self{}):\n",
                        name(rng),
                        if rng.chance(0.5) { ", x" } else { "" }
                    ));
                    block(rng, 2, 2, true, &mut body);
                    if rng.chance(0.5) {
                        body.push_str("        self.x = 1\n");
                    }
                }
                text.push_str(&body);
            }
            6 => text.push_str(&format!("let {} = {}\n", name(rng), expression(rng, 2))),
            7 => text.push_str(&format!("? {}\n", expression(rng, 2))),
            8 => {
                text.push_str(&format!("if {}:\n", expression(rng, 1)));
                block(rng, 2, 1, false, &mut text);
            }
            9 => text.push_str(&format!("import {}\n", name(rng))),
            10 => text.push_str(&format!("{} = {}\n", name(rng), expression(rng, 2))),
            _ => text.push_str("pass\n"),
        }
    }
    text
}

/// Every kind of token, with its payload.
fn token_kind(rng: &mut Rng) -> TokenKind {
    match rng.below(93) {
        0 => TokenKind::Int(*rng.pick(&[0, 1, -1, i64::MAX, i64::MIN])),
        1 => TokenKind::Float(*rng.pick(&[0.0, 1.5, f64::NAN, f64::INFINITY])),
        2 => TokenKind::Str((*rng.pick(&["", "a", "\"", "\n", "héllo"])).to_owned()),
        3 => TokenKind::Bool(rng.chance(0.5)),
        4 => TokenKind::None,
        5 => TokenKind::Removed(rng.pick(&["def", "True", "False", "none", "None", ""])),
        6 => {
            let parts = (0..rng.between(0, 4))
                .map(|_| (*rng.pick(&["", "a", "$", "{", "def", "None"])).to_owned())
                .collect();
            TokenKind::InterpStr(parts)
        }
        7 => TokenKind::Ident((*rng.pick(KEYWORDS)).to_owned()),
        8 => TokenKind::Ident(name(rng)),
        9 => TokenKind::Let,
        10 => TokenKind::Def,
        11 => TokenKind::Return,
        12 => TokenKind::If,
        13 => TokenKind::Elif,
        14 => TokenKind::Else,
        15 => TokenKind::While,
        16 => TokenKind::For,
        17 => TokenKind::In,
        18 => TokenKind::Break,
        19 => TokenKind::Continue,
        20 => TokenKind::Class,
        21 => TokenKind::Pass,
        22 => TokenKind::And,
        23 => TokenKind::Or,
        24 => TokenKind::Not,
        25 => TokenKind::Is,
        26 => TokenKind::Lambda,
        27 => TokenKind::Async,
        28 => TokenKind::Await,
        29 => TokenKind::Try,
        30 => TokenKind::Catch,
        31 => TokenKind::Finally,
        32 => TokenKind::Raise,
        33 => TokenKind::Import,
        34 => TokenKind::From,
        35 => TokenKind::As,
        36 => TokenKind::Unless,
        37 => TokenKind::Until,
        38 => TokenKind::Repeat,
        39 => TokenKind::Match,
        40 => TokenKind::Colon,
        41 => TokenKind::Comma,
        42 => TokenKind::Dot,
        43 => TokenKind::DotDot,
        44 => TokenKind::Arrow,
        45 => TokenKind::Semicolon,
        46 => TokenKind::At,
        47 => TokenKind::LParen,
        48 => TokenKind::RParen,
        49 => TokenKind::LBracket,
        50 => TokenKind::RBracket,
        51 => TokenKind::LBrace,
        52 => TokenKind::RBrace,
        53 => TokenKind::Plus,
        54 => TokenKind::Minus,
        55 => TokenKind::Star,
        56 => TokenKind::StarStar,
        57 => TokenKind::Slash,
        58 => TokenKind::SlashSlash,
        59 => TokenKind::Percent,
        60 => TokenKind::PlusEq,
        61 => TokenKind::MinusEq,
        62 => TokenKind::StarEq,
        63 => TokenKind::SlashEq,
        64 => TokenKind::PercentEq,
        65 => TokenKind::Eq,
        66 => TokenKind::Ne,
        67 => TokenKind::Lt,
        68 => TokenKind::Le,
        69 => TokenKind::Gt,
        70 => TokenKind::Ge,
        71 => TokenKind::Assign,
        72 => TokenKind::Amp,
        73 => TokenKind::Pipe,
        74 => TokenKind::Caret,
        75 => TokenKind::Tilde,
        76 => TokenKind::LtLt,
        77 => TokenKind::GtGt,
        78 => TokenKind::Question,
        79 => TokenKind::FatArrow,
        80 => TokenKind::Pipeline,
        81 => TokenKind::NullCoalesce,
        82 => TokenKind::Export,
        83 => TokenKind::Verify,
        84 => TokenKind::Newline,
        85 => TokenKind::Indent,
        86 => TokenKind::Dedent,
        87 => TokenKind::Eof,
        88 => TokenKind::Ident(String::new()),
        89 => TokenKind::Ident("x".repeat(rng.between(0, 30))),
        90 => TokenKind::Str("\u{0000}".repeat(rng.between(0, 5))),
        91 => TokenKind::InterpStr(vec![String::new(); 1]),
        _ => TokenKind::Str("a".repeat(rng.between(0, 40))),
    }
}

/// A soup of tokens with spans of their own, over a short text.
pub fn tokens(rng: &mut Rng) -> Input {
    let src = match rng.below(3) {
        0 => String::new(),
        1 => text(rng),
        _ => soup(rng),
    };
    let len = src.len();
    let list = (0..rng.between(0, 40))
        .map(|_| {
            let start = rng.between(0, len + 4);
            let end = start + rng.between(0, 4);
            Token::new(token_kind(rng), start, end)
        })
        .collect();
    Input::Tokens(list, src)
}

/// The next input of the stream, and the name of its family: one of four.
pub fn input(rng: &mut Rng) -> (Input, &'static str) {
    match rng.below(4) {
        0 => (Input::Text(text(rng)), "text"),
        1 => (Input::Text(soup(rng)), "soup"),
        2 => (Input::Text(program(rng)), "program"),
        _ => (tokens(rng), "tokens"),
    }
}
