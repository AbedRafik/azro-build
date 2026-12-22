// azro-lexer — simpler than Python
use azro_ast::Span;
use azro_diagnostics::{LexError, Location, offset_to_location};

const MAX_SOURCE_BYTES: usize = 8 * 1024 * 1024;
const MAX_TOKENS: usize = 1_000_000;
const MAX_DELIMITER_NESTING: usize = 512;

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    None,
    /// A spelling that left the language (card AZ-0049): `def`, `True`, `False`,
    /// `none`, `None`. It is not a name; the parser rejects it with the form
    /// that stays.
    Removed(&'static str),
    /// $"Hello $name" — interpolated string. Parts alternate lit/var.
    InterpStr(Vec<String>), // even index = literal, odd index = var name
    Ident(String),
    Let,
    Def,
    Return,
    If,
    Elif,
    Else,
    While,
    For,
    In,
    Break,
    Continue,
    Class,
    Pass,
    And,
    Or,
    Not,
    Is,
    Lambda,
    Async,
    Await,
    Try,
    Catch,
    Finally,
    Raise,
    Import,
    From,
    As,
    // New keywords — simpler than Python
    Unless,
    Until,
    Repeat,
    Match,
    Colon,
    Comma,
    Dot,
    /// `..`: the inclusive range literal `a..b` (design AZ-0027, section 4).
    /// Two dots form one token; a dot followed by a digit still starts a
    /// number (`1.5`, `.5`), so `1..5` is `1`, `..`, `5`.
    DotDot,
    Arrow,
    Semicolon,
    At,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Plus,
    Minus,
    Star,
    StarStar,
    Slash,
    SlashSlash,
    Percent,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Assign,
    Amp,
    Pipe,
    Caret,
    Tilde,
    LtLt,
    GtGt,
    Question,
    /// => arrow (for simple lambdas: x => x * 2)
    FatArrow,
    /// |> pipeline operator: `x |> f` calls f(x)
    Pipeline,
    /// ?? null-coalescing operator: `a ?? b` returns b if a is null
    NullCoalesce,
    /// `export` keyword for marking module exports
    Export,
    /// `@verify` written as one word (decision D-02): the directive of a file.
    /// The sign glued to another word, and the same text inside a comment or a
    /// string literal, is not this token.
    Verify,
    Newline,
    Indent,
    Dedent,
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}
impl Token {
    pub fn new(k: TokenKind, s: usize, e: usize) -> Self {
        Self {
            kind: k,
            span: Span::new(s, e),
        }
    }
}

pub struct Lexer<'s> {
    src: &'s str,
    chars: std::iter::Peekable<std::str::CharIndices<'s>>,
    pos: usize,
    indent_stack: Vec<usize>,
    pending: std::collections::VecDeque<Token>,
    at_line_start: bool,
    nesting: usize,
}
impl<'s> Lexer<'s> {
    pub fn new(src: &'s str) -> Self {
        Self {
            src,
            chars: src.char_indices().peekable(),
            pos: 0,
            indent_stack: vec![0],
            pending: Default::default(),
            at_line_start: true,
            nesting: 0,
        }
    }
    fn peek_char(&mut self) -> Option<char> {
        self.chars.peek().map(|&(_, c)| c)
    }
    fn next_char(&mut self) -> Option<char> {
        if let Some((i, c)) = self.chars.next() {
            self.pos = i + c.len_utf8();
            Some(c)
        } else {
            None
        }
    }
    fn cur_pos(&mut self) -> usize {
        self.chars.peek().map(|&(i, _)| i).unwrap_or(self.src.len())
    }
    fn loc(&self) -> Location {
        offset_to_location(self.src, self.pos)
    }

    /// Gives the character a line ending adds to the value of a string literal. The caller has
    /// read the carriage return; the line feed of a `\r\n` ending is read here.
    fn line_ending_in_literal(&mut self) -> char {
        if self.peek_char() == Some('\n') {
            self.next_char();
        }
        '\n'
    }

    /// Reads the escape whose backslash is read and gives its character. `quote` closes the
    /// literal, `at` is the offset of the backslash. An escape that breaks a rule of a
    /// hexadecimal form gives the diagnostic of that rule at the line and the column of the
    /// backslash. A backslash that ends the source and an unknown escape keep the diagnostic
    /// of the lexer of before card AZ-0059.
    fn escape(&mut self, quote: char, at: usize) -> Result<char, LexError> {
        let Some(introducer) = self.next_char() else {
            return Err(LexError::UnterminatedString { loc: self.loc() });
        };
        match introducer {
            'n' => Ok('\n'),
            't' => Ok('\t'),
            'r' => Ok('\r'),
            'b' => Ok('\u{0008}'),
            'f' => Ok('\u{000C}'),
            'v' => Ok('\u{000B}'),
            '\\' => Ok('\\'),
            '"' => Ok('"'),
            '\'' => Ok('\''),
            '0' => Ok('\0'),
            'x' | 'u' | 'U' => self.hex_escape(introducer, quote, at),
            _ => Err(LexError::InvalidEscape {
                loc: self.loc(),
                ch: introducer,
            }),
        }
    }

    /// Reads the digits of `\x`, `\u` or `\U`: exactly two, four or eight hexadecimal digits
    /// that name a character of Unicode. A surrogate or a value above U+10FFFF is not one.
    fn hex_escape(&mut self, form: char, quote: char, at: usize) -> Result<char, LexError> {
        let required = match form {
            'x' => 2,
            'u' => 4,
            _ => 8,
        };
        let mut digits = String::with_capacity(required);
        let mut value: u32 = 0;
        while digits.len() < required {
            match self.peek_char() {
                Some(digit) if digit.is_ascii_hexdigit() => {
                    digits.push(digit);
                    value = 16 * value
                        + match digit {
                            '0'..='9' => digit as u32 - '0' as u32,
                            'a'..='f' => digit as u32 - 'a' as u32 + 10,
                            _ => digit as u32 - 'A' as u32 + 10,
                        };
                    self.next_char();
                }
                // Fewer digits than the form takes: the source, the literal or the digits end.
                Some(c) if c == quote || c == '\\' || c == '\n' || c == '\r' => break,
                Some(c) => {
                    return Err(LexError::EscapeNonHexDigit {
                        loc: offset_to_location(self.src, at),
                        form,
                        ch: c,
                    });
                }
                None => break,
            }
        }
        if digits.len() < required {
            return Err(LexError::EscapeDigitCount {
                loc: offset_to_location(self.src, at),
                form,
                required,
                found: digits.len(),
            });
        }
        match char::from_u32(value) {
            Some(character) => Ok(character),
            None if value > 0x10FFFF => Err(LexError::EscapeOutOfRange {
                loc: offset_to_location(self.src, at),
                form,
                digits,
            }),
            None => Err(LexError::EscapeSurrogate {
                loc: offset_to_location(self.src, at),
                form,
                digits,
            }),
        }
    }

    fn lex_string(&mut self, q: char, start: usize) -> Result<Token, LexError> {
        let mut s = String::new();
        loop {
            match self.next_char() {
                None => {
                    return Err(LexError::UnterminatedString {
                        loc: offset_to_location(self.src, start),
                    });
                }
                // The backslash is read: its offset is one byte back.
                Some('\\') => match self.peek_char() {
                    None => return Err(LexError::UnterminatedString { loc: self.loc() }),
                    Some(_) => s.push(self.escape(q, self.pos - 1)?),
                },
                Some(c) if c == q => break,
                // A line ending inside the literal is one line feed, whatever the line endings
                // of the source: the value of a program must not depend on the platform where
                // its file was checked out (the rule of Python 3, reference 2.1.2).
                Some('\r') => s.push(self.line_ending_in_literal()),
                Some(c) => s.push(c),
            }
        }
        Ok(Token::new(TokenKind::Str(s), start, self.cur_pos()))
    }

    /// Lex $"Hello $name" — interpolated string.
    /// Supports simple variables and balanced ${...} expressions.
    fn lex_interp_string(&mut self, start: usize) -> Result<Token, LexError> {
        let quote = match self.peek_char() {
            Some('"') => '"',
            Some('\'') => '\'',
            Some(ch) => {
                return Err(LexError::UnexpectedChar {
                    loc: self.loc(),
                    ch,
                });
            }
            None => {
                return Err(LexError::UnterminatedString {
                    loc: offset_to_location(self.src, start),
                });
            }
        };
        self.next_char();

        let mut parts = Vec::new();
        let mut literal = String::new();

        loop {
            match self.next_char() {
                None => {
                    return Err(LexError::UnterminatedString {
                        loc: offset_to_location(self.src, start),
                    });
                }
                Some(character) if character == quote => break,
                Some('\\') if self.peek_char() == Some('$') => {
                    self.next_char();
                    literal.push('$');
                }
                Some('\\') => match self.peek_char() {
                    None => {
                        return Err(LexError::UnterminatedString {
                            loc: offset_to_location(self.src, start),
                        });
                    }
                    Some(_) => literal.push(self.escape(quote, self.pos - 1)?),
                },
                Some('$') if self.peek_char() == Some('{') => {
                    self.next_char();
                    // Track every delimiter, not just braces. Otherwise deeply
                    // nested parentheses/brackets inside ${...} bypass the
                    // lexer nesting limit and reach the recursive parser.
                    let mut delimiters = vec!['}'];
                    let mut quote_in_expression = None;
                    let mut escaped = false;
                    let mut expression = String::new();

                    while let Some(character) = self.next_char() {
                        if character == '\r' {
                            // A line ending is one line feed here too, inside and outside a
                            // string literal nested in the expression.
                            expression.push(self.line_ending_in_literal());
                            continue;
                        }
                        if let Some(active_quote) = quote_in_expression {
                            expression.push(character);
                            if escaped {
                                escaped = false;
                            } else if character == '\\' {
                                escaped = true;
                            } else if character == active_quote {
                                quote_in_expression = None;
                            }
                            continue;
                        }

                        match character {
                            '"' | '\'' => {
                                quote_in_expression = Some(character);
                                expression.push(character);
                            }
                            '(' | '[' | '{' => {
                                if delimiters.len() >= MAX_DELIMITER_NESTING {
                                    return Err(LexError::NestingLimitExceeded {
                                        loc: self.loc(),
                                        limit: MAX_DELIMITER_NESTING,
                                    });
                                }
                                delimiters.push(match character {
                                    '(' => ')',
                                    '[' => ']',
                                    _ => '}',
                                });
                                expression.push(character);
                            }
                            ')' | ']' | '}' => {
                                if delimiters.last() != Some(&character) {
                                    return Err(LexError::UnexpectedChar {
                                        loc: self.loc(),
                                        ch: character,
                                    });
                                }
                                delimiters.pop();
                                if delimiters.is_empty() {
                                    break;
                                }
                                expression.push(character);
                            }
                            other => expression.push(other),
                        }
                    }

                    if !delimiters.is_empty() || quote_in_expression.is_some() {
                        return Err(LexError::UnterminatedString {
                            loc: offset_to_location(self.src, start),
                        });
                    }
                    if expression.trim().is_empty() {
                        return Err(LexError::UnexpectedChar {
                            loc: self.loc(),
                            ch: '}',
                        });
                    }
                    if parts.len() >= MAX_TOKENS {
                        return Err(LexError::TokenLimitExceeded {
                            loc: self.loc(),
                            limit: MAX_TOKENS,
                        });
                    }
                    parts.push(std::mem::take(&mut literal));
                    parts.push(expression);
                }
                Some('$') => {
                    let first = self.peek_char();
                    if first.is_some_and(|ch| unicode_ident::is_xid_start(ch) || ch == '_') {
                        let mut name = String::new();
                        name.push(first.unwrap_or('_'));
                        self.next_char();

                        loop {
                            match self.peek_char() {
                                Some(ch) if unicode_ident::is_xid_continue(ch) || ch == '_' => {
                                    name.push(ch);
                                    self.next_char();
                                }
                                Some('.') => {
                                    let mut lookahead = self.chars.clone();
                                    lookahead.next();
                                    if lookahead.peek().is_some_and(|(_, ch)| {
                                        unicode_ident::is_xid_start(*ch) || *ch == '_'
                                    }) {
                                        name.push('.');
                                        self.next_char();
                                    } else {
                                        break;
                                    }
                                }
                                _ => break,
                            }
                        }

                        if parts.len() >= MAX_TOKENS {
                            return Err(LexError::TokenLimitExceeded {
                                loc: self.loc(),
                                limit: MAX_TOKENS,
                            });
                        }
                        parts.push(std::mem::take(&mut literal));
                        parts.push(name);
                    } else {
                        literal.push('$');
                    }
                }
                Some('\r') => literal.push(self.line_ending_in_literal()),
                Some(character) => literal.push(character),
            }

            if literal.len() > MAX_SOURCE_BYTES {
                return Err(LexError::SourceTooLarge {
                    loc: self.loc(),
                    limit: MAX_SOURCE_BYTES,
                });
            }
        }

        parts.push(literal);
        Ok(Token::new(
            TokenKind::InterpStr(parts),
            start,
            self.cur_pos(),
        ))
    }

    fn invalid_number(&self, start: usize, literal: &str) -> LexError {
        LexError::InvalidNumber {
            loc: offset_to_location(self.src, start),
            literal: literal.to_string(),
        }
    }

    fn lex_number(&mut self, first: char, start: usize) -> Result<Token, LexError> {
        let mut literal = String::from(first);
        let mut is_float = first == '.';
        let mut previous_was_digit = first.is_ascii_digit();

        while let Some(character) = self.peek_char() {
            if character.is_ascii_digit() {
                literal.push(character);
                self.next_char();
                previous_was_digit = true;
            } else if character == '_' {
                let mut lookahead = self.chars.clone();
                lookahead.next();
                if !previous_was_digit
                    || !lookahead
                        .peek()
                        .is_some_and(|(_, next)| next.is_ascii_digit())
                {
                    return Err(self.invalid_number(start, &literal));
                }
                literal.push(character);
                self.next_char();
                previous_was_digit = false;
            } else if character == '.' {
                let mut lookahead = self.chars.clone();
                lookahead.next();
                let followed_by_digit = lookahead
                    .peek()
                    .is_some_and(|(_, next)| next.is_ascii_digit());
                if !followed_by_digit {
                    break;
                }
                if is_float {
                    return Err(self.invalid_number(start, &literal));
                }
                is_float = true;
                literal.push(character);
                self.next_char();
                previous_was_digit = false;
            } else if character == 'e' || character == 'E' {
                if literal.contains('e') || literal.contains('E') {
                    return Err(self.invalid_number(start, &literal));
                }
                if !previous_was_digit {
                    return Err(self.invalid_number(start, &literal));
                }
                is_float = true;
                literal.push(character);
                self.next_char();
                if matches!(self.peek_char(), Some('+' | '-')) {
                    literal.push(self.next_char().unwrap_or('+'));
                }
                if !self.peek_char().is_some_and(|next| next.is_ascii_digit()) {
                    return Err(self.invalid_number(start, &literal));
                }
                previous_was_digit = false;
            } else {
                break;
            }
        }

        if !previous_was_digit {
            return Err(self.invalid_number(start, &literal));
        }

        let end = self.cur_pos();
        let clean = literal.replace('_', "");
        if is_float {
            let value = clean
                .parse::<f64>()
                .map_err(|_| self.invalid_number(start, &literal))?;
            if !value.is_finite() {
                return Err(self.invalid_number(start, &literal));
            }
            Ok(Token::new(TokenKind::Float(value), start, end))
        } else {
            let value = clean
                .parse::<i64>()
                .map_err(|_| self.invalid_number(start, &literal))?;
            Ok(Token::new(TokenKind::Int(value), start, end))
        }
    }

    fn lex_ident(&mut self, first: char, start: usize) -> Token {
        let mut id = String::from(first);
        while let Some(&(_, c)) = self.chars.peek() {
            // Accept alphanumeric, underscore, and Unicode combining marks
            // (e.g. Devanagari virama ्, Arabic diacritics, etc.) so that
            // non-Latin scripts like Hindi and Arabic form complete tokens.
            if unicode_ident::is_xid_continue(c) || c == '_' {
                id.push(c);
                self.next_char();
            } else {
                break;
            }
        }
        let end = self.cur_pos();
        Token::new(kw_or_ident(id), start, end)
    }
    fn process_indent(&mut self, indent: usize, ls: usize) -> Result<(), LexError> {
        let cur = *self.indent_stack.last().unwrap();
        if indent > cur {
            self.indent_stack.push(indent);
            self.pending
                .push_back(Token::new(TokenKind::Indent, ls, ls + indent));
        } else if indent < cur {
            while *self.indent_stack.last().unwrap() > indent {
                self.indent_stack.pop();
                self.pending
                    .push_back(Token::new(TokenKind::Dedent, ls, ls));
            }
            if *self.indent_stack.last().unwrap() != indent {
                return Err(LexError::IndentError {
                    loc: offset_to_location(self.src, ls),
                });
            }
        }
        Ok(())
    }
    pub fn tokenize(mut self) -> Result<Vec<Token>, LexError> {
        if self.src.len() > MAX_SOURCE_BYTES {
            return Err(LexError::SourceTooLarge {
                loc: offset_to_location(self.src, MAX_SOURCE_BYTES),
                limit: MAX_SOURCE_BYTES,
            });
        }
        let mut tokens = Vec::new();
        loop {
            while let Some(t) = self.pending.pop_front() {
                if tokens.len() >= MAX_TOKENS {
                    return Err(LexError::TokenLimitExceeded {
                        loc: offset_to_location(self.src, self.cur_pos()),
                        limit: MAX_TOKENS,
                    });
                }
                tokens.push(t);
            }
            if tokens.len() >= MAX_TOKENS {
                return Err(LexError::TokenLimitExceeded {
                    loc: offset_to_location(self.src, self.cur_pos()),
                    limit: MAX_TOKENS,
                });
            }
            if self.at_line_start && self.nesting == 0 {
                let ls = self.cur_pos();
                let mut sp = 0usize;
                loop {
                    match self.peek_char() {
                        Some(' ') => {
                            sp += 1;
                            self.next_char();
                        }
                        Some('\t') => {
                            sp += 4;
                            self.next_char();
                        }
                        _ => break,
                    }
                }
                match self.peek_char() {
                    Some('\n') | Some('\r') => {
                        self.next_char();
                        continue;
                    }
                    Some('#') => {
                        while let Some(c) = self.peek_char() {
                            if c == '\n' {
                                break;
                            }
                            self.next_char();
                        }
                        self.next_char();
                        continue;
                    }
                    None => {
                        while self.indent_stack.len() > 1 {
                            self.indent_stack.pop();
                            tokens.push(Token::new(
                                TokenKind::Dedent,
                                self.src.len(),
                                self.src.len(),
                            ));
                        }
                        tokens.push(Token::new(TokenKind::Eof, self.src.len(), self.src.len()));
                        return Ok(tokens);
                    }
                    _ => {}
                }
                self.process_indent(sp, ls)?;
                self.at_line_start = false;
                while let Some(t) = self.pending.pop_front() {
                    tokens.push(t);
                }
            }
            let start = self.cur_pos();
            let ch = match self.next_char() {
                Some(c) => c,
                None => {
                    while self.indent_stack.len() > 1 {
                        self.indent_stack.pop();
                        tokens.push(Token::new(
                            TokenKind::Dedent,
                            self.src.len(),
                            self.src.len(),
                        ));
                    }
                    tokens.push(Token::new(TokenKind::Eof, self.src.len(), self.src.len()));
                    return Ok(tokens);
                }
            };
            match ch {
                ' ' | '\t' => continue,
                '#' => {
                    while let Some(c) = self.peek_char() {
                        if c == '\n' {
                            break;
                        }
                        self.next_char();
                    }
                    continue;
                }
                '\n' | '\r' => {
                    if self.nesting == 0 {
                        tokens.push(Token::new(TokenKind::Newline, start, self.cur_pos()));
                        self.at_line_start = true;
                    }
                    continue;
                }
                // Interpolated string: $"
                '$' if self.peek_char() == Some('"') || self.peek_char() == Some('\'') => {
                    tokens.push(self.lex_interp_string(start)?);
                }
                // Bare $ outside string context — treat as unexpected (could be used for shell-like syntax later)
                '$' => {
                    return Err(LexError::UnexpectedChar {
                        loc: offset_to_location(self.src, start),
                        ch: '$',
                    });
                }
                '"' | '\'' => tokens.push(self.lex_string(ch, start)?),
                '0'..='9' => tokens.push(self.lex_number(ch, start)?),
                // Two dots are the range token, tested before the number that a
                // dot followed by a digit starts: `1..5` is `1`, `..`, `5`, and
                // `1.5`, `.5` and the member access `a.b` do not change.
                '.' if self.peek_char() == Some('.') => {
                    self.next_char();
                    tokens.push(Token::new(TokenKind::DotDot, start, self.cur_pos()));
                }
                '.' if self.peek_char().is_some_and(|next| next.is_ascii_digit()) => {
                    tokens.push(self.lex_number(ch, start)?);
                }
                c if unicode_ident::is_xid_start(c) || c == '_' => {
                    tokens.push(self.lex_ident(ch, start))
                }
                '+' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::PlusEq, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Plus, start, self.cur_pos()));
                    }
                }
                '-' => {
                    if self.peek_char() == Some('>') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Arrow, start, self.cur_pos()));
                    } else if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::MinusEq, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Minus, start, self.cur_pos()));
                    }
                }
                '*' => {
                    if self.peek_char() == Some('*') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::StarStar, start, self.cur_pos()));
                    } else if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::StarEq, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Star, start, self.cur_pos()));
                    }
                }
                '/' => {
                    if self.peek_char() == Some('/') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::SlashSlash, start, self.cur_pos()));
                    } else if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::SlashEq, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Slash, start, self.cur_pos()));
                    }
                }
                '%' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::PercentEq, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Percent, start, self.cur_pos()));
                    }
                }
                '=' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Eq, start, self.cur_pos()));
                    } else if self.peek_char() == Some('>') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::FatArrow, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Assign, start, self.cur_pos()));
                    }
                }
                '!' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Ne, start, self.cur_pos()));
                    } else {
                        return Err(LexError::UnexpectedChar {
                            loc: self.loc(),
                            ch: '!',
                        });
                    }
                }
                '<' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Le, start, self.cur_pos()));
                    } else if self.peek_char() == Some('<') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::LtLt, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Lt, start, self.cur_pos()));
                    }
                }
                '>' => {
                    if self.peek_char() == Some('=') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Ge, start, self.cur_pos()));
                    } else if self.peek_char() == Some('>') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::GtGt, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Gt, start, self.cur_pos()));
                    }
                }
                '&' => tokens.push(Token::new(TokenKind::Amp, start, self.cur_pos())),
                '|' => {
                    if self.peek_char() == Some('>') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::Pipeline, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Pipe, start, self.cur_pos()));
                    }
                }
                '^' => tokens.push(Token::new(TokenKind::Caret, start, self.cur_pos())),
                '~' => tokens.push(Token::new(TokenKind::Tilde, start, self.cur_pos())),
                ':' => tokens.push(Token::new(TokenKind::Colon, start, self.cur_pos())),
                ',' => tokens.push(Token::new(TokenKind::Comma, start, self.cur_pos())),
                '.' => tokens.push(Token::new(TokenKind::Dot, start, self.cur_pos())),
                ';' => tokens.push(Token::new(TokenKind::Semicolon, start, self.cur_pos())),
                // `@verify` is the directive of a file only when the word is glued to
                // the sign and is a whole word; `@ verify`, `@verified` and `@name`
                // keep the sign and the name as two tokens.
                '@' => {
                    let mut word = String::new();
                    let mut lookahead = self.chars.clone();
                    while let Some(&(_, c)) = lookahead.peek() {
                        if unicode_ident::is_xid_continue(c) || c == '_' {
                            word.push(c);
                            lookahead.next();
                        } else {
                            break;
                        }
                    }
                    if word == "verify" {
                        self.chars = lookahead;
                        tokens.push(Token::new(TokenKind::Verify, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::At, start, self.cur_pos()));
                    }
                }
                '?' => {
                    if self.peek_char() == Some('?') {
                        self.next_char();
                        tokens.push(Token::new(TokenKind::NullCoalesce, start, self.cur_pos()));
                    } else {
                        tokens.push(Token::new(TokenKind::Question, start, self.cur_pos()));
                    }
                }
                '(' => {
                    if self.nesting >= MAX_DELIMITER_NESTING {
                        return Err(LexError::NestingLimitExceeded {
                            loc: offset_to_location(self.src, start),
                            limit: MAX_DELIMITER_NESTING,
                        });
                    }
                    self.nesting += 1;
                    tokens.push(Token::new(TokenKind::LParen, start, self.cur_pos()));
                }
                ')' => {
                    self.nesting = self.nesting.saturating_sub(1);
                    tokens.push(Token::new(TokenKind::RParen, start, self.cur_pos()));
                }
                '[' => {
                    if self.nesting >= MAX_DELIMITER_NESTING {
                        return Err(LexError::NestingLimitExceeded {
                            loc: offset_to_location(self.src, start),
                            limit: MAX_DELIMITER_NESTING,
                        });
                    }
                    self.nesting += 1;
                    tokens.push(Token::new(TokenKind::LBracket, start, self.cur_pos()));
                }
                ']' => {
                    self.nesting = self.nesting.saturating_sub(1);
                    tokens.push(Token::new(TokenKind::RBracket, start, self.cur_pos()));
                }
                '{' => {
                    if self.nesting >= MAX_DELIMITER_NESTING {
                        return Err(LexError::NestingLimitExceeded {
                            loc: offset_to_location(self.src, start),
                            limit: MAX_DELIMITER_NESTING,
                        });
                    }
                    self.nesting += 1;
                    tokens.push(Token::new(TokenKind::LBrace, start, self.cur_pos()));
                }
                '}' => {
                    self.nesting = self.nesting.saturating_sub(1);
                    tokens.push(Token::new(TokenKind::RBrace, start, self.cur_pos()));
                }
                other => {
                    return Err(LexError::UnexpectedChar {
                        loc: offset_to_location(self.src, start),
                        ch: other,
                    });
                }
            }
        }
    }
}

fn kw_or_ident(s: String) -> TokenKind {
    match s.as_str() {
        "let" => TokenKind::Let,
        "fn" => TokenKind::Def,
        "def" => TokenKind::Removed("def"),
        "return" => TokenKind::Return,
        "if" => TokenKind::If,
        "elif" => TokenKind::Elif,
        "else" => TokenKind::Else,
        "while" => TokenKind::While,
        "until" => TokenKind::Until,
        "for" => TokenKind::For,
        "in" => TokenKind::In,
        "repeat" => TokenKind::Repeat,
        "match" => TokenKind::Match,
        "unless" => TokenKind::Unless,
        "break" => TokenKind::Break,
        "continue" => TokenKind::Continue,
        "class" => TokenKind::Class,
        "pass" => TokenKind::Pass,
        "and" => TokenKind::And,
        "or" => TokenKind::Or,
        "not" => TokenKind::Not,
        "is" => TokenKind::Is,
        "lambda" => TokenKind::Lambda,
        "async" => TokenKind::Async,
        "await" => TokenKind::Await,
        "try" => TokenKind::Try,
        "catch" => TokenKind::Catch,
        "finally" => TokenKind::Finally,
        "raise" => TokenKind::Raise,
        "import" => TokenKind::Import,
        "from" => TokenKind::From,
        "as" => TokenKind::As,
        "true" => TokenKind::Bool(true),
        "false" => TokenKind::Bool(false),
        "null" => TokenKind::None,
        "True" => TokenKind::Removed("True"),
        "False" => TokenKind::Removed("False"),
        "none" => TokenKind::Removed("none"),
        "None" => TokenKind::Removed("None"),
        "export" => TokenKind::Export,
        _ => TokenKind::Ident(s),
    }
}

pub fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    Lexer::new(src).tokenize()
}

#[cfg(test)]
mod tests {
    use super::{TokenKind, lex};
    use azro_diagnostics::LexError;

    #[test]
    fn two_dots_are_one_token_and_a_dot_before_a_digit_still_starts_a_number() {
        let kinds = |source: &str| {
            lex(source)
                .unwrap()
                .into_iter()
                .filter(|token| !matches!(token.kind, TokenKind::Eof | TokenKind::Newline))
                .map(|token| token.kind.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            kinds("1..5"),
            vec![TokenKind::Int(1), TokenKind::DotDot, TokenKind::Int(5)]
        );
        // A dot followed by a digit still starts a number, and a member access
        // still takes one dot.
        assert_eq!(kinds("1.5"), vec![TokenKind::Float(1.5)]);
        assert_eq!(kinds(".5"), vec![TokenKind::Float(0.5)]);
        assert_eq!(
            kinds("a.b"),
            vec![
                TokenKind::Ident("a".to_owned()),
                TokenKind::Dot,
                TokenKind::Ident("b".to_owned())
            ]
        );
    }

    #[test]
    fn rejects_malformed_and_out_of_range_numeric_literals() {
        for source in [
            "1__2",
            "1_",
            "1e",
            "1e+",
            "1.2.3",
            "1e2e3",
            "9223372036854775808",
            "1e999",
        ] {
            assert!(
                matches!(lex(source), Err(LexError::InvalidNumber { .. })),
                "{source}"
            );
        }
    }

    #[test]
    fn the_spellings_that_left_the_language_are_neither_keywords_nor_names() {
        let kinds = |source: &str| {
            lex(source)
                .unwrap()
                .into_iter()
                .map(|token| token.kind)
                .filter(|kind| !matches!(kind, TokenKind::Eof))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            kinds("def True False none None"),
            vec![
                TokenKind::Removed("def"),
                TokenKind::Removed("True"),
                TokenKind::Removed("False"),
                TokenKind::Removed("none"),
                TokenKind::Removed("None"),
            ]
        );
        // The spelling that stays is the keyword, and a name that contains the
        // word is a name.
        assert_eq!(
            kinds("fn true false null defx None_type"),
            vec![
                TokenKind::Def,
                TokenKind::Bool(true),
                TokenKind::Bool(false),
                TokenKind::None,
                TokenKind::Ident("defx".to_string()),
                TokenKind::Ident("None_type".to_string()),
            ]
        );
    }

    #[test]
    fn identifiers_follow_unicode_xid_rules() {
        let tokens = lex("سَلام").unwrap();
        assert!(matches!(&tokens[0].kind, TokenKind::Ident(name) if name == "سَلام"));
        assert!(matches!(
            lex("name\\u{0964}"),
            Err(LexError::UnexpectedChar { .. })
        ));
    }

    #[test]
    fn parses_valid_decimal_and_scientific_literals() {
        let tokens = lex("12 1_000 1.25 .5 2e3 4.5E-2").unwrap();
        let values = tokens
            .into_iter()
            .map(|token| token.kind)
            .collect::<Vec<_>>();
        assert!(matches!(values[0], TokenKind::Int(12)));
        assert!(matches!(values[1], TokenKind::Int(1000)));
        assert!(matches!(values[2], TokenKind::Float(value) if value == 1.25));
        assert!(matches!(values[3], TokenKind::Float(value) if value == 0.5));
        assert!(matches!(values[4], TokenKind::Float(value) if value == 2000.0));
        assert!(matches!(values[5], TokenKind::Float(value) if (value - 0.045).abs() < 1e-12));
    }

    #[test]
    fn rejects_source_and_delimiter_depth_above_limits() {
        let too_deep = format!("{}0{}", "(".repeat(513), ")".repeat(513));
        assert!(matches!(
            lex(&too_deep),
            Err(LexError::NestingLimitExceeded { .. })
        ));
        let too_deep_interpolation = format!("$\"${{ {}1{} }}\"", "(".repeat(513), ")".repeat(513));
        assert!(matches!(
            lex(&too_deep_interpolation),
            Err(LexError::NestingLimitExceeded { .. })
        ));
        let too_large = " ".repeat(8 * 1024 * 1024 + 1);
        assert!(matches!(
            lex(&too_large),
            Err(LexError::SourceTooLarge { .. })
        ));
    }

    #[test]
    fn a_line_ending_inside_a_string_literal_is_one_line_feed() {
        let lf = concat!(
            "? \"line one\nline two\"\n",
            "let name = \"Ada\"\n",
            "? $\"hello $name,\n",
            "second ${name +\n\"!\"} line\"\n"
        );
        fn kinds(source: &str) -> Vec<TokenKind> {
            lex(source)
                .unwrap()
                .into_iter()
                .map(|token| token.kind)
                .collect()
        }
        // A line ending outside a literal is not changed, and a CRLF ending takes one byte more
        // than LF, so the spans differ between the two sources; the kinds of the tokens must not.
        let expected = vec![
            TokenKind::Question,
            TokenKind::Str("line one\nline two".to_string()),
            TokenKind::Newline,
            TokenKind::Let,
            TokenKind::Ident("name".to_string()),
            TokenKind::Assign,
            TokenKind::Str("Ada".to_string()),
            TokenKind::Newline,
            TokenKind::Question,
            TokenKind::InterpStr(vec![
                "hello ".to_string(),
                "name".to_string(),
                ",\nsecond ".to_string(),
                "name +\n\"!\"".to_string(),
                " line".to_string(),
            ]),
            TokenKind::Newline,
            TokenKind::Eof,
        ];
        assert_eq!(kinds(lf), expected);
        assert_eq!(kinds(&lf.replace('\n', "\r\n")), expected);
        assert_eq!(kinds(&lf.replace('\n', "\r")), expected);
        // The escape `\r` stays the only way to write a carriage return.
        let escaped = lex("\"a\\rb\"").unwrap();
        assert!(matches!(&escaped[0].kind, TokenKind::Str(s) if s.as_str() == "a\rb"));
    }
}

#[cfg(test)]
mod interpolation_regression_tests {
    use super::{TokenKind, lex};
    use azro_diagnostics::LexError;

    #[test]
    fn braced_interpolation_tracks_nested_braces_and_quoted_braces() {
        let tokens = lex("$\"value: ${{\"x\": \"}\"}[\"x\"]}\"").unwrap();
        assert!(
            matches!(&tokens[0].kind, TokenKind::InterpStr(parts) if parts.len() == 3 && parts[1].contains("\"x\""))
        );
    }

    #[test]
    fn rejects_empty_and_unterminated_braced_interpolation() {
        assert!(matches!(
            lex("$\"${}\""),
            Err(LexError::UnexpectedChar { .. })
        ));
        assert!(matches!(
            lex("$\"${value\""),
            Err(LexError::UnterminatedString { .. })
        ));
    }

    #[test]
    fn lone_dollar_is_literal_and_escaped_dollar_stays_literal() {
        let tokens = lex("$\"price: $5 and \\$name\"").unwrap();
        assert!(
            matches!(&tokens[0].kind, TokenKind::InterpStr(parts) if parts.len() == 1 && parts[0] == "price: $5 and $name")
        );
    }
}

/// The `@verify` directive of a file (card AZ-0088, decision D-02): one token,
/// produced only by the sign glued to the whole word.
#[cfg(test)]
mod verify_directive_tests {
    use super::{TokenKind, lex};

    fn kinds(source: &str) -> Vec<TokenKind> {
        lex(source)
            .unwrap()
            .into_iter()
            .map(|token| token.kind)
            .filter(|kind| !matches!(kind, TokenKind::Eof))
            .collect()
    }

    #[test]
    fn the_sign_glued_to_the_whole_word_is_one_token_with_exact_spans() {
        let tokens = lex("@verify memory, init, bounds, contracts").unwrap();
        assert!(matches!(tokens[0].kind, TokenKind::Verify));
        assert_eq!((tokens[0].span.start, tokens[0].span.end), (0, 7));
        assert_eq!(
            tokens[1..4]
                .iter()
                .map(|token| token.kind.clone())
                .collect::<Vec<_>>(),
            vec![
                TokenKind::Ident("memory".to_string()),
                TokenKind::Comma,
                TokenKind::Ident("init".to_string()),
            ]
        );
        assert_eq!((tokens[1].span.start, tokens[1].span.end), (8, 14));
        // The sign alone on a line that follows another token is still glued to
        // the word only.
        assert_eq!(
            kinds("let x = 1\n@verify all"),
            vec![
                TokenKind::Let,
                TokenKind::Ident("x".to_string()),
                TokenKind::Assign,
                TokenKind::Int(1),
                TokenKind::Newline,
                TokenKind::Verify,
                TokenKind::Ident("all".to_string()),
            ]
        );
    }

    #[test]
    fn the_sign_glued_to_another_word_is_not_the_directive() {
        assert_eq!(
            kinds("@verified"),
            vec![TokenKind::At, TokenKind::Ident("verified".to_string())]
        );
        assert_eq!(
            kinds("@ verify"),
            vec![TokenKind::At, TokenKind::Ident("verify".to_string())]
        );
        assert_eq!(
            kinds("@name"),
            vec![TokenKind::At, TokenKind::Ident("name".to_string())]
        );
        assert_eq!(kinds("@"), vec![TokenKind::At]);
        // A word that contains the directive is a name.
        assert_eq!(
            kinds("re@verify"),
            vec![TokenKind::Ident("re".to_string()), TokenKind::Verify]
        );
    }

    #[test]
    fn the_same_text_in_a_comment_or_a_string_literal_is_not_a_directive() {
        assert_eq!(
            kinds("# @verify all\nlet x = 1"),
            vec![
                TokenKind::Let,
                TokenKind::Ident("x".to_string()),
                TokenKind::Assign,
                TokenKind::Int(1),
            ]
        );
        for source in ["let s = \"@verify all\"", "let s = '@verify all'"] {
            assert_eq!(
                kinds(source),
                vec![
                    TokenKind::Let,
                    TokenKind::Ident("s".to_string()),
                    TokenKind::Assign,
                    TokenKind::Str("@verify all".to_string()),
                ],
                "{source}"
            );
        }
        // The literal parts of an interpolated string, and the text of an
        // interpolation, are parts of the string token.
        let tokens = lex("? $\"text @verify all and $verify\"").unwrap();
        assert!(matches!(
            &tokens[1].kind,
            TokenKind::InterpStr(parts) if parts == &[
                "text @verify all and ".to_string(),
                "verify".to_string(),
                "".to_string(),
            ]
        ));
        // The text of an interpolation is collected as the expression of the part.
        let tokens = lex("? $\"value: ${@verify all}\"").unwrap();
        assert!(matches!(
            &tokens[1].kind,
            TokenKind::InterpStr(parts) if parts == &[
                "value: ".to_string(),
                "@verify all".to_string(),
                "".to_string(),
            ]
        ));
        assert!(
            lex(
                "# @verify all\nlet s = \"@verify all\"\n? $\"@verify all\"\n? $\"${@verify all}\""
            )
            .unwrap()
            .iter()
            .all(|token| !matches!(token.kind, TokenKind::Verify))
        );
    }
}
