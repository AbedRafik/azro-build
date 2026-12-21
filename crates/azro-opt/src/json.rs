//! The JSON values, parser and writer of the trusted base
//! (`docs/architecture/VERIFIED_OPTIMIZATION_LAYER_SPEC.md`, section 6.5,
//! component 4). The contracts and the evidence records are JSON documents
//! (`VERIFIED_OPTIMIZATION_LAYER_SPEC.md`, sections 4.1 and 5.1).
//!
//! The parser is written here because the build of this task is offline and
//! the registry cache holds no JSON crate. It is strict, as the specification
//! requires of the record (EV-01): no duplicate member name, no number that
//! is not finite, no byte after the document, no nesting beyond
//! [`MAX_DEPTH`], no lone surrogate and no control character in a string.

use std::fmt;

/// The greatest nesting a document may have.
pub const MAX_DEPTH: usize = 64;

/// A JSON value. Members keep the order of the document.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    /// `null`.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// An integer that fits in 64 bits.
    Int(i64),
    /// Any other number.
    Float(f64),
    /// A string.
    Str(String),
    /// An array.
    Array(Vec<Json>),
    /// An object, its members in the order they were read.
    Object(Vec<(String, Json)>),
}

/// A refusal of the parser or of the writer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonError {
    /// The byte offset of the cause, when the parser refused.
    pub offset: usize,
    /// The cause.
    pub message: String,
}

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (byte {})", self.message, self.offset)
    }
}

impl std::error::Error for JsonError {}

/// Parses one JSON document.
pub fn parse(text: &str) -> Result<Json, JsonError> {
    Parser {
        bytes: text.as_bytes(),
        pos: 0,
    }
    .document()
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn error(&self, message: &str) -> JsonError {
        JsonError {
            offset: self.pos,
            message: message.to_owned(),
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_whitespace(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn eat(&mut self, byte: u8) -> bool {
        if self.peek() == Some(byte) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, byte: u8, what: &str) -> Result<(), JsonError> {
        if self.eat(byte) {
            Ok(())
        } else {
            Err(self.error(what))
        }
    }

    fn document(&mut self) -> Result<Json, JsonError> {
        self.skip_whitespace();
        let value = self.value(0)?;
        self.skip_whitespace();
        if self.pos != self.bytes.len() {
            return Err(self.error("bytes after the end of the document"));
        }
        Ok(value)
    }

    fn value(&mut self, depth: usize) -> Result<Json, JsonError> {
        if depth >= MAX_DEPTH {
            return Err(self.error("nesting deeper than the limit"));
        }
        match self.peek() {
            Some(b'{') => self.object(depth),
            Some(b'[') => self.array(depth),
            Some(b'"') => {
                self.pos += 1;
                Ok(Json::Str(self.string()?))
            }
            Some(b't') => self.literal(b"true", Json::Bool(true)),
            Some(b'f') => self.literal(b"false", Json::Bool(false)),
            Some(b'n') => self.literal(b"null", Json::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => Err(self.error("expected a value")),
        }
    }

    fn literal(&mut self, text: &[u8], value: Json) -> Result<Json, JsonError> {
        if self.bytes[self.pos..].starts_with(text) {
            self.pos += text.len();
            Ok(value)
        } else {
            Err(self.error("expected a literal"))
        }
    }

    fn object(&mut self, depth: usize) -> Result<Json, JsonError> {
        self.pos += 1;
        let mut members = Vec::new();
        self.skip_whitespace();
        if self.eat(b'}') {
            return Ok(Json::Object(members));
        }
        loop {
            self.skip_whitespace();
            self.expect(b'"', "expected a member name")?;
            let name = self.string()?;
            if members.iter().any(|(key, _)| key == &name) {
                return Err(self.error("duplicate member name"));
            }
            self.skip_whitespace();
            self.expect(b':', "expected `:` after a member name")?;
            self.skip_whitespace();
            let value = self.value(depth + 1)?;
            members.push((name, value));
            self.skip_whitespace();
            if self.eat(b',') {
                continue;
            }
            self.expect(b'}', "expected `,` or `}`")?;
            return Ok(Json::Object(members));
        }
    }

    fn array(&mut self, depth: usize) -> Result<Json, JsonError> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_whitespace();
        if self.eat(b']') {
            return Ok(Json::Array(items));
        }
        loop {
            self.skip_whitespace();
            items.push(self.value(depth + 1)?);
            self.skip_whitespace();
            if self.eat(b',') {
                continue;
            }
            self.expect(b']', "expected `,` or `]`")?;
            return Ok(Json::Array(items));
        }
    }

    /// Reads a string after its opening quote.
    fn string(&mut self) -> Result<String, JsonError> {
        let mut out: Vec<u8> = Vec::new();
        loop {
            let byte = self
                .peek()
                .ok_or_else(|| self.error("unterminated string"))?;
            self.pos += 1;
            match byte {
                b'"' => {
                    return String::from_utf8(out)
                        .map_err(|_| self.error("a string that is not UTF-8"));
                }
                b'\\' => self.escape(&mut out)?,
                0x00..=0x1f => return Err(self.error("control character in a string")),
                _ => out.push(byte),
            }
        }
    }

    /// Reads one escape sequence after the backslash.
    fn escape(&mut self, out: &mut Vec<u8>) -> Result<(), JsonError> {
        let escape = self
            .peek()
            .ok_or_else(|| self.error("unterminated escape"))?;
        self.pos += 1;
        match escape {
            b'"' => out.push(b'"'),
            b'\\' => out.push(b'\\'),
            b'/' => out.push(b'/'),
            b'b' => out.push(0x08),
            b'f' => out.push(0x0c),
            b'n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'u' => {
                let unit = self.hex4()?;
                let scalar = if (0xd800..=0xdbff).contains(&unit) {
                    self.expect(b'\\', "expected the low surrogate of a pair")?;
                    self.expect(b'u', "expected the low surrogate of a pair")?;
                    let low = self.hex4()?;
                    if !(0xdc00..=0xdfff).contains(&low) {
                        return Err(self.error("invalid low surrogate"));
                    }
                    0x1_0000 + ((unit - 0xd800) << 10) + (low - 0xdc00)
                } else {
                    if (0xdc00..=0xdfff).contains(&unit) {
                        return Err(self.error("lone low surrogate"));
                    }
                    unit
                };
                let character = char::from_u32(scalar)
                    .ok_or_else(|| self.error("a code point that is not a scalar value"))?;
                let mut buffer = [0u8; 4];
                out.extend_from_slice(character.encode_utf8(&mut buffer).as_bytes());
            }
            _ => return Err(self.error("unknown escape sequence")),
        }
        Ok(())
    }

    fn hex4(&mut self) -> Result<u32, JsonError> {
        let mut value = 0u32;
        for _ in 0..4 {
            let byte = self.peek().ok_or_else(|| self.error("short escape"))?;
            let digit = (byte as char)
                .to_digit(16)
                .ok_or_else(|| self.error("expected a hexadecimal digit"))?;
            value = value * 16 + digit;
            self.pos += 1;
        }
        Ok(value)
    }

    fn number(&mut self) -> Result<Json, JsonError> {
        let start = self.pos;
        self.eat(b'-');
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.digits();
            }
            _ => return Err(self.error("expected a digit")),
        }
        let mut integral = true;
        if self.eat(b'.') {
            integral = false;
            if !self.digits() {
                return Err(self.error("expected a digit after the decimal point"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            integral = false;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.digits() {
                return Err(self.error("expected a digit after the exponent"));
            }
        }
        let text = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.error("a number that is not UTF-8"))?;
        if integral && let Ok(integer) = text.parse::<i64>() {
            return Ok(Json::Int(integer));
        }
        let float: f64 = text.parse().map_err(|_| self.error("invalid number"))?;
        if float.is_finite() {
            Ok(Json::Float(float))
        } else {
            Err(self.error("a number that is not finite"))
        }
    }

    /// Consumes the digits; tells whether there was at least one.
    fn digits(&mut self) -> bool {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        self.pos > start
    }
}

impl Json {
    /// An object built from `(name, value)` pairs.
    #[must_use]
    pub fn object(members: Vec<(&str, Json)>) -> Json {
        Json::Object(
            members
                .into_iter()
                .map(|(name, value)| (name.to_owned(), value))
                .collect(),
        )
    }

    /// A string value.
    #[must_use]
    pub fn string(value: impl Into<String>) -> Json {
        Json::Str(value.into())
    }

    /// An array of strings.
    #[must_use]
    pub fn strings(values: &[String]) -> Json {
        Json::Array(values.iter().cloned().map(Json::Str).collect())
    }

    /// The member `name` of an object.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Json> {
        match self {
            Json::Object(members) => members
                .iter()
                .find(|(key, _)| key == name)
                .map(|(_, value)| value),
            _ => None,
        }
    }

    /// The member `name` of an object, mutable.
    pub fn get_mut(&mut self, name: &str) -> Option<&mut Json> {
        match self {
            Json::Object(members) => members
                .iter_mut()
                .find(|(key, _)| key == name)
                .map(|(_, value)| value),
            _ => None,
        }
    }

    /// The elements when the value is an array, mutable.
    pub fn as_array_mut(&mut self) -> Option<&mut Vec<Json>> {
        match self {
            Json::Array(elements) => Some(elements),
            _ => None,
        }
    }

    /// The value when it is a string.
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(text) => Some(text),
            _ => None,
        }
    }

    /// The value when it is an array.
    #[must_use]
    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(items) => Some(items),
            _ => None,
        }
    }

    /// The value when it is an object.
    #[must_use]
    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        match self {
            Json::Object(members) => Some(members),
            _ => None,
        }
    }

    /// The value when it is an integer.
    #[must_use]
    pub fn as_int(&self) -> Option<i64> {
        match self {
            Json::Int(integer) => Some(*integer),
            _ => None,
        }
    }

    /// The value when it is a number.
    #[must_use]
    pub fn as_number(&self) -> Option<f64> {
        match self {
            Json::Int(integer) => Some(*integer as f64),
            Json::Float(float) => Some(*float),
            _ => None,
        }
    }

    /// The value when it is a boolean.
    #[must_use]
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(boolean) => Some(*boolean),
            _ => None,
        }
    }

    /// Whether the value is `null`.
    #[must_use]
    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }

    /// The nesting of the value: 1 for a scalar, one more for each level.
    #[must_use]
    pub fn depth(&self) -> usize {
        match self {
            Json::Null | Json::Bool(_) | Json::Int(_) | Json::Float(_) | Json::Str(_) => 1,
            Json::Array(items) => 1 + items.iter().map(Json::depth).max().unwrap_or(0),
            Json::Object(members) => {
                1 + members
                    .iter()
                    .map(|(_, value)| value.depth())
                    .max()
                    .unwrap_or(0)
            }
        }
    }

    /// Whether any string in the value equals one of `words`.
    #[must_use]
    pub fn contains_any_string(&self, words: &[&str]) -> bool {
        match self {
            Json::Str(text) => words.contains(&text.as_str()),
            Json::Array(items) => items.iter().any(|item| item.contains_any_string(words)),
            Json::Object(members) => members
                .iter()
                .any(|(_, value)| value.contains_any_string(words)),
            _ => false,
        }
    }

    /// The compact text of the value, its members in memory order.
    pub fn write(&self) -> Result<String, JsonError> {
        let mut out = String::new();
        self.write_into(&mut out)?;
        Ok(out)
    }

    fn write_into(&self, out: &mut String) -> Result<(), JsonError> {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(true) => out.push_str("true"),
            Json::Bool(false) => out.push_str("false"),
            Json::Int(integer) => out.push_str(&integer.to_string()),
            Json::Float(float) => {
                if !float.is_finite() {
                    return Err(JsonError {
                        offset: 0,
                        message: "a number that is not finite".to_owned(),
                    });
                }
                out.push_str(&format!("{float:?}"));
            }
            Json::Str(text) => write_string(text, out),
            Json::Array(items) => {
                out.push('[');
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    item.write_into(out)?;
                }
                out.push(']');
            }
            Json::Object(members) => {
                out.push('{');
                for (index, (name, value)) in members.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    write_string(name, out);
                    out.push(':');
                    value.write_into(out)?;
                }
                out.push('}');
            }
        }
        Ok(())
    }

    /// The canonical text of a context object (G-05): the members of every
    /// object at every depth sorted by name, no white space, and every value
    /// a string or an object. Any other value is refused.
    pub fn canonical_object_text(&self) -> Result<String, JsonError> {
        fn canonical(value: &Json, out: &mut String, depth: usize) -> Result<(), JsonError> {
            if depth >= MAX_DEPTH {
                return Err(JsonError {
                    offset: 0,
                    message: "nesting deeper than the limit".to_owned(),
                });
            }
            match value {
                Json::Str(text) => write_string(text, out),
                Json::Object(members) => {
                    let mut sorted = members.clone();
                    sorted.sort_by(|(left, _), (right, _)| left.cmp(right));
                    if sorted.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                        return Err(JsonError {
                            offset: 0,
                            message: "duplicate member name".to_owned(),
                        });
                    }
                    out.push('{');
                    for (index, (name, value)) in sorted.iter().enumerate() {
                        if index > 0 {
                            out.push(',');
                        }
                        write_string(name, out);
                        out.push(':');
                        canonical(value, out, depth + 1)?;
                    }
                    out.push('}');
                }
                _ => {
                    return Err(JsonError {
                        offset: 0,
                        message: "a value of the context that is neither a string nor an object"
                            .to_owned(),
                    });
                }
            }
            Ok(())
        }
        match self {
            Json::Object(_) => {
                let mut out = String::new();
                canonical(self, &mut out, 0)?;
                Ok(out)
            }
            _ => Err(JsonError {
                offset: 0,
                message: "the context is not an object".to_owned(),
            }),
        }
    }
}

fn write_string(text: &str, out: &mut String) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            control if (control as u32) < 0x20 => {
                let code = control as u32;
                out.push_str("\\u00");
                out.push(HEX[(code >> 4) as usize] as char);
                out.push(HEX[(code & 0xf) as usize] as char);
            }
            other => out.push(other),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::{Json, JsonError, MAX_DEPTH, parse};

    #[test]
    fn parses_and_writes_back_compactly() {
        let text = r#" { "b" : [1, -2, true, false, null, 1.5, "x\"y\\z\n\u00e9\ud834\udd1e"] , "a":{"c":[]} }"#;
        let value = parse(text).expect("a valid document");
        assert_eq!(
            value.write().expect("finite"),
            r#"{"b":[1,-2,true,false,null,1.5,"x\"y\\z\né𝄞"],"a":{"c":[]}}"#
        );
        let again = parse(&value.write().expect("finite")).expect("round trip");
        assert_eq!(again, value);
        assert_eq!(
            value.get("a").and_then(|a| a.get("c")).unwrap().as_array(),
            Some(&[][..])
        );
        assert_eq!(value.depth(), 3);
    }

    #[test]
    fn rejects_malformed_documents() {
        let cases = [
            r#"{"a":1,"a":2}"#, // duplicate member
            r#"{"a":1}x"#,
            r#"{"a":1} {"b":2}"#, // bytes after the document
            r#"{"a":1e999}"#,
            r#"{"a":-1e999}"#, // not finite
            r#"{"a":01}"#,
            r#"{"a":.5}"#,
            r#"{"a":1.}"#,
            r#"{"a":1e}"#,
            r#"{"a":"\q"}"#,
            r#"{"a":"\ud800"}"#,
            r#"{"a":"\udc00"}"#,
            r#"{"a":"\ud800A"}"#,
            "{\"a\":\"\t\"}",
            r#"{"a":tru}"#,
            r#"{"a":1,}"#,
            r#"[1,]"#,
            r#"{a:1}"#,
            r#"{"a" 1}"#,
            "",
            " ",
        ];
        for text in cases {
            assert!(parse(text).is_err(), "accepted: {text:?}");
        }
        assert!(parse("{\"a\":\"\u{1}\"}").is_err(), "a control character");
        assert!(
            parse("\"\u{7f}\"").is_ok(),
            "DEL is not a control character"
        );
    }

    #[test]
    fn rejects_deep_nesting() {
        let deep = format!("{}{}", "[".repeat(MAX_DEPTH + 1), "]".repeat(MAX_DEPTH + 1));
        assert!(parse(&deep).is_err());
        let limit = format!("{}{}", "[".repeat(MAX_DEPTH), "]".repeat(MAX_DEPTH));
        assert!(parse(&limit).is_ok(), "{:?}", parse(&limit));
    }

    #[test]
    fn numbers_keep_their_form() {
        assert_eq!(parse("9223372036854775807"), Ok(Json::Int(i64::MAX)));
        assert_eq!(parse("-9223372036854775808"), Ok(Json::Int(i64::MIN)));
        assert_eq!(parse("3.0"), Ok(Json::Float(3.0)));
        assert_eq!(parse("2e2"), Ok(Json::Float(200.0)));
        assert_eq!(
            parse("9223372036854775808"),
            Ok(Json::Float(9_223_372_036_854_775_808.0))
        );
        assert_eq!(
            Json::Float(f64::NAN).write(),
            Err(JsonError {
                offset: 0,
                message: "a number that is not finite".to_owned(),
            })
        );
    }

    #[test]
    fn canonical_text_sorts_every_object_and_refuses_other_values() {
        let value = parse(r#"{"b":"2","a":{"z":"1","y":"2"},"c":{"k":"v"}}"#).unwrap();
        assert_eq!(
            value.canonical_object_text().unwrap(),
            r#"{"a":{"y":"2","z":"1"},"b":"2","c":{"k":"v"}}"#
        );
        assert_eq!(
            value.write().unwrap(),
            r#"{"b":"2","a":{"z":"1","y":"2"},"c":{"k":"v"}}"#
        );
        assert!(
            parse(r#"{"a":1}"#)
                .unwrap()
                .canonical_object_text()
                .is_err()
        );
        assert!(
            parse(r#"{"a":[1]}"#)
                .unwrap()
                .canonical_object_text()
                .is_err()
        );
        assert!(parse("[1]").unwrap().canonical_object_text().is_err());
        assert_eq!(
            parse(r#"{"a":"x\"y\n"}"#)
                .unwrap()
                .canonical_object_text()
                .unwrap(),
            r#"{"a":"x\"y\n"}"#
        );
    }

    #[test]
    fn accessors_and_string_search() {
        let value = parse(r#"{"checks":[],"verdict":"PASS","note":"no PASS here"}"#).unwrap();
        assert!(value.get("verdict").unwrap().contains_any_string(&[
            "PASS",
            "FAIL",
            "INCONCLUSIVE"
        ]));
        assert!(!value.get("checks").unwrap().contains_any_string(&["PASS"]));
        assert_eq!(value.as_object().unwrap().len(), 3);
        assert!(value.get("missing").is_none());
        assert!(value.as_array().is_none());
        let strings = Json::strings(&["a".to_owned(), "b".to_owned()]);
        assert_eq!(strings.write().unwrap(), r#"["a","b"]"#);
        assert_eq!(Json::Int(-1).as_number(), Some(-1.0));
        assert!(Json::Null.is_null());
        assert_eq!(Json::string("s").as_str(), Some("s"));
        assert_eq!(Json::Bool(true).as_bool(), Some(true));
        assert_eq!(Json::Int(7).as_int(), Some(7));
        assert_eq!(Json::object(Vec::new()).write().unwrap(), "{}");
    }
}
