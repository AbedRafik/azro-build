// azro-syntax — Syntax Profiles for azro lang
//
// A Syntax Profile lets developers write Azro source code using different
// writing styles, programming syntaxes, or human languages — without changing
// the language itself.
//
// Pipeline:
//   Source Code (profile syntax)
//       │
//       ▼
//   Syntax Translator        ← this crate
//       │
//       ▼
//   Canonical Azro Source
//       │
//       ▼
//   Lexer → Parser → AST → Interpreter
//
// The lexer and parser NEVER see custom syntax. They always receive canonical
// Azro source code.
//
// Translation rules:
//   - String literals are NEVER modified
//   - Char literals are NEVER modified
//   - Comments are NEVER modified
//   - Variable / function / property names are NEVER modified
//   - Only language tokens (keywords, operators, stdlib module names) are
//     translated.

use std::collections::HashMap;
use std::fs;
use std::io::Read;

const MAX_SYNTAX_PROFILE_BYTES: u64 = 1024 * 1024;
const MAX_SYNTAX_PROFILE_ITEMS: usize = 4096;
use std::path::{Path, PathBuf};

// =========================================================================
// Canonical Azro keywords
// =========================================================================
//
// These are the reserved keywords of the Azro language. A syntax profile may
// provide aliases for any of them; the translator converts every alias back
// to the canonical form before lexing.
//
// `print` is special: it is a builtin function (not a reserved keyword), but
// profiles are allowed to alias it as if it were a keyword for convenience.
// The translator treats it identically to a keyword alias.

pub const CANONICAL_KEYWORDS: &[&str] = &[
    "print", "fn", "let", "return", "import", "from", "as", "if", "elif", "else", "unless",
    "while", "until", "for", "in", "break", "continue", "match", "class", "pass", "and", "or",
    "not", "is", "lambda", "async", "await", "try", "catch", "finally", "raise", "true", "false",
    "null",
];

pub const CANONICAL_OPERATORS: &[&str] = &[
    "assign",
    "equal",
    "not_equal",
    "greater",
    "less",
    "greater_eq",
    "less_eq",
    "plus",
    "minus",
    "multiply",
    "divide",
    "floor_div",
    "mod",
    "power",
    "plus_eq",
    "minus_eq",
    "mul_eq",
    "div_eq",
    "mod_eq",
    "and",
    "or",
    "not",
    "bit_and",
    "bit_or",
    "bit_xor",
    "bit_not",
    "shl",
    "shr",
    "arrow",
    "fat_arrow",
];

pub const CANONICAL_STDLIB: &[&str] = &[
    "math", "string", "list", "dict", "io", "time", "random", "json", "os", "api", "keyboard",
    "mouse",
];

// =========================================================================
// SyntaxProfile — parsed contents of a syntax.toml file
// =========================================================================

#[derive(Debug, Clone, Default)]
pub struct SyntaxProfile {
    pub version: u32,
    pub enabled: bool,
    pub name: String,
    pub description: String,
    pub author: String,
    pub canonical: bool,

    /// Map: canonical keyword → list of aliases (first = preferred form)
    pub keywords: HashMap<String, Vec<String>>,
    /// Map: canonical operator name → list of aliases
    pub operators: HashMap<String, Vec<String>>,
    /// Map: canonical stdlib module name → list of aliases
    pub stdlib: HashMap<String, Vec<String>>,
    /// Map: package-defined language token → list of aliases
    /// (from the optional [language] section)
    pub language: HashMap<String, Vec<String>>,
}

impl SyntaxProfile {
    /// An empty profile that produces no translation.
    pub fn empty() -> Self {
        SyntaxProfile {
            version: 1,
            enabled: true,
            canonical: true,
            ..Default::default()
        }
    }

    /// The default Azro profile — canonical syntax, no aliases.
    pub fn canonical() -> Self {
        Self::empty()
    }
}

// =========================================================================
// SyntaxTable — a flat lookup table used by the translator
// =========================================================================
//
// Maps every known alias → its canonical form. Built by merging one or more
// SyntaxProfile values together.
//
// Merge order (later overrides earlier):
//   1. Canonical Azro Syntax (implicit — every canonical maps to itself)
//   2. Project syntax.toml
//   3. Imported package syntax.toml files

#[derive(Debug, Clone, Default)]
pub struct SyntaxTable {
    /// alias (lowercased) → canonical keyword
    keywords: HashMap<String, String>,
    /// alias → canonical operator name (e.g. "assign" → "assign")
    operators: HashMap<String, String>,
    /// For each canonical operator name, the actual operator string used by
    /// canonical Azro (e.g. "assign" → "="). Built from CANONICAL_OPERATORS.
    operator_strings: HashMap<String, String>,
    /// alias → canonical stdlib module name
    stdlib: HashMap<String, String>,
    /// alias → canonical language token (package extensions)
    language: HashMap<String, String>,

    /// For the `apply` command: canonical keyword → preferred alias.
    /// The preferred alias is the FIRST entry in the profile's alias list.
    preferred_keyword: HashMap<String, String>,
    preferred_operator: HashMap<String, String>,
    preferred_stdlib: HashMap<String, String>,
    preferred_language: HashMap<String, String>,

    /// Human-readable name of the profile (for `syntax info`).
    pub profile_name: String,
    pub profile_description: String,
    pub profile_author: String,
    pub is_canonical: bool,
}

impl SyntaxTable {
    /// Build the canonical Azro syntax table — every keyword maps to itself,
    /// no aliases. Translation is a no-op.
    pub fn canonical() -> Self {
        let mut t = SyntaxTable {
            profile_name: "Canonical Azro".into(),
            profile_description: "Default Azro syntax (no aliases)".into(),
            profile_author: "Abed Rafik".into(),
            is_canonical: true,
            ..Default::default()
        };
        for &kw in CANONICAL_KEYWORDS {
            t.keywords.insert(kw.into(), kw.into());
            t.preferred_keyword.insert(kw.into(), kw.into());
        }
        for &op_name in CANONICAL_OPERATORS {
            let op_str = canonical_operator_string(op_name).unwrap_or("");
            // operators maps the actual operator STRING (e.g. "=") to the
            // canonical operator NAME (e.g. "assign").
            if !op_str.is_empty() {
                t.operators.insert(op_str.into(), op_name.into());
            }
            // preferred_operator maps the canonical NAME to the preferred
            // operator string (which for canonical Azro is itself).
            t.preferred_operator.insert(op_name.into(), op_str.into());
            t.operator_strings.insert(op_name.into(), op_str.into());
        }
        for &m in CANONICAL_STDLIB {
            t.stdlib.insert(m.into(), m.into());
            t.preferred_stdlib.insert(m.into(), m.into());
        }
        t
    }

    /// Merge another table into this one. Later definitions (from `other`)
    /// override earlier ones (in `self`).
    pub fn merge(&mut self, other: &SyntaxTable) {
        for (k, v) in &other.keywords {
            self.keywords.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.operators {
            self.operators.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.operator_strings {
            self.operator_strings.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.stdlib {
            self.stdlib.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.language {
            self.language.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.preferred_keyword {
            self.preferred_keyword.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.preferred_operator {
            self.preferred_operator.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.preferred_stdlib {
            self.preferred_stdlib.insert(k.clone(), v.clone());
        }
        for (k, v) in &other.preferred_language {
            self.preferred_language.insert(k.clone(), v.clone());
        }
        if !other.profile_name.is_empty() {
            self.profile_name = other.profile_name.clone();
        }
        if !other.profile_description.is_empty() {
            self.profile_description = other.profile_description.clone();
        }
        if !other.profile_author.is_empty() {
            self.profile_author = other.profile_author.clone();
        }
        if !other.is_canonical {
            self.is_canonical = false;
        }
    }

    /// Build a SyntaxTable from a single SyntaxProfile.
    pub fn from_profile(p: &SyntaxProfile) -> Self {
        let mut t = Self::canonical();
        if !p.enabled {
            return t;
        }
        t.profile_name = p.name.clone();
        t.profile_description = p.description.clone();
        t.profile_author = p.author.clone();
        t.is_canonical = p.canonical;

        // Keywords: every alias in the list → canonical keyword.
        // First alias = preferred form (for `apply`).
        for (canonical, aliases) in &p.keywords {
            // The canonical itself also maps to itself.
            t.keywords.insert(canonical.clone(), canonical.clone());
            for alias in aliases {
                t.keywords.insert(alias.clone(), canonical.clone());
            }
            if let Some(first) = aliases.first() {
                t.preferred_keyword.insert(canonical.clone(), first.clone());
            }
        }

        // Operators: every alias → canonical operator name.
        // Then canonical operator name → operator string.
        for (canonical_name, aliases) in &p.operators {
            let op_str = canonical_operator_string(canonical_name).unwrap_or("");
            if op_str.is_empty() {
                continue; // unknown operator name — skip
            }
            t.operators.insert(op_str.into(), canonical_name.clone());
            t.operator_strings
                .insert(canonical_name.clone(), op_str.into());
            for alias in aliases {
                t.operators.insert(alias.clone(), canonical_name.clone());
            }
            if let Some(first) = aliases.first() {
                t.preferred_operator
                    .insert(canonical_name.clone(), first.clone());
            }
        }

        // Stdlib modules
        for (canonical, aliases) in &p.stdlib {
            t.stdlib.insert(canonical.clone(), canonical.clone());
            for alias in aliases {
                t.stdlib.insert(alias.clone(), canonical.clone());
            }
            if let Some(first) = aliases.first() {
                t.preferred_stdlib.insert(canonical.clone(), first.clone());
            }
        }

        // Language extensions (package-defined)
        for (canonical, aliases) in &p.language {
            t.language.insert(canonical.clone(), canonical.clone());
            for alias in aliases {
                t.language.insert(alias.clone(), canonical.clone());
            }
            if let Some(first) = aliases.first() {
                t.preferred_language
                    .insert(canonical.clone(), first.clone());
            }
        }

        t
    }

    /// Translate source code written in profile syntax → canonical Azro.
    pub fn to_canonical(&self, src: &str) -> String {
        translate_source(src, self, /*to_profile=*/ false)
    }

    /// Translate source code → the profile's preferred form.
    /// Used by the `apply` command which rewrites files in the profile's syntax.
    pub fn to_profile(&self, src: &str) -> String {
        translate_source(src, self, /*to_profile=*/ true)
    }

    /// Number of aliases registered (for `syntax info`).
    pub fn alias_count(&self) -> usize {
        self.keywords.len() + self.stdlib.len() + self.language.len()
    }

    /// Iterate over (canonical, aliases) for keywords.
    pub fn keyword_entries(&self) -> Vec<(String, String)> {
        let mut seen = std::collections::HashSet::new();
        let mut out = Vec::new();
        for (alias, canonical) in &self.keywords {
            if alias == canonical {
                continue;
            }
            let key = canonical.clone();
            if seen.insert(key.clone()) {
                let preferred = self
                    .preferred_keyword
                    .get(canonical)
                    .cloned()
                    .unwrap_or_else(|| canonical.clone());
                out.push((canonical.clone(), preferred));
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }

    pub fn stdlib_entries(&self) -> Vec<(String, String)> {
        let mut seen = std::collections::HashSet::new();
        let mut out = Vec::new();
        for (alias, canonical) in &self.stdlib {
            if alias == canonical {
                continue;
            }
            if seen.insert(canonical.clone()) {
                let preferred = self
                    .preferred_stdlib
                    .get(canonical)
                    .cloned()
                    .unwrap_or_else(|| canonical.clone());
                out.push((canonical.clone(), preferred));
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }
}

/// Map a canonical operator NAME (e.g. "assign") to the actual operator
/// string used by canonical Azro (e.g. "=").
fn canonical_operator_string(name: &str) -> Option<&'static str> {
    match name {
        "assign" => Some("="),
        "equal" => Some("=="),
        "not_equal" => Some("!="),
        "greater" => Some(">"),
        "less" => Some("<"),
        "greater_eq" => Some(">="),
        "less_eq" => Some("<="),
        "plus" => Some("+"),
        "minus" => Some("-"),
        "multiply" => Some("*"),
        "divide" => Some("/"),
        "floor_div" => Some("//"),
        "mod" => Some("%"),
        "power" => Some("**"),
        "plus_eq" => Some("+="),
        "minus_eq" => Some("-="),
        "mul_eq" => Some("*="),
        "div_eq" => Some("/="),
        "mod_eq" => Some("%="),
        "and" => Some("and"),
        "or" => Some("or"),
        "not" => Some("not"),
        "bit_and" => Some("&"),
        "bit_or" => Some("|"),
        "bit_xor" => Some("^"),
        "bit_not" => Some("~"),
        "shl" => Some("<<"),
        "shr" => Some(">>"),
        "arrow" => Some("->"),
        "fat_arrow" => Some("=>"),
        _ => None,
    }
}

// =========================================================================
// Translation engine
// =========================================================================
//
// Walks the source character-by-character, copying most things verbatim.
// When it encounters an identifier-shaped run of characters, it checks if
// that run is a known alias; if so, it emits the canonical form (or the
// preferred form, depending on `to_profile`).
//
// Things it explicitly DOES NOT translate:
//   - String literals ("..." and '...')
//   - Interpolated string bodies ($"...") — variables inside are kept as-is
//   - Comments (# ... until end of line)
//   - Identifiers that are not in the alias table (these are user-defined
//     variable / function / property names)

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}
fn is_ident_char(c: char) -> bool {
    // Accept alphanumeric, underscore, and Unicode combining marks
    // (Devanagari virama, Arabic diacritics, etc.) so that non-Latin
    // scripts like Hindi form complete identifier tokens.
    c.is_alphanumeric() || c == '_' || is_combining_mark(c)
}

/// Returns true if the character is a Unicode combining mark.
/// Mirrors the same check in azro-lexer so that the translator and the
/// lexer agree on what counts as an identifier character.
fn is_combining_mark(c: char) -> bool {
    let cp = c as u32;
    matches!(cp,
        0x0300..=0x036F |   // Combining Diacritical Marks
        0x0591..=0x05BD |   // Hebrew points
        0x05BF |
        0x05C1..=0x05C2 |
        0x05C4..=0x05C5 |
        0x05C7 |
        0x064B..=0x065F |   // Arabic diacritics
        0x0670 |
        0x06D6..=0x06DC |
        0x06DF..=0x06E4 |
        0x06E7..=0x06E8 |
        0x06EA..=0x06ED |
        0x0900..=0x097F |   // Devanagari (including virama 0x094D)
        0x0980..=0x09FF |   // Bengali
        0x0A00..=0x0A7F |   // Gurmukhi
        0x0A80..=0x0AFF |   // Gujarati
        0x0B00..=0x0B7F |   // Oriya
        0x0B80..=0x0BFF |   // Tamil
        0x0C00..=0x0C7F |   // Telugu
        0x0C80..=0x0CFF |   // Kannada
        0x0D00..=0x0D7F |   // Malayalam
        0x0E31 |
        0x0E34..=0x0E3A |   // Thai vowels
        0x0E47..=0x0E4E |
        0xFE00..=0xFE0F     // Variation selectors
    )
}

fn translate_source(src: &str, table: &SyntaxTable, to_profile: bool) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out: Vec<u8> = Vec::with_capacity(src.len());
    let push_s = |out: &mut Vec<u8>, s: &str| {
        out.extend_from_slice(s.as_bytes());
    };
    let mut i = 0usize;

    // Collect operator aliases sorted by length (descending) so that
    // longer operators are matched before shorter prefixes.
    // Each entry: (alias_string, target_string).
    let mut op_pairs: Vec<(String, String)> = Vec::new();
    for (alias, canonical_name) in &table.operators {
        let target = if to_profile {
            table
                .preferred_operator
                .get(canonical_name)
                .cloned()
                .unwrap_or_else(|| canonical_name.clone())
        } else {
            table
                .operator_strings
                .get(canonical_name)
                .cloned()
                .unwrap_or_else(|| canonical_name.clone())
        };
        // Skip if alias == target (no rewrite needed).
        if alias != &target {
            op_pairs.push((alias.clone(), target));
        }
    }
    // Also include canonical operator strings themselves when applying to
    // profile form, so that "=" becomes the preferred alias.
    if to_profile {
        for (canonical_name, preferred) in &table.preferred_operator {
            let canonical_str = canonical_operator_string(canonical_name).unwrap_or("");
            if !canonical_str.is_empty() && canonical_str != preferred {
                op_pairs.push((canonical_str.into(), preferred.clone()));
            }
        }
    }
    // Deduplicate and sort by length descending.
    op_pairs.sort_by_key(|b| std::cmp::Reverse(b.0.len()));
    op_pairs.dedup_by(|a, b| a.0 == b.0);

    while i < chars.len() {
        let c = chars[i];

        // ---- Comments: # ... until end of line ----
        if c == '#' {
            while i < chars.len() && chars[i] != '\n' {
                push_s(&mut out, &chars[i].to_string());
                i += 1;
            }
            continue;
        }

        // ---- Interpolated string: $"..." or $'...' ----
        // We do NOT translate inside the string body. Variable references
        // like $name and $obj.field are kept verbatim.
        if c == '$' && i + 1 < chars.len() && (chars[i + 1] == '"' || chars[i + 1] == '\'') {
            let quote = chars[i + 1];
            push_s(&mut out, "$");
            push_s(&mut out, &quote.to_string());
            i += 2;
            while i < chars.len() {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    push_s(&mut out, &chars[i].to_string());
                    push_s(&mut out, &chars[i + 1].to_string());
                    i += 2;
                    continue;
                }
                push_s(&mut out, &chars[i].to_string());
                if chars[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }

        // ---- String / char literal ----
        if c == '"' || c == '\'' {
            let quote = c;
            push_s(&mut out, &quote.to_string());
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    push_s(&mut out, &chars[i].to_string());
                    push_s(&mut out, &chars[i + 1].to_string());
                    i += 2;
                    continue;
                }
                push_s(&mut out, &chars[i].to_string());
                if chars[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }

        // ---- Identifier or keyword ----
        if is_ident_start(c) {
            let start = i;
            while i < chars.len() && is_ident_char(chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();

            // Look up in keyword aliases
            if let Some(canonical) = table.keywords.get(&word) {
                let target = if to_profile {
                    table
                        .preferred_keyword
                        .get(canonical)
                        .cloned()
                        .unwrap_or_else(|| canonical.clone())
                } else {
                    canonical.clone()
                };
                push_s(&mut out, &target);
                continue;
            }
            // Look up in stdlib aliases
            if let Some(canonical) = table.stdlib.get(&word) {
                let target = if to_profile {
                    table
                        .preferred_stdlib
                        .get(canonical)
                        .cloned()
                        .unwrap_or_else(|| canonical.clone())
                } else {
                    canonical.clone()
                };
                push_s(&mut out, &target);
                continue;
            }
            // Look up in language extension aliases
            if let Some(canonical) = table.language.get(&word) {
                let target = if to_profile {
                    table
                        .preferred_language
                        .get(canonical)
                        .cloned()
                        .unwrap_or_else(|| canonical.clone())
                } else {
                    canonical.clone()
                };
                push_s(&mut out, &target);
                continue;
            }
            // Regular identifier — keep verbatim
            push_s(&mut out, &word);
            continue;
        }

        // ---- Operators (multi-char first) ----
        if !op_pairs.is_empty() {
            let remaining: String = chars[i..].iter().collect();
            let mut matched = false;
            for (alias, target) in &op_pairs {
                if remaining.starts_with(alias) {
                    push_s(&mut out, target);
                    i += alias.chars().count();
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }
        }

        // ---- Any other character — copy verbatim ----
        push_s(&mut out, &c.to_string());
        i += 1;
    }

    // Convert Vec<u8> back to String (we only pushed valid UTF-8 from chars).
    String::from_utf8(out).unwrap_or_else(|_| src.to_string())
}

// =========================================================================
// syntax.toml parsing
// =========================================================================
//
// A minimal TOML parser sufficient for syntax profile files. Supports:
//   - top-level key = "value" and key = number and key = true/false
//   - [section] headers
//   - arrays of strings: key = ["a", "b", "c"] (single-line or multi-line)
//   - comments with #
//   - quoted strings with basic escapes

#[derive(Debug, Clone)]
enum TomlValue {
    Str(String),
    Int(i64),
    Bool(bool),
    Array(Vec<String>),
}

pub fn parse_syntax_toml(content: &str) -> Result<SyntaxProfile, String> {
    if content.len() as u64 > MAX_SYNTAX_PROFILE_BYTES {
        return Err(format!(
            "syntax profile exceeds the {}-byte limit",
            MAX_SYNTAX_PROFILE_BYTES
        ));
    }
    let mut profile = SyntaxProfile::empty();
    profile.version = 1;
    profile.enabled = true;

    let mut section = String::new();
    let mut pending_array: Option<(String, Vec<String>)> = None;

    for (line_no, raw_line) in content.lines().enumerate() {
        if raw_line.len() > 64 * 1024 {
            return Err(format!(
                "line {}: syntax profile line exceeds 64 KiB",
                line_no + 1
            ));
        }
        let line = strip_toml_comment(raw_line)
            .map_err(|message| format!("line {}: {}", line_no + 1, message))?
            .trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }

        // Section header
        if line.starts_with('[') && line.ends_with(']') {
            if pending_array.is_some() {
                return Err(format!(
                    "line {}: multiline array was not closed before the next section",
                    line_no + 1
                ));
            }
            section = line[1..line.len() - 1].trim().to_string();
            continue;
        }

        // If we're inside a multi-line array, collect items
        if let Some((ref mut key, ref mut vals)) = pending_array {
            if let Some(end) = find_unquoted_array_close(line) {
                let before = &line[..end];
                vals.extend(
                    split_array_items(before, MAX_SYNTAX_PROFILE_ITEMS - vals.len())
                        .map_err(|message| format!("line {}: {}", line_no + 1, message))?,
                );
                if line[end + 1..].trim().is_empty() {
                    let final_vals = std::mem::take(vals);
                    let key_name = std::mem::take(key);
                    if final_vals.len() > MAX_SYNTAX_PROFILE_ITEMS {
                        return Err(format!(
                            "line {}: syntax array exceeds the {}-item limit",
                            line_no + 1,
                            MAX_SYNTAX_PROFILE_ITEMS
                        ));
                    }
                    apply_array(&mut profile, &section, &key_name, final_vals, line_no)?;
                    pending_array = None;
                } else {
                    return Err(format!(
                        "line {}: unexpected text after multiline array closing bracket",
                        line_no + 1
                    ));
                }
            } else {
                vals.extend(
                    split_array_items(line, MAX_SYNTAX_PROFILE_ITEMS - vals.len())
                        .map_err(|message| format!("line {}: {}", line_no + 1, message))?,
                );
                if vals.len() > MAX_SYNTAX_PROFILE_ITEMS {
                    return Err(format!(
                        "line {}: syntax array exceeds the {}-item limit",
                        line_no + 1,
                        MAX_SYNTAX_PROFILE_ITEMS
                    ));
                }
            }
            continue;
        }

        // key = value
        if let Some(eq_pos) = line.find('=') {
            let key = line[..eq_pos].trim().to_string();
            let val_str = line[eq_pos + 1..].trim();

            let val = parse_toml_value(val_str, MAX_SYNTAX_PROFILE_ITEMS)
                .map_err(|message| format!("line {}: {}", line_no + 1, message))?
                .ok_or_else(|| format!("line {}: invalid value '{}'", line_no + 1, val_str))?;

            // If it's an array that didn't close on this line, set pending_array
            if let TomlValue::Array(items) = &val {
                if val_str.trim_start().starts_with('[') && !val_str.trim_end().ends_with(']') {
                    if items.len() > MAX_SYNTAX_PROFILE_ITEMS {
                        return Err(format!(
                            "line {}: syntax array exceeds the {}-item limit",
                            line_no + 1,
                            MAX_SYNTAX_PROFILE_ITEMS
                        ));
                    }
                    pending_array = Some((key.clone(), items.clone()));
                    continue;
                }
            }

            apply_value(&mut profile, &section, &key, val, line_no)?;
        } else {
            return Err(format!(
                "line {}: expected 'key = value', got '{}'",
                line_no + 1,
                line
            ));
        }
    }

    if pending_array.is_some() {
        return Err("unterminated multiline array in syntax profile".into());
    }

    Ok(profile)
}

fn strip_toml_comment(line: &str) -> Result<&str, String> {
    let mut quote = None;
    let mut escaped = false;
    for (index, character) in line.char_indices() {
        if let Some(active_quote) = quote {
            if active_quote == '"' {
                if escaped {
                    escaped = false;
                } else if character == '\\' {
                    escaped = true;
                } else if character == active_quote {
                    quote = None;
                }
            } else if character == active_quote {
                quote = None;
            }
            continue;
        }

        match character {
            '"' | '\'' => quote = Some(character),
            '#' => return Ok(&line[..index]),
            _ => {}
        }
    }

    if quote.is_some() {
        return Err("unterminated quoted string".into());
    }
    Ok(line)
}

fn find_unquoted_array_close(line: &str) -> Option<usize> {
    let mut quote = None;
    let mut escaped = false;
    for (index, character) in line.char_indices() {
        if let Some(active_quote) = quote {
            if active_quote == '"' {
                if escaped {
                    escaped = false;
                } else if character == '\\' {
                    escaped = true;
                } else if character == active_quote {
                    quote = None;
                }
            } else if character == active_quote {
                quote = None;
            }
            continue;
        }

        match character {
            '"' | '\'' => quote = Some(character),
            ']' => return Some(index),
            _ => {}
        }
    }
    None
}

fn push_array_item(items: &mut Vec<String>, part: &str, limit: usize) -> Result<(), String> {
    let value = part.trim();
    if value.is_empty() {
        return Ok(());
    }
    if items.len() >= limit {
        return Err(format!("syntax array exceeds the {}-item limit", limit));
    }

    let bytes = value.as_bytes();
    let item = if bytes.len() >= 2
        && ((bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"')
            || (bytes[0] == 0x27 && bytes[bytes.len() - 1] == 0x27))
    {
        if bytes[0] == b'"' {
            unescape_string(&value[1..value.len() - 1])
        } else {
            value[1..value.len() - 1].to_string()
        }
    } else if bytes.first() == Some(&b'"')
        || bytes.first() == Some(&0x27)
        || bytes.last() == Some(&b'"')
        || bytes.last() == Some(&0x27)
    {
        return Err("invalid quoted array item".into());
    } else {
        value.to_string()
    };
    items
        .try_reserve(1)
        .map_err(|_| "cannot allocate syntax array items".to_string())?;
    items.push(item);
    Ok(())
}

fn split_array_items(source: &str, limit: usize) -> Result<Vec<String>, String> {
    let mut items = Vec::new();
    let mut item_start = 0usize;
    let mut quote = None;
    let mut escaped = false;

    for (index, character) in source.char_indices() {
        if let Some(active_quote) = quote {
            if active_quote == '"' {
                if escaped {
                    escaped = false;
                } else if character == '\\' {
                    escaped = true;
                } else if character == active_quote {
                    quote = None;
                }
            } else if character == active_quote {
                quote = None;
            }
            continue;
        }

        match character {
            '"' | '\'' => quote = Some(character),
            ',' => {
                push_array_item(&mut items, &source[item_start..index], limit)?;
                item_start = index + character.len_utf8();
            }
            _ => {}
        }
    }

    if quote.is_some() {
        return Err("unterminated quoted string in syntax array".into());
    }
    push_array_item(&mut items, &source[item_start..], limit)?;
    Ok(items)
}

fn parse_toml_value(s: &str, array_limit: usize) -> Result<Option<TomlValue>, String> {
    let s = s.trim();
    if s.is_empty() {
        return Ok(None);
    }
    if s == "true" {
        return Ok(Some(TomlValue::Bool(true)));
    }
    if s == "false" {
        return Ok(Some(TomlValue::Bool(false)));
    }
    if let Ok(number) = s.parse::<i64>() {
        return Ok(Some(TomlValue::Int(number)));
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        return Ok(Some(TomlValue::Str(unescape_string(&s[1..s.len() - 1]))));
    }
    if s.as_bytes().first() == Some(&0x27) && s.as_bytes().last() == Some(&0x27) && s.len() >= 2 {
        return Ok(Some(TomlValue::Str(s[1..s.len() - 1].to_string())));
    }
    if s.starts_with('[') && s.ends_with(']') && s.len() >= 2 {
        let inner = &s[1..s.len() - 1];
        return Ok(Some(TomlValue::Array(split_array_items(
            inner,
            array_limit,
        )?)));
    }
    if let Some(inner) = s.strip_prefix('[') {
        return Ok(Some(TomlValue::Array(split_array_items(
            inner,
            array_limit,
        )?)));
    }
    Ok(None)
}

fn unescape_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(c) => out.push(c),
                None => break,
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn apply_value(
    profile: &mut SyntaxProfile,
    section: &str,
    key: &str,
    val: TomlValue,
    line_no: usize,
) -> Result<(), String> {
    match section {
        "" => {
            // Top-level keys
            match (key, val) {
                ("version", TomlValue::Int(n)) if (1..=u32::MAX as i64).contains(&n) => {
                    profile.version = u32::try_from(n)
                        .map_err(|_| format!("line {}: version is out of range", line_no + 1))?;
                }
                ("version", TomlValue::Int(_)) => {
                    return Err(format!(
                        "line {}: version must be a positive 32-bit integer",
                        line_no + 1
                    ));
                }
                ("enabled", TomlValue::Bool(b)) => profile.enabled = b,
                ("name", TomlValue::Str(s)) => profile.name = s,
                ("description", TomlValue::Str(s)) => profile.description = s,
                ("author", TomlValue::Str(s)) => profile.author = s,
                ("canonical", TomlValue::Bool(b)) => profile.canonical = b,
                _ => {
                    return Err(format!(
                        "line {}: unknown top-level key '{}'",
                        line_no + 1,
                        key
                    ))
                }
            }
        }
        _ => {
            // Section values can be a single string or an array of strings.
            match val {
                TomlValue::Str(s) => {
                    apply_array(profile, section, key, vec![s], line_no)?;
                }
                TomlValue::Array(items) => {
                    apply_array(profile, section, key, items, line_no)?;
                }
                _ => {
                    return Err(format!(
                        "line {}: value in [{}] must be a string or array of strings",
                        line_no + 1,
                        section
                    ))
                }
            }
        }
    }
    Ok(())
}

fn apply_array(
    profile: &mut SyntaxProfile,
    section: &str,
    key: &str,
    items: Vec<String>,
    line_no: usize,
) -> Result<(), String> {
    if items.len() > MAX_SYNTAX_PROFILE_ITEMS {
        return Err(format!(
            "line {}: syntax array exceeds the {}-item limit",
            line_no + 1,
            MAX_SYNTAX_PROFILE_ITEMS
        ));
    }
    match section {
        "keywords" => {
            profile.keywords.insert(key.into(), items);
        }
        "operators" => {
            profile.operators.insert(key.into(), items);
        }
        "stdlib" => {
            profile.stdlib.insert(key.into(), items);
        }
        "language" => {
            profile.language.insert(key.into(), items);
        }
        "" => {
            return Err(format!(
                "line {}: array values are not allowed at top level",
                line_no + 1
            ));
        }
        _ => {
            return Err(format!(
                "line {}: unknown section [{}]",
                line_no + 1,
                section
            ));
        }
    }
    Ok(())
}

// =========================================================================
// Validation
// =========================================================================

#[derive(Debug, Clone)]
pub struct ValidationError {
    pub message: String,
}

pub fn validate_profile(profile: &SyntaxProfile) -> Result<(), Vec<ValidationError>> {
    let mut errors = Vec::new();

    if profile.version != 1 {
        errors.push(ValidationError {
            message: format!(
                "unsupported syntax profile version {}; only version 1 is supported",
                profile.version
            ),
        });
    }

    // Check that keyword aliases reference canonical keywords
    for canonical in profile.keywords.keys() {
        if !CANONICAL_KEYWORDS.contains(&canonical.as_str()) {
            errors.push(ValidationError {
                message: format!(
                    "unknown keyword '{}': not a canonical Azro keyword",
                    canonical
                ),
            });
        }
    }

    // Check that operator names are canonical
    for canonical in profile.operators.keys() {
        if canonical_operator_string(canonical).is_none() {
            errors.push(ValidationError {
                message: format!(
                    "unknown operator '{}': not a canonical Azro operator",
                    canonical
                ),
            });
        }
    }

    // Check that stdlib names are canonical
    for canonical in profile.stdlib.keys() {
        if !CANONICAL_STDLIB.contains(&canonical.as_str()) {
            errors.push(ValidationError {
                message: format!(
                    "unknown stdlib module '{}': not a canonical Azro module",
                    canonical
                ),
            });
        }
    }

    // Check for duplicate aliases within a single keyword
    for (canonical, aliases) in &profile.keywords {
        let mut seen = std::collections::HashSet::new();
        for a in aliases {
            if !seen.insert(a.clone()) {
                errors.push(ValidationError {
                    message: format!("duplicate alias '{}' for keyword '{}'", a, canonical),
                });
            }
        }
    }

    // Check that one alias doesn't map to multiple keywords
    let mut alias_to_keyword: HashMap<String, String> = HashMap::new();
    for (canonical, aliases) in &profile.keywords {
        for a in aliases {
            if let Some(existing) = alias_to_keyword.get(a) {
                errors.push(ValidationError {
                    message: format!(
                        "alias '{}' maps to both '{}' and '{}'",
                        a, existing, canonical
                    ),
                });
            } else {
                alias_to_keyword.insert(a.clone(), canonical.clone());
            }
        }
    }

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

// =========================================================================
// Discovery — find a syntax.toml file in a project directory
// =========================================================================

/// Search a directory for syntax profile files.
///
/// Rules:
///   - No file found → return Ok(None)  (use canonical Azro)
///   - Exactly one file found → return Ok(Some(path))
///   - More than one file found → return Err (ambiguous)
///
/// Recognized filenames:
///   - syntax.toml
///   - *.syntax.toml  (e.g. arabic.syntax.toml, python.syntax.toml)
pub fn discover(dir: &Path) -> Result<Option<PathBuf>, String> {
    let mut found: Vec<PathBuf> = Vec::new();

    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return Ok(None),
    };

    for entry in entries {
        let entry = entry.map_err(|error| {
            format!(
                "cannot inspect syntax profile directory {}: {}",
                dir.display(),
                error
            )
        })?;
        let file_type = entry.file_type().map_err(|error| {
            format!(
                "cannot inspect syntax profile entry {}: {}",
                entry.path().display(),
                error
            )
        })?;
        if file_type.is_symlink() || !file_type.is_file() {
            continue;
        }
        let path = entry.path();
        let name = match path.file_name().and_then(|n| n.to_str()) {
            Some(n) => n,
            None => continue,
        };
        if name == "syntax.toml" || name.ends_with(".syntax.toml") {
            found.push(path);
        }
    }

    if found.is_empty() {
        Ok(None)
    } else if found.len() == 1 {
        Ok(found.pop())
    } else {
        let names: Vec<String> = found
            .iter()
            .filter_map(|path| {
                path.file_name()
                    .map(|name| name.to_string_lossy().to_string())
            })
            .collect();
        Err(format!(
            "multiple syntax profiles found ({}): {} — keep only one",
            found.len(),
            names.join(", ")
        ))
    }
}

/// Load a syntax profile from a file path.
pub fn load_profile(path: &Path) -> Result<SyntaxProfile, String> {
    let metadata = fs::symlink_metadata(path)
        .map_err(|error| format!("cannot inspect '{}': {}", path.display(), error))?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_file() {
        return Err(format!(
            "syntax profile must be a regular file, not a symlink: {}",
            path.display()
        ));
    }
    if metadata.len() > MAX_SYNTAX_PROFILE_BYTES {
        return Err(format!(
            "syntax profile exceeds the {}-byte limit: {}",
            MAX_SYNTAX_PROFILE_BYTES,
            path.display()
        ));
    }
    let file = fs::File::open(path)
        .map_err(|error| format!("cannot open '{}': {}", path.display(), error))?;
    let mut content = String::new();
    file.take(MAX_SYNTAX_PROFILE_BYTES + 1)
        .read_to_string(&mut content)
        .map_err(|error| format!("cannot read '{}': {}", path.display(), error))?;
    if content.len() as u64 > MAX_SYNTAX_PROFILE_BYTES {
        return Err(format!(
            "syntax profile exceeds the {}-byte limit: {}",
            MAX_SYNTAX_PROFILE_BYTES,
            path.display()
        ));
    }
    parse_syntax_toml(&content)
}

/// Discover and load a syntax profile from a directory.
/// Returns the canonical profile if no profile file is found.
pub fn load_for_dir(dir: &Path) -> Result<SyntaxTable, String> {
    match discover(dir)? {
        None => Ok(SyntaxTable::canonical()),
        Some(path) => {
            let profile = load_profile(&path)?;
            if !profile.enabled {
                return Ok(SyntaxTable::canonical());
            }
            if let Err(errs) = validate_profile(&profile) {
                let msgs: Vec<String> = errs.iter().map(|e| e.message.clone()).collect();
                return Err(format!(
                    "invalid syntax profile '{}': {}",
                    path.display(),
                    msgs.join("; ")
                ));
            }
            Ok(SyntaxTable::from_profile(&profile))
        }
    }
}

// =========================================================================
// Default profile templates (for `azro syntax init`)
// =========================================================================

pub const PYTHON_PROFILE_TEMPLATE: &str = r#"# Azro Syntax Profile — Python-style
# Generated by `azro syntax init`
# Documentation: https://github.com/AbedRafik/azro-lang

version = 1
enabled = true
name = "Python-style"
description = "Python-like syntax profile for Azro"
author = "Abed Rafik"
canonical = false

[keywords]
fn = ["def"]
let = ["var"]

[stdlib]
math = ["math"]
string = ["str"]
"#;

pub const HINDI_PROFILE_TEMPLATE: &str = r#"# Azro Syntax Profile — Hindi (Devanagari)
# Generated by `azro syntax init`
# Documentation: https://github.com/AbedRafik/azro-lang

version = 1
enabled = true
name = "Hindi"
description = "Hindi (Devanagari) syntax profile for Azro"
author = "Abed Rafik"
canonical = false

[keywords]
print = ["बोलो", "छापो"]
fn = ["फलन"]
let = ["रखो"]
return = ["वापस"]
import = ["आयात"]
if = ["यदि"]
elif = ["अथवा_यदि"]
else = ["अन्यथा"]
while = ["जबतक"]
for = ["के_लिए"]
in = ["में"]
break = ["रुको"]
continue = ["जारी"]
true = ["सत्य"]
false = ["असत्य"]
null = ["कुछ_नहीं"]
and = ["और"]
or = ["या"]
not = ["नहीं"]

[stdlib]
math = ["गणित"]
string = ["स्ट्रिंग"]
list = ["सूची"]
json = ["जेसन"]
time = ["समय"]
"#;

pub const BLANK_PROFILE_TEMPLATE: &str = r#"# Azro Syntax Profile
# Generated by `azro syntax init`
# Documentation: https://github.com/AbedRafik/azro-lang

version = 1
enabled = true
name = "Custom"
description = "Custom syntax profile"
author = ""
canonical = false

# Uncomment and edit the sections below to define your own aliases.
# The first value in each list is the "preferred form" used by `azro syntax apply`.

# [keywords]
# print = ["say", "echo"]
# fn = ["func", "function"]
# let = ["var"]
# if = ["when"]
# else = ["otherwise"]

# [operators]
# assign = ["="]
# equal = ["=="]

# [stdlib]
# math = ["mathematics"]
# json = ["json"]
"#;

// =========================================================================
// Tests
// =========================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn test_profile() -> SyntaxProfile {
        let toml = r#"
version = 1
enabled = true
name = "Test"
description = "Test profile"
author = "tester"
canonical = false

[keywords]
print = ["say", "echo"]
fn = ["func"]
let = ["var"]
if = ["when"]
else = ["otherwise"]
while = ["loop"]
true = ["yes"]
false = ["no"]
"#;
        parse_syntax_toml(toml).unwrap()
    }

    #[test]
    fn test_canonical_no_translation() {
        let t = SyntaxTable::canonical();
        let src = "print(\"hello\")\nlet x = 42\n";
        assert_eq!(t.to_canonical(src), src);
        assert_eq!(t.to_profile(src), src);
    }

    #[test]
    fn test_translate_keywords() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        let src = "say(\"hi\")\nvar x = 1\nwhen x > 0:\n    say(\"big\")\notherwise:\n    say(\"small\")\n";
        let canon = t.to_canonical(src);
        assert!(canon.contains("print(\"hi\")"));
        assert!(canon.contains("let x = 1"));
        assert!(canon.contains("if x > 0:"));
        assert!(canon.contains("else:"));
        assert!(!canon.contains("say"));
    }

    #[test]
    fn test_apply_to_profile_form() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        let src = "print(\"hi\")\nlet x = 1\n";
        let applied = t.to_profile(src);
        assert!(applied.contains("say(\"hi\")"));
        assert!(applied.contains("var x = 1"));
        assert!(!applied.contains("print"));
        assert!(!applied.contains("let x"));
    }

    #[test]
    fn test_strings_are_not_translated() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        // The word "print" inside a string must NOT be translated.
        let src = "say(\"this is print inside string\")\n";
        let canon = t.to_canonical(src);
        assert!(canon.contains("print(\"this is print inside string\")"));
    }

    #[test]
    fn test_comments_are_not_translated() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        // The word "print" inside a comment must NOT be translated.
        let src = "# this is a print comment\nsay(\"hi\")\n";
        let canon = t.to_canonical(src);
        assert!(canon.starts_with("# this is a print comment"));
    }

    #[test]
    fn test_identifiers_are_not_translated() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        // Variable name "print_x" should NOT be translated (it's an identifier,
        // not the keyword "print").
        let src = "var print_count = 5\nsay(print_count)\n";
        let canon = t.to_canonical(src);
        assert!(canon.contains("let print_count = 5"));
        assert!(canon.contains("print(print_count)"));
    }

    #[test]
    fn test_interp_string_body_preserved() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        let src = "var x = 5\nsay($\"value is $x\")\n";
        let canon = t.to_canonical(src);
        // The $x inside the interpolated string should be preserved.
        assert!(canon.contains("let x = 5"));
        assert!(canon.contains("print($\"value is $x\")"));
    }

    #[test]
    fn test_validate_unknown_keyword() {
        let mut p = SyntaxProfile::empty();
        p.keywords.insert("nonexistent".into(), vec!["foo".into()]);
        let result = validate_profile(&p);
        assert!(result.is_err());
        let errs = result.unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("unknown keyword")));
    }

    #[test]
    fn test_validate_duplicate_alias() {
        let mut p = SyntaxProfile::empty();
        p.keywords
            .insert("print".into(), vec!["say".into(), "say".into()]);
        let result = validate_profile(&p);
        assert!(result.is_err());
        let errs = result.unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("duplicate alias")));
    }

    #[test]
    fn test_validate_alias_maps_to_multiple_keywords() {
        let mut p = SyntaxProfile::empty();
        p.keywords.insert("print".into(), vec!["foo".into()]);
        p.keywords.insert("fn".into(), vec!["foo".into()]);
        let result = validate_profile(&p);
        assert!(result.is_err());
        let errs = result.unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("maps to both")));
    }

    #[test]
    fn test_validate_valid_profile() {
        let p = test_profile();
        assert!(validate_profile(&p).is_ok());
    }

    #[test]
    fn test_merge_overrides() {
        let mut base = SyntaxTable::canonical();
        let p1 = {
            let mut p = SyntaxProfile::empty();
            p.keywords.insert("print".into(), vec!["say".into()]);
            p
        };
        let t1 = SyntaxTable::from_profile(&p1);
        base.merge(&t1);
        assert_eq!(base.keywords.get("say"), Some(&"print".to_string()));
    }

    #[test]
    fn test_parse_toml_with_arrays() {
        let toml = r#"
[keywords]
print = ["say", "echo"]
fn = ["func"]
"#;
        let p = parse_syntax_toml(toml).unwrap();
        assert_eq!(p.keywords.get("print").unwrap().len(), 2);
        assert_eq!(p.keywords.get("print").unwrap()[0], "say");
        assert_eq!(p.keywords.get("fn").unwrap()[0], "func");
    }

    #[test]
    fn test_parse_toml_single_string_value() {
        let toml = r#"
[keywords]
print = "say"
"#;
        let p = parse_syntax_toml(toml).unwrap();
        assert_eq!(p.keywords.get("print").unwrap().len(), 1);
        assert_eq!(p.keywords.get("print").unwrap()[0], "say");
    }

    #[test]
    fn test_parse_toml_multiline_array() {
        let toml = r#"
[keywords]
print = [
    "say",
    "echo",
    "shout"
]
"#;
        let p = parse_syntax_toml(toml).unwrap();
        assert_eq!(p.keywords.get("print").unwrap().len(), 3);
        assert_eq!(p.keywords.get("print").unwrap()[2], "shout");
    }

    #[test]
    fn test_discover_no_profile() {
        let tmp = std::env::temp_dir().join(format!("azro_test_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);
        // Make sure no syntax.toml exists
        let _ = std::fs::remove_file(tmp.join("syntax.toml"));
        let _ = std::fs::remove_file(tmp.join("custom.syntax.toml"));
        let result = discover(&tmp).unwrap();
        assert!(result.is_none());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_discover_single_profile() {
        let tmp = std::env::temp_dir().join(format!("azro_test2_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);
        std::fs::write(
            tmp.join("syntax.toml"),
            "version = 1\nenabled = true\nname = \"T\"\n",
        )
        .unwrap();
        let result = discover(&tmp).unwrap();
        assert!(result.is_some());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_discover_multiple_profiles_errors() {
        let tmp = std::env::temp_dir().join(format!("azro_test3_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);
        std::fs::write(tmp.join("syntax.toml"), "version = 1\n").unwrap();
        std::fs::write(tmp.join("custom.syntax.toml"), "version = 1\n").unwrap();
        let result = discover(&tmp);
        assert!(result.is_err());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_round_trip() {
        let p = test_profile();
        let t = SyntaxTable::from_profile(&p);
        let original = "print(\"hi\")\nlet x = 1\nif x > 0:\n    print(\"big\")\n";
        // canonical -> profile -> canonical
        let profiled = t.to_profile(original);
        let back = t.to_canonical(&profiled);
        assert_eq!(original, back);
    }
}

#[cfg(test)]
mod input_hardening_regression_tests {
    use super::{load_profile, parse_syntax_toml, validate_profile};
    use std::fs;

    #[test]
    fn rejects_non_positive_and_overflowing_profile_versions() {
        for content in ["version = 0", "version = -1", "version = 4294967296"] {
            assert!(parse_syntax_toml(content).is_err(), "{content}");
        }
    }

    #[test]
    fn preserves_commas_and_closing_brackets_inside_quoted_array_items() {
        let profile = parse_syntax_toml(
            "[keywords] # section comment\nname = [\"hello, world\", \"value]\"] # trailing comment\n",
        )
        .unwrap();
        assert_eq!(
            profile.keywords.get("name").unwrap(),
            &vec!["hello, world".to_string(), "value]".to_string()]
        );
    }

    #[test]
    fn parses_multiline_arrays_with_comments_and_quoted_commas() {
        let profile = parse_syntax_toml(
            "[keywords]\nname = [\n  \"hello, world\", # item comment\n  \"value]\"\n] # close comment\n",
        )
        .unwrap();
        assert_eq!(
            profile.keywords.get("name").unwrap(),
            &vec!["hello, world".to_string(), "value]".to_string()]
        );
    }

    #[test]
    fn rejects_unterminated_quotes_inside_arrays() {
        assert!(parse_syntax_toml("[keywords]\nname = [\"broken, value]\n").is_err());
    }

    #[test]
    fn rejects_unterminated_multiline_arrays() {
        assert!(parse_syntax_toml("[keywords]\nfn = [\"func\",\n").is_err());
        assert!(parse_syntax_toml("[keywords]\nfn = [\"func\",\n[operators]\n").is_err());
    }

    #[test]
    fn rejects_profile_files_that_are_symlinks() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let root =
                std::env::temp_dir().join(format!("azro-syntax-symlink-{}", std::process::id()));
            let _ = fs::remove_dir_all(&root);
            fs::create_dir_all(&root).unwrap();
            let target = root.join("target.toml");
            let link = root.join("syntax.toml");
            fs::write(&target, "version = 1\n").unwrap();
            symlink(&target, &link).unwrap();
            assert!(load_profile(&link).is_err());
            fs::remove_dir_all(&root).unwrap();
        }
    }

    #[test]
    fn validates_profile_version_when_constructed_programmatically() {
        let mut profile = parse_syntax_toml("version = 1").unwrap();
        profile.version = 0;
        assert!(validate_profile(&profile).is_err());
    }
}
