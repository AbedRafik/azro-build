//! The theorem corpus of the `Full` edition (item 7 of the brief).
//!
//! A corpus is a local directory of entries. An entry is one text file with
//! the extension `.azrothm`:
//!
//! ```text
//! azro-corpus-entry/1
//! name: le_trans
//! kernel: 0.1.0
//! revision: <the revision of the corpus>
//! licence: <the licence of the entry>
//! provenance: <where the entry comes from>
//! vars: 3
//! hyp: (le v0 v1)
//! hyp: (le v1 v2)
//! statement: (le v0 v2)
//! proof: <the bytes of the proof term, in hexadecimal>
//! digest: <the SHA-256 of every line above>
//! ```
//!
//! The variables of the statement and of the hypotheses are `v0`, `v1` and
//! so on; the hypotheses are at the levels that follow the variables.
//! [`Corpus::open`] validates every entry when it opens the directory: the
//! format (a file of another system is foreign), the digest (an entry
//! whose content does not match its digest is forged), the version of the
//! kernel (another version is stale), the syntax (malformed) and the proof
//! term itself, checked by the kernel against the statement in the context
//! of the entry (a proof that the kernel refuses is forged). The entries
//! that pass are offered to a goal before the synthesis
//! ([`crate::synth::Prover`]); every entry that a goal uses is checked
//! again by the kernel at that moment.
//!
//! The corpus derived from the port of Mathlib used by Rattle is not built
//! by this crate: only this format, its validation and the fallback are.

use crate::sha256::sha256;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use azro_verify_kernel::{
    Context, Decl, Expr, KERNEL_VERSION, Kernel, Level, OwnState, Prop, Reason, Term, Type,
    Verdict, hex,
};

/// The first line of every entry, with the version of the format.
pub const FORMAT: &str = "azro-corpus-entry/1";
/// The extension of an entry.
pub const EXTENSION: &str = "azrothm";

/// A theorem of a corpus, validated by the kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Theorem {
    /// The name of the theorem.
    pub name: String,
    /// The number of integer variables of the statement, `v0` to `v{n-1}`.
    pub vars: u32,
    /// The hypotheses, at the levels `vars`, `vars + 1` and so on.
    pub hyps: Vec<Prop>,
    /// The statement.
    pub statement: Prop,
    /// The proof term, as the kernel accepted it.
    pub term: Term,
}

/// Why an entry is rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rejection {
    /// The file is not an entry of the format.
    Foreign(String),
    /// The entry cannot be read as the format defines it.
    Malformed(String),
    /// The entry was written for another version of the kernel.
    Stale(String),
    /// The content does not match its digest, or the kernel refuses its proof.
    Forged(String),
    /// The kernel could not decide whether the proof proves the statement.
    Undecided(String),
}

impl Rejection {
    /// The rejection in plain words.
    pub fn describe(&self) -> String {
        match self {
            Rejection::Foreign(why) => format!("foreign: {why}"),
            Rejection::Malformed(why) => format!("malformed: {why}"),
            Rejection::Stale(why) => format!("stale: {why}"),
            Rejection::Forged(why) => format!("forged: {why}"),
            Rejection::Undecided(why) => format!("undecided: {why}"),
        }
    }
}

/// An entry of a directory that the corpus does not offer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rejected {
    /// The path of the file.
    pub file: String,
    /// The name of the entry, when it could be read.
    pub name: Option<String>,
    /// Why it is rejected.
    pub rejection: Rejection,
}

/// The validated entries of a directory, and the entries rejected at the
/// opening.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Corpus {
    /// The directory.
    pub directory: PathBuf,
    /// The theorems that the kernel accepted, by alphabetical order of file.
    pub theorems: Vec<Theorem>,
    /// The entries rejected, with the reason.
    pub rejected: Vec<Rejected>,
}

impl Corpus {
    /// Opens a directory and validates every entry with the kernel. A
    /// directory that cannot be read is an empty corpus with one rejected
    /// entry: the caller falls back to the synthesis.
    pub fn open(dir: &Path) -> Corpus {
        let mut corpus = Corpus {
            directory: dir.to_owned(),
            theorems: Vec::new(),
            rejected: Vec::new(),
        };
        let entries = match fs::read_dir(dir) {
            Ok(entries) => entries,
            Err(e) => {
                corpus.rejected.push(Rejected {
                    file: dir.display().to_string(),
                    name: None,
                    rejection: Rejection::Malformed(format!("the directory cannot be read: {e}")),
                });
                return corpus;
            }
        };
        let mut paths: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == EXTENSION))
            .collect();
        paths.sort();
        for path in paths {
            let text = match fs::read_to_string(&path) {
                Ok(text) => text,
                Err(e) => {
                    corpus.rejected.push(Rejected {
                        file: path.display().to_string(),
                        name: None,
                        rejection: Rejection::Malformed(format!("the file cannot be read: {e}")),
                    });
                    continue;
                }
            };
            match validate(&text) {
                Ok(theorem) => corpus.theorems.push(theorem),
                Err((name, rejection)) => corpus.rejected.push(Rejected {
                    file: path.display().to_string(),
                    name,
                    rejection,
                }),
            }
        }
        corpus
    }

    /// Whether the corpus offers no theorem.
    pub fn is_empty(&self) -> bool {
        self.theorems.is_empty()
    }

    /// The names of the theorems.
    pub fn names(&self) -> Vec<&str> {
        self.theorems.iter().map(|t| t.name.as_str()).collect()
    }
}

/// An entry before it is written: a producer of a corpus builds it and
/// writes it with [`EntryDraft::write`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryDraft {
    /// The name of the theorem.
    pub name: String,
    /// The version of the kernel the entry is written for.
    pub kernel: String,
    /// The revision of the corpus.
    pub revision: String,
    /// The licence of the entry.
    pub licence: String,
    /// Where the entry comes from.
    pub provenance: String,
    /// The number of integer variables.
    pub vars: u32,
    /// The hypotheses.
    pub hyps: Vec<Prop>,
    /// The statement.
    pub statement: Prop,
    /// The proof term.
    pub term: Term,
}

impl EntryDraft {
    /// A draft written for the version of the kernel of this crate.
    pub fn new(name: &str, vars: u32, hyps: Vec<Prop>, statement: Prop, term: Term) -> Self {
        EntryDraft {
            name: name.to_owned(),
            kernel: KERNEL_VERSION.to_owned(),
            revision: "local".to_owned(),
            licence: "Apache-2.0".to_owned(),
            provenance: "written by a producer of azro-analysis".to_owned(),
            vars,
            hyps,
            statement,
            term,
        }
    }

    /// The text of the entry, with its digest.
    pub fn text(&self) -> String {
        let mut body = format!("{FORMAT}\n");
        let _ = writeln!(body, "name: {}", self.name);
        let _ = writeln!(body, "kernel: {}", self.kernel);
        let _ = writeln!(body, "revision: {}", self.revision);
        let _ = writeln!(body, "licence: {}", self.licence);
        let _ = writeln!(body, "provenance: {}", self.provenance);
        let _ = writeln!(body, "vars: {}", self.vars);
        for hyp in &self.hyps {
            let _ = writeln!(body, "hyp: {}", show_prop(hyp));
        }
        let _ = writeln!(body, "statement: {}", show_prop(&self.statement));
        let bytes = Kernel::encode(&self.term);
        let _ = writeln!(body, "proof: {}", hex_bytes(&bytes));
        format!("{}digest: {}\n", body, digest_of(&body))
    }

    /// Writes the entry as `name.azrothm` in the directory and returns its
    /// path.
    pub fn write(&self, dir: &Path) -> std::io::Result<PathBuf> {
        fs::create_dir_all(dir)?;
        let path = dir.join(format!("{}.{}", self.name, EXTENSION));
        fs::write(&path, self.text())?;
        Ok(path)
    }
}

/// The digest of every line before the `digest:` line of an entry.
pub fn digest_of(body: &str) -> String {
    hex(&sha256(body.as_bytes()))
}

/// Validates the text of an entry.
fn validate(text: &str) -> Result<Theorem, (Option<String>, Rejection)> {
    let mut lines = text.lines();
    let Some(first) = lines.next() else {
        return Err((None, Rejection::Foreign("an empty file".to_owned())));
    };
    if first.trim() != FORMAT {
        return Err((
            None,
            Rejection::Foreign(format!(
                "the first line is not `{FORMAT}`: the file is not an entry of the corpus format"
            )),
        ));
    }
    let mut fields: Vec<(String, String)> = Vec::new();
    let mut digest_line: Option<(usize, String)> = None;
    let mut offset = first.len() + 1;
    for line in lines {
        let Some((key, value)) = line.split_once(':') else {
            return Err((
                None,
                Rejection::Malformed(format!("a line without a field: {line}")),
            ));
        };
        let key = key.trim().to_owned();
        let value = value.trim().to_owned();
        if key == "digest" {
            digest_line = Some((offset, value));
            break;
        }
        fields.push((key, value));
        offset += line.len() + 1;
    }
    let name = fields
        .iter()
        .find(|(k, _)| k == "name")
        .map(|(_, v)| v.clone());
    let malformed = |why: String| (name.clone(), Rejection::Malformed(why));
    let Some((body_len, digest)) = digest_line else {
        return Err(malformed("no digest line".to_owned()));
    };
    if digest_of(&text[..body_len]) != digest.to_ascii_lowercase() {
        return Err((
            name,
            Rejection::Forged("the digest does not match the content of the entry".to_owned()),
        ));
    }
    let field = |key: &str| {
        fields
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.clone())
    };
    let Some(kernel) = field("kernel") else {
        return Err(malformed("no kernel line".to_owned()));
    };
    if kernel != KERNEL_VERSION {
        return Err((
            name,
            Rejection::Stale(format!(
                "written for kernel {kernel}, this kernel is {KERNEL_VERSION}"
            )),
        ));
    }
    let Some(name) = name.clone().filter(|n| !n.is_empty()) else {
        return Err(malformed("no name".to_owned()));
    };
    let vars: u32 = match field("vars").and_then(|v| v.parse().ok()) {
        Some(v) => v,
        None => return Err(malformed("no number of variables".to_owned())),
    };
    let mut hyps = Vec::new();
    for (k, v) in &fields {
        if k == "hyp" {
            match parse_prop(v) {
                Ok(p) => hyps.push(p),
                Err(e) => return Err(malformed(format!("a hypothesis cannot be read: {e}"))),
            }
        }
    }
    let statement = match field("statement").and_then(|v| parse_prop(&v).ok()) {
        Some(p) => p,
        None => return Err(malformed("the statement cannot be read".to_owned())),
    };
    let bytes = match field("proof").and_then(|v| decode_hex(&v)) {
        Some(b) => b,
        None => return Err(malformed("the proof is not a sequence of bytes".to_owned())),
    };
    let kernel = Kernel::new();
    let term = match kernel.decode(&bytes) {
        Ok(t) => t,
        Err(e) => {
            return Err(malformed(format!(
                "the proof is not a proof term of the format: {e:?}"
            )));
        }
    };
    let mut ctx = Context::new();
    for _ in 0..vars {
        ctx.var(Type::Int);
    }
    for hyp in &hyps {
        ctx.hyp(hyp.clone());
    }
    let report = kernel.check(&statement, &ctx, azro_verify_kernel::Evidence::Term(&term));
    match report.verdict {
        Verdict::Pass => Ok(Theorem {
            name,
            vars,
            hyps,
            statement,
            term,
        }),
        Verdict::Fail
            if matches!(
                report.reason,
                Reason::IllFormedGoal | Reason::IllFormedContext
            ) =>
        {
            Err(malformed(format!(
                "the statement or a hypothesis is not well-formed: {:?}",
                report.reason
            )))
        }
        Verdict::Fail => Err((
            Some(name),
            Rejection::Forged(format!("the kernel refused the proof: {:?}", report.reason)),
        )),
        Verdict::Inconclusive => Err((
            Some(name),
            Rejection::Undecided(format!("the kernel could not decide: {:?}", report.reason)),
        )),
    }
}

fn decode_hex(text: &str) -> Option<Vec<u8>> {
    let text: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if !text.len().is_multiple_of(2) {
        return None;
    }
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok())
        .collect()
}

/// Prints a proposition in the format of the entries.
pub fn show_prop(p: &Prop) -> String {
    match p {
        Prop::True => "true".to_owned(),
        Prop::False => "false".to_owned(),
        Prop::Eq(a, b) => format!("(eq {} {})", show_expr(a), show_expr(b)),
        Prop::Le(a, b) => format!("(le {} {})", show_expr(a), show_expr(b)),
        Prop::Lt(a, b) => format!("(lt {} {})", show_expr(a), show_expr(b)),
        Prop::And(a, b) => format!("(and {} {})", show_prop(a), show_prop(b)),
        Prop::Implies(a, b) => format!("(implies {} {})", show_prop(a), show_prop(b)),
        Prop::Own(OwnState::Init, l) => format!("(own init {l})"),
        Prop::Own(OwnState::Uninit, l) => format!("(own uninit {l})"),
    }
}

/// Prints an expression in the format of the entries.
pub fn show_expr(e: &Expr) -> String {
    match e {
        Expr::Int(v) => v.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Var(l) => format!("v{l}"),
        Expr::Neg(a) => format!("(neg {})", show_expr(a)),
        Expr::Add(a, b) => format!("(+ {} {})", show_expr(a), show_expr(b)),
        Expr::Sub(a, b) => format!("(- {} {})", show_expr(a), show_expr(b)),
        Expr::Mul(a, b) => format!("(* {} {})", show_expr(a), show_expr(b)),
        Expr::Not(a) => format!("(not {})", show_expr(a)),
        Expr::And(a, b) => format!("(&& {} {})", show_expr(a), show_expr(b)),
        Expr::Or(a, b) => format!("(|| {} {})", show_expr(a), show_expr(b)),
    }
}

/// Reads a proposition of the format of the entries.
pub fn parse_prop(text: &str) -> Result<Prop, String> {
    let mut tokens = Vec::new();
    let mut atom = String::new();
    for c in text.chars() {
        if c == '(' || c == ')' {
            if !atom.is_empty() {
                tokens.push(std::mem::take(&mut atom));
            }
            tokens.push(c.to_string());
        } else if c.is_whitespace() {
            if !atom.is_empty() {
                tokens.push(std::mem::take(&mut atom));
            }
        } else {
            atom.push(c);
        }
    }
    if !atom.is_empty() {
        tokens.push(atom);
    }
    let mut parser = Parser { tokens, pos: 0 };
    let prop = parser.prop()?;
    match parser.next() {
        None => Ok(prop),
        Some(extra) => Err(format!("unexpected `{extra}` after the proposition")),
    }
}

struct Parser {
    tokens: Vec<String>,
    pos: usize,
}

impl Parser {
    fn next(&mut self) -> Option<String> {
        let t = self.tokens.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        match self.next() {
            Some(t) if t == token => Ok(()),
            other => Err(format!("expected `{token}`, found {other:?}")),
        }
    }

    fn prop(&mut self) -> Result<Prop, String> {
        let Some(tok) = self.next() else {
            return Err("a proposition is missing".to_owned());
        };
        match tok.as_str() {
            "true" => return Ok(Prop::True),
            "false" => return Ok(Prop::False),
            "(" => (),
            other => return Err(format!("unexpected `{other}`")),
        }
        let head = self.next().ok_or("a proposition is missing")?;
        let prop = match head.as_str() {
            "eq" | "le" | "lt" => {
                let a = self.expr()?;
                let b = self.expr()?;
                match head.as_str() {
                    "eq" => Prop::Eq(Box::new(a), Box::new(b)),
                    "le" => Prop::Le(Box::new(a), Box::new(b)),
                    _ => Prop::Lt(Box::new(a), Box::new(b)),
                }
            }
            "and" | "implies" => {
                let a = self.prop()?;
                let b = self.prop()?;
                if head == "and" {
                    Prop::And(Box::new(a), Box::new(b))
                } else {
                    Prop::Implies(Box::new(a), Box::new(b))
                }
            }
            "own" => {
                let state = self.next().ok_or("the state of the place is missing")?;
                let level: Level = self
                    .next()
                    .and_then(|t| t.parse().ok())
                    .ok_or("the level of the place is missing")?;
                let state = match state.as_str() {
                    "init" => OwnState::Init,
                    "uninit" => OwnState::Uninit,
                    other => return Err(format!("unknown state `{other}`")),
                };
                Prop::Own(state, level)
            }
            other => return Err(format!("unknown proposition `{other}`")),
        };
        self.expect(")")?;
        Ok(prop)
    }

    fn expr(&mut self) -> Result<Expr, String> {
        let tok = self.next().ok_or("an expression is missing")?;
        if tok != "(" {
            return atom_expr(&tok);
        }
        let head = self.next().ok_or("an operator is missing")?;
        let expr = match head.as_str() {
            "neg" | "not" => {
                let a = self.expr()?;
                if head == "neg" {
                    Expr::Neg(Box::new(a))
                } else {
                    Expr::Not(Box::new(a))
                }
            }
            "+" | "-" | "*" | "&&" | "||" => {
                let a = self.expr()?;
                let b = self.expr()?;
                match head.as_str() {
                    "+" => Expr::Add(Box::new(a), Box::new(b)),
                    "-" => Expr::Sub(Box::new(a), Box::new(b)),
                    "*" => Expr::Mul(Box::new(a), Box::new(b)),
                    "&&" => Expr::And(Box::new(a), Box::new(b)),
                    _ => Expr::Or(Box::new(a), Box::new(b)),
                }
            }
            other => return Err(format!("unknown operator `{other}`")),
        };
        self.expect(")")?;
        Ok(expr)
    }
}

fn atom_expr(tok: &str) -> Result<Expr, String> {
    if tok == "true" {
        return Ok(Expr::Bool(true));
    }
    if tok == "false" {
        return Ok(Expr::Bool(false));
    }
    if let Some(rest) = tok.strip_prefix('v') {
        return rest
            .parse::<Level>()
            .map(Expr::Var)
            .map_err(|_| format!("`{tok}` is not a variable"));
    }
    tok.parse::<i64>()
        .map(Expr::Int)
        .map_err(|_| format!("`{tok}` is not a literal"))
}

/// Whether a declaration is a variable: the contexts of the entries hold
/// variables and hypotheses only.
pub fn is_var(decl: &Decl) -> bool {
    matches!(decl, Decl::Var(_))
}

/// The bytes in hexadecimal, for the field `proof` of an entry.
pub fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
