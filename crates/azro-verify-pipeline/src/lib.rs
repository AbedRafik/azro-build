//! The optional whole-file contract verification of Azro (card AZ-0091,
//! decisions D0019, D0020 and D0024, the single Full edition).
//!
//! The pipeline takes the module of one source file, asks `azro-ast` whether
//! the file is a verified file, translates the functions and the clauses of
//! that file into the inputs of `azro-analysis`, and returns its verdict. It
//! writes nothing: an ordinary file has no obligation, and a verified file
//! permits an artifact only when every required obligation is proved.
//!
//! [`verify_module`] is the one entry point. The activation is never computed
//! here: it is the answer of `Module::verification`, taken as is.

pub mod clauses;
pub mod lines;
pub mod translate;

use std::collections::BTreeMap;

use azro_analysis::paths::AtReturn;
use azro_analysis::{
    Edition, FileVerdict, Finding, FunctionInput, ParameterFacts, Profile, VerifiedFile,
    verify_file,
};
use azro_ast::{BinOp, Module, Span, VerifyProfile};

use lines::Lines;
use translate::{check_signature, implicit_parameters, stub, translate_function};

/// A construct outside the fragment that the translation decides.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outside {
    /// The name of the construct.
    pub construct: String,
    /// The span of the construct, in bytes of the source text.
    pub span: Span,
}

impl Outside {
    /// A construct named `construct` that spans `span`.
    pub fn new(construct: &str, span: Span) -> Self {
        Self {
            construct: construct.to_owned(),
            span,
        }
    }
}

/// A clause or a body that the translation could not express. Its outcome is
/// UNKNOWN: the file that contains it fails closed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TranslationDiagnostic {
    /// The name of the function whose clause or body is outside the fragment.
    pub function: String,
    /// The span of the construct, in bytes of the source text.
    pub span: Span,
    /// The line of the construct, from 1.
    pub line: u32,
    /// The column of the construct, from 1.
    pub column: u32,
    /// The name of the construct.
    pub message: String,
}

impl TranslationDiagnostic {
    /// The diagnostic of `outside` in the function `function`.
    pub fn new(function: &str, outside: Outside, lines: &Lines) -> Self {
        let (line, column) = lines.line_column(outside.span.start);
        Self {
            function: function.to_owned(),
            span: outside.span,
            line: line as u32,
            column: column as u32,
            message: outside.construct,
        }
    }

    /// `line:column`.
    pub fn position(&self) -> String {
        format!("{}:{}", self.line, self.column)
    }
}

/// The report of one source file.
pub struct FileReport {
    /// The activation of the file, as `Module::verification` answers it.
    pub verification: azro_ast::FileVerification,
    /// The profiles in force in a verified file, as the analysis names them;
    /// empty in an ordinary file.
    pub profiles: Vec<Profile>,
    /// The clauses and the bodies outside the fragment.
    pub diagnostics: Vec<TranslationDiagnostic>,
    /// The verdict of the analysis; `None` in an ordinary file.
    pub verdict: Option<FileVerdict>,
    /// Whether an artifact may be produced for the file: true for an ordinary
    /// file, and for a verified file only when the verdict is `Pass` and no
    /// translation diagnostic was emitted.
    pub artifact_permitted: bool,
    /// The number of `unsafe contract(...)` clauses of the file: a text, not
    /// an expression; never an obligation.
    pub unsafe_contracts: usize,
}

impl FileReport {
    /// Whether the file is a verified file.
    pub fn is_verified(&self) -> bool {
        self.verification.is_verified
    }

    /// The obligations in VIOLATION or in UNKNOWN; empty in an ordinary file
    /// and in a file that passes.
    pub fn failed(&self) -> &[Finding] {
        self.verdict.as_ref().map_or(&[], FileVerdict::failed)
    }

    /// Every finding of the analysis.
    pub fn findings(&self) -> &[Finding] {
        self.verdict.as_ref().map_or(&[], FileVerdict::findings)
    }

    /// One line per translation diagnostic and per finding: the position, the
    /// function, the profile and the outcome.
    pub fn describe(&self) -> Vec<String> {
        let mut lines = Vec::new();
        for diagnostic in &self.diagnostics {
            lines.push(format!(
                "{} {}: {}: UNKNOWN ({})",
                diagnostic.position(),
                diagnostic.function,
                "translation",
                diagnostic.message
            ));
        }
        for finding in self.findings() {
            let position = finding
                .position
                .map_or("-".to_owned(), |loc| format!("{}:{}", loc.line, loc.column));
            lines.push(format!(
                "{} {}: {}: {}",
                position,
                finding.function.trim_start_matches('@'),
                finding.property.name(),
                finding.outcome.describe()
            ));
        }
        lines
    }
}

/// Maps the profiles of the AST to the profiles of the analysis. `All` becomes
/// the five profiles `Memory`, `Init`, `Bounds`, `Contracts` and `Unsafe`,
/// never `Int`: the integer obligations hold only in a file that names `int`.
/// Several profiles combine; a profile is listed once.
pub fn profiles_of(profiles: &[VerifyProfile]) -> Vec<Profile> {
    let mut mapped = Vec::new();
    let mut add = |profile: Profile| {
        if !mapped.contains(&profile) {
            mapped.push(profile);
        }
    };
    for profile in profiles {
        match profile {
            VerifyProfile::Memory => add(Profile::Memory),
            VerifyProfile::Init => add(Profile::Init),
            VerifyProfile::Bounds => add(Profile::Bounds),
            VerifyProfile::Int => add(Profile::Int),
            VerifyProfile::Contracts => add(Profile::Contracts),
            VerifyProfile::Unsafe => add(Profile::Unsafe),
            VerifyProfile::All => {
                add(Profile::Memory);
                add(Profile::Init);
                add(Profile::Bounds);
                add(Profile::Contracts);
                add(Profile::Unsafe);
            }
        }
    }
    if profiles.is_empty() {
        for profile in [
            Profile::Memory,
            Profile::Init,
            Profile::Bounds,
            Profile::Contracts,
            Profile::Unsafe,
        ] {
            add(profile);
        }
    }
    mapped
}

/// Verifies one source file.
///
/// `module` is the parsed file and `source` the text it was parsed from: the
/// spans of the AST are byte offsets in that text. An ordinary file receives
/// no obligation, no finding and the permission to produce an artifact. A
/// verified file receives the verdict of `azro-analysis` under its profiles
/// and the edition; an artifact is permitted only when every required
/// obligation is PROVEN and nothing stayed outside the fragment. The function
/// takes shared references only and writes no file.
pub fn verify_module(module: &Module, edition: &Edition, source: &str) -> FileReport {
    let verification = module.verification();
    let profiles = profiles_of(&verification.profiles);
    let lines = Lines::new(source);
    if !verification.is_verified {
        return FileReport {
            verification,
            profiles: Vec::new(),
            diagnostics: Vec::new(),
            verdict: None,
            artifact_permitted: true,
            unsafe_contracts: 0,
        };
    }

    let mut functions = Vec::new();
    let mut contracts = Vec::new();
    let mut bodies = Vec::new();
    let mut has_body = Vec::new();
    let mut parameter_facts = Vec::new();
    let mut diagnostics = Vec::new();
    let mut unsafe_contracts = 0;
    let defs = module.functions();
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|function| (function.def.name.clone(), function.def.params.len()))
        .collect();
    for function in &defs {
        let def = function.def;
        let clauses = clauses::translate(def, &lines);
        diagnostics.extend(clauses.diagnostics);
        unsafe_contracts += clauses.unsafe_contracts;
        contracts.push(clauses.contract);
        let signature = check_signature(def, function.span);
        let translated = match &signature {
            Ok(params) => translate_function(def, function.span, params.clone(), &callees, &lines),
            Err(outside) => Err(outside.clone()),
        };
        match translated {
            Ok(translated) => {
                functions.push(translated.function);
                bodies.push(translated.ownership);
                has_body.push(true);
                parameter_facts.push(ParameterFacts {
                    names: def.params.iter().map(|param| param.name.clone()).collect(),
                    implicit: implicit_parameters(def),
                    at_return: AtReturn {
                        values: translated.at_return,
                        outside: None,
                    },
                });
            }
            Err(outside) => {
                diagnostics.push(TranslationDiagnostic::new(
                    &def.name,
                    outside.clone(),
                    &lines,
                ));
                functions.push(stub(def, signature.unwrap_or_default(), &outside, &lines));
                has_body.push(false);
                // The body is a stub: the final value of a parameter is
                // unknown, and the clause that speaks of it is UNKNOWN.
                parameter_facts.push(ParameterFacts {
                    names: def.params.iter().map(|param| param.name.clone()).collect(),
                    implicit: implicit_parameters(def),
                    at_return: AtReturn {
                        values: BTreeMap::new(),
                        outside: Some(outside.construct.clone()),
                    },
                });
            }
        }
    }

    let inputs: Vec<FunctionInput<'_>> = contracts
        .into_iter()
        .enumerate()
        .map(|(index, contract)| {
            let input = FunctionInput::new(&functions[index], contract)
                .with_parameters(std::mem::take(&mut parameter_facts[index]));
            if has_body[index] {
                let body_index = has_body[..index].iter().filter(|has| **has).count();
                input.with_ownership(&bodies[body_index])
            } else {
                input
            }
        })
        .collect();
    let file = VerifiedFile::new(inputs, edition).with_profiles(profiles.iter().copied());
    let verdict = verify_file(&file);
    let artifact_permitted = diagnostics.is_empty() && verdict.is_pass();
    FileReport {
        verification,
        profiles,
        diagnostics,
        verdict: Some(verdict),
        artifact_permitted,
        unsafe_contracts,
    }
}

/// The name of an operator of the AST, as the surface syntax writes it.
pub fn op_name(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::FloorDiv => "//",
        BinOp::Mod => "%",
        BinOp::Pow => "**",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::In => "in",
        BinOp::NotIn => "not in",
        BinOp::Is => "is",
        BinOp::IsNot => "is not",
    }
}
