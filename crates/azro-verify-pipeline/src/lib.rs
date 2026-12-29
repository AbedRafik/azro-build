//! The optional whole-file contract verification of Azro (card AZ-0091,
//! decisions D0019, D0020 and D0024, the single Full edition).
//!
//! The pipeline takes the module of one source file, asks `azro-ast` whether
//! the file is a verified file, translates the functions and the clauses of
//! that file into the inputs of `azro-analysis`, and returns its verdict. It
//! writes nothing: an ordinary file has no obligation, and a verified file
//! permits an artifact only when every required obligation is proved.
//!
//! [`verify_module`] is the one entry point of the verification. The
//! activation is never computed here: it is the answer of
//! `Module::verification`, taken as is. The native entry,
//! [`translate_module`], verifies a verified file through it, then erases the
//! proof evidence of the admitted file and translates it as an ordinary file.
//! A command that ran the gate itself to show its report (`azroc run`,
//! `azroc build`) hands that report to [`translate_admitted`]: the file goes
//! through the gate once.

pub mod clauses;
pub mod lines;
pub mod translate;

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

use azro_analysis::paths::AtReturn;
use azro_analysis::{
    Edition, FileVerdict, Finding, FunctionInput, ParameterFacts, Profile, VerifiedFile,
    verify_file,
};
use azro_ast::{BinOp, FnDef, Module, Span, Stmt, StmtKind, VerifyProfile};
use azro_ir::{Function, Type};

use lines::Lines;
use translate::{check_signature, implicit_parameters, stub, translate_entry, translate_function};

/// How many times the gate ([`verify_module`]) ran in this process. The tests
/// of the single verification read it: a route that verified a file twice
/// counts two.
static GATE_RUNS: AtomicUsize = AtomicUsize::new(0);

/// How many times the gate ([`verify_module`]) ran in this process.
pub fn gate_runs() -> usize {
    GATE_RUNS.load(Ordering::Relaxed)
}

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
    GATE_RUNS.fetch_add(1, Ordering::Relaxed);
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

/// The name of the function of the Typed IR that holds the statements of the
/// top level of a file: the module body, `@module`.
pub const MODULE_BODY: &str = "module";

/// The refusal of the gate at the native entry: the one diagnostic a verified
/// file the gate refuses receives, before any translation.
const GATE_REFUSAL: &str = "a verified file the verification refuses: a required obligation is not proved or a construct is outside the verified fragment";

/// The refusal of a verified file handed to [`translate_admitted`] with the
/// report of a file that is not a verified file: no gate decided this file.
const NO_REPORT_OF_A_VERIFIED_FILE: &str = "a verified file without the report of its verification: nothing is translated before the gate decides it";

/// The one diagnostic of a verified file the native entry refuses before the
/// translation: in the module body, at 1:1.
fn refused_here(message: &str) -> TranslationDiagnostic {
    TranslationDiagnostic {
        function: MODULE_BODY.to_owned(),
        span: Span::new(0, 0),
        line: 1,
        column: 1,
        message: message.to_owned(),
    }
}

/// The module a verified file is translated as. A report that admits the
/// file gives the file erased of its proof evidence
/// ([`Module::without_proof_evidence`]: the directive, the profiles, the
/// clauses), so that it is translated exactly as its ordinary twin. A report
/// that refuses the file refuses it here with the diagnostic of the gate, and
/// nothing is erased: the erasure runs after the gate and on an admitted file
/// only.
fn erased_admitted<'a>(
    module: &'a Module,
    report: &FileReport,
) -> Result<Cow<'a, Module>, TranslationDiagnostic> {
    if !report.artifact_permitted || !report.diagnostics.is_empty() {
        return Err(refused_here(GATE_REFUSAL));
    }
    // Admitted: the proof evidence is erased, and the file is translated
    // as the ordinary file it is for the code generation.
    Ok(Cow::Owned(module.without_proof_evidence()))
}

/// Translates a file into the Typed IR its native executable is lowered from
/// (the native entry, slice R1).
///
/// `module` is the parsed file and `source` the text it was parsed from: the
/// spans of the AST are byte offsets in that text. `name` names the module of
/// the IR. An ordinary file is translated as it is. A verified file (a
/// `@verify` directive or an `unsafe contract` clause) goes through the gate
/// first (decisions D0019 and D0022): [`verify_module`] decides under the
/// edition the commands open, a file it refuses is refused here with one
/// diagnostic and none of its functions is translated, and a file it admits
/// is erased of its proof evidence before the translation, so that it is
/// translated exactly as its ordinary twin.
///
/// A caller that ran the gate itself to show the report of the file (the
/// commands `azroc run` and `azroc build`) hands that report to
/// [`translate_admitted`] instead: the file goes through the gate once.
///
/// Every function of the file goes through [`translate::check_signature`] and
/// the translation of its body, which [`verify_module`] uses as well, in the
/// mode of the native entry: a `while` loop with `break` and `continue`,
/// `and` and `or`, and a call of a function defined before it, written with
/// the result of that function. The statements of the top level are the module
/// body `@module`, the last function as the fixtures of the backend are. A
/// construct outside the subset gives one diagnostic per function that holds
/// one, with the function, the construct and its position, and no function is
/// produced for it: the result is then `Err` with the diagnostics. A contract
/// clause that reaches the translation is a clause without the directive
/// (the error E-VFY-DIRECTIVE of decision D0023), which no verification
/// erased: it is refused the same way. The function takes shared references
/// only and writes no file.
pub fn translate_module(
    module: &Module,
    name: &str,
    source: &str,
) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    let lines = Lines::new(source);
    let module: Cow<'_, Module> = if module.verification().is_verified {
        // The gate, before anything is translated or erased. The commands
        // verify with the edition they open; the same edition decides here.
        let edition = Edition::open_default();
        let report = verify_module(module, &edition, source);
        erased_admitted(module, &report).map_err(|diagnostic| vec![diagnostic])?
    } else {
        Cow::Borrowed(module)
    };
    translate_plain(&module, name, source, &lines)
}

/// Translates a file whose verification the caller already ran: the entry of
/// a command that shows the report of the gate itself (`azroc run`,
/// `azroc build`), so that the file goes through the gate exactly once.
///
/// `report` is the answer of [`verify_module`] on `module`, the same parsed
/// file, under the edition the commands open. The gate does not run here: a
/// report that refuses the file refuses it with the one diagnostic of
/// [`translate_module`] and none of its functions is translated; a report
/// that admits the file has it erased and translated as [`translate_module`]
/// does. Only the report of a verified file admits a verified file: handed
/// the report of a file that is not one, the function refuses and nothing is
/// erased. An ordinary file is translated as it is, whatever the report. The
/// diagnostics of the translation are those of [`translate_module`].
pub fn translate_admitted(
    module: &Module,
    name: &str,
    source: &str,
    report: &FileReport,
) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    let lines = Lines::new(source);
    let module: Cow<'_, Module> = if module.verification().is_verified {
        if !report.is_verified() {
            return Err(vec![refused_here(NO_REPORT_OF_A_VERIFIED_FILE)]);
        }
        erased_admitted(module, report).map_err(|diagnostic| vec![diagnostic])?
    } else {
        Cow::Borrowed(module)
    };
    translate_plain(&module, name, source, &lines)
}

/// The translation of a file that carries no proof evidence: an ordinary
/// file, or a verified file an admitting report erased. Every function and
/// the top level are translated as [`translate_module`] describes.
fn translate_plain(
    module: &Module,
    name: &str,
    source: &str,
    lines: &Lines,
) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    let mut diagnostics = Vec::new();
    let at_file = |construct: &str, span: Span| {
        TranslationDiagnostic::new(MODULE_BODY, Outside::new(construct, span), lines)
    };
    let mut defs: Vec<&FnDef> = Vec::new();
    let mut spans: Vec<Span> = Vec::new();
    let mut body: Vec<Stmt> = Vec::new();
    for stmt in &module.stmts {
        match &stmt.node {
            StmtKind::FnDef(def) => {
                let at = |construct: &str| {
                    TranslationDiagnostic::new(&def.name, Outside::new(construct, stmt.span), lines)
                };
                if def.is_async {
                    diagnostics.push(at("an `async` function"));
                }
                if def.name == MODULE_BODY {
                    diagnostics.push(at(
                        "a function named `module`, which is the name of the module body",
                    ));
                }
                if !def.contracts.is_empty() {
                    // Only a clause without the directive reaches this point:
                    // the clauses of a verified file are erased above, and an
                    // `unsafe contract` clause activates its file.
                    diagnostics.push(at(
                        "a contract clause without the directive `@verify` (the error E-VFY-DIRECTIVE)",
                    ));
                }
                if def.mem_explicit.is_some() {
                    diagnostics.push(at("the `mem explicit` policy"));
                }
                defs.push(def);
                spans.push(stmt.span);
            }
            _ => {
                if let Some(construct) = translate::describe_top_level(stmt) {
                    diagnostics.push(at_file(&construct, stmt.span));
                }
                body.push(stmt.clone());
            }
        }
    }
    // The result of a function is the type its `return` statements give, and
    // a call writes the result of its callee: the results are settled by
    // iteration, the last pass refusing a result that stayed open.
    let mut results: HashMap<String, Type> = HashMap::new();
    let mut functions: Vec<Function> = Vec::new();
    for pass in 0..=defs.len() + 1 {
        let settled = pass == defs.len() + 1;
        let mut next = HashMap::new();
        functions.clear();
        for (index, def) in defs.iter().enumerate() {
            // Every function of the file is a callee: a function calls itself
            // and the functions defined after it (mutual recursion).
            let callees: Vec<(String, usize)> = defs
                .iter()
                .map(|defined| (defined.name.clone(), defined.params.len()))
                .collect();
            let translated = check_signature(def, spans[index]).and_then(|params| {
                translate_entry(
                    def,
                    spans[index],
                    params,
                    &callees,
                    &results,
                    !settled,
                    lines,
                )
            });
            match translated {
                Ok(translated) => {
                    if !translated.result_open {
                        next.insert(def.name.clone(), translated.function.result.clone());
                    }
                    functions.push(translated.function);
                }
                Err(outside) => {
                    if settled {
                        diagnostics.push(TranslationDiagnostic::new(&def.name, outside, lines));
                    }
                    if let Some(ty) = results.get(&def.name) {
                        next.insert(def.name.clone(), ty.clone());
                    }
                }
            }
        }
        results = next;
    }
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|def| (def.name.clone(), def.params.len()))
        .collect();
    let module_def = FnDef {
        name: MODULE_BODY.to_owned(),
        params: Vec::new(),
        return_ty: None,
        body,
        is_async: false,
        mem_explicit: None,
        contracts: Vec::new(),
    };
    let module_span = Span::new(0, source.len());
    match translate_entry(
        &module_def,
        module_span,
        Vec::new(),
        &callees,
        &results,
        false,
        lines,
    ) {
        Ok(translated) if translated.function.result == Type::None => {
            functions.push(translated.function);
        }
        Ok(_) => diagnostics.push(at_file(
            "a `return` with a value at the top level of the file",
            Span::new(0, 0),
        )),
        Err(outside) => diagnostics.push(TranslationDiagnostic::new(MODULE_BODY, outside, lines)),
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(azro_ir::Module {
        name: name.to_owned(),
        slots: Vec::new(),
        functions,
    })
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
