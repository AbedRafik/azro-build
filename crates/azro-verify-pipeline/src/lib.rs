//! The optional whole-file contract verification of Azro (card AZ-0091,
//! decisions D0019, D0020 and D0024, the single Full edition).
//!
//! The pipeline takes the module of one source file, asks `azro-ast` whether
//! the file is a verified file, translates the functions, their clauses and
//! the module body of that file into the inputs of `azro-analysis`, and
//! returns its verdict. It
//! writes nothing: an ordinary file has no obligation, and a verified file
//! permits an artifact only when every required obligation is proved.
//!
//! [`verify_module`] is the one entry point of the verification. The
//! activation is never computed here: it is the answer of
//! `Module::verification`, taken as is. The native entry,
//! [`translate_module`], verifies a verified file through it, then erases the
//! proof evidence of the admitted file and translates it as an ordinary file.
//! A command that ran the gate itself to show its report (`azroc run`,
//! `azroc build`) hands that report to the translation instead of running the
//! gate a second time: to [`translate_admitted`] for a file, and to
//! [`translate_unit_admitted`] for a unit of a program, which the commands
//! build through the driver over the units (AZ-0307), the entry included.
//! The file goes through the gate once. A function declared `mem explicit`
//! goes through the ownership analysis in every entry
//! ([`translate_module_with_ownership`]): a function the analysis refuses
//! refuses the file with its diagnostics, at their positions. A unit of a
//! program, whose imports name other units, is translated by
//! [`translate_unit`] with the bindings the caller resolved (AZ-0306).

pub mod clauses;
pub mod lines;
pub mod translate;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

use azro_analysis::paths::AtReturn;
use azro_analysis::{
    Contract, FileVerdict, Finding, FunctionInput, ParameterFacts, Profile, VerifiedFile,
    verify_file,
};
use azro_ast::{BinOp, FnDef, Module, Span, Stmt, StmtKind, VerifyProfile};
use azro_ir::{Function, Op, SlotDecl, Type, ValueId};
use azro_ownership::Analysis;

use lines::Lines;
use translate::file_imports::FileImports;
use translate::{
    BoundImports, ModuleBinding, Refusal, check_signature, implicit_parameters, stub,
    translate_function,
};

/// The edition the commands verify under, as [`verify_module`] takes it:
/// reachable through this crate for a caller that holds no dependency on
/// the analysis (the driver over the units of a program).
pub use azro_analysis::Edition;
pub use translate::file_imports::{Entry, Imports, Interface};
pub use translate::is_known_module;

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

impl std::fmt::Display for TranslationDiagnostic {
    /// `line:column: error[CODE]: message`, then one note per line,
    /// indented by two spaces: the form of the discovery of the units of a
    /// program, without the file, which the caller writes first. The code
    /// is the one the first line of the message ends with, `({CODE})`: it
    /// leaves the text and enters its brackets. A message that carries no
    /// code gives `line:column: error: message`; no code is invented. The
    /// first note names the function whose clause or body is outside the
    /// fragment, `in the function \`f\`` or `in the top level of the file`
    /// for the module body; the other lines of the message follow, each a
    /// note of its own.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut lines = self.message.lines();
        let first = lines.next().unwrap_or("");
        if let Some((text, code)) = code_ending(first) {
            write!(
                f,
                "{}:{}: error[{code}]: {}",
                self.line,
                self.column,
                text.trim_end()
            )?;
        } else {
            write!(f, "{}:{}: error: {first}", self.line, self.column)?;
        }
        if self.function == MODULE_BODY {
            f.write_str("\n  in the top level of the file")?;
        } else {
            write!(f, "\n  in the function `{}`", self.function)?;
        }
        for note in lines {
            write!(f, "\n  {}", note.trim_start())?;
        }
        Ok(())
    }
}

/// The line `line` without the code it ends with, and that code: a group
/// `({CODE})` whose code is `E-` or `W-` followed by capitals, digits and
/// `-` alone. `None` when the line ends with no such group: it carries no
/// code, and it is a message whole.
fn code_ending(line: &str) -> Option<(&str, &str)> {
    let (text, group) = line.rsplit_once(" (")?;
    let code = group.strip_suffix(')')?;
    let name = code
        .strip_prefix("E-")
        .or_else(|| code.strip_prefix("W-"))?;
    let is_code = !name.is_empty()
        && name.chars().all(|character| {
            character.is_ascii_uppercase() || character.is_ascii_digit() || character == '-'
        });
    is_code.then_some((text, code))
}

/// A point of the Typed IR of a function: its block and the index of an
/// instruction. An index equal to the number of instructions of the block
/// names the entry of its terminator.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct IrPoint {
    /// The label of the block.
    pub block: String,
    pub index: usize,
}

/// One statement of a `mem explicit` function: its span in the source, as
/// the positions of its first and last bytes, and its two points in the Typed
/// IR, `at`, where its first instruction lies, and `after`, the point that
/// follows its last instruction (AZ-0145, A1). A statement that ends the flow
/// (`return`) has the entry of the terminator it reached as its `after` point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementPoint {
    /// The position of the first byte of the statement.
    pub start: azro_ownership::Position,
    /// The position after the last byte of the statement.
    pub end: azro_ownership::Position,
    pub at: IrPoint,
    pub after: IrPoint,
}

impl StatementPoint {
    /// Whether the position falls inside the statement: at or after its
    /// first byte and before the one after its last.
    pub fn contains(&self, position: azro_ownership::Position) -> bool {
        self.start <= position && position < self.end
    }
}

/// An owner local of a `mem explicit` function: one frame slot of the
/// lowering holds the address of its block, whatever the allocation that
/// filled it (AZ-0145, A2 and A5: one slot and one layout per owner local).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnerLocal {
    /// The name of the local, as the tables of the ownership analysis name it.
    pub name: String,
    /// The element type of its block: `int` or `float` in the first slice.
    pub element: Type,
    /// The alignment of every allocation into the local.
    pub align: u32,
    /// The values of the Typed IR bound to the local: the result of each
    /// allocation into it and the parameter of a block where two bindings
    /// merge. Each is stored into the slot of the local where it is defined.
    pub values: Vec<ValueId>,
}

/// What the translation of a `mem explicit` function publishes beside its
/// Typed IR: the verdict of the ownership analysis on its body and the
/// correspondence between the positions of that analysis and the points of
/// the IR (AZ-0145, sections 1.4 and 3.2, A1).
#[derive(Debug)]
pub struct ExplicitFunction {
    /// The name of the function.
    pub name: String,
    /// The side tables of the analysis; its diagnostics are empty, since a
    /// function the analysis refuses is not published ([`OwnershipRefusal`]).
    pub analysis: Analysis,
    /// The statements of the body, in the order of the source, and the
    /// header of each conditional as a statement of its own (A7): the span
    /// of its condition, whose `after` point is the entry of the terminator
    /// of the block of that condition, before its branch. A position is
    /// resolved to the smallest statement whose span holds it.
    pub statements: Vec<StatementPoint>,
    /// The point after the last statement of the body: the entry of the
    /// terminator that ends the function when it falls off its end. The only
    /// position that resolves to it is [`Self::end_position`].
    pub end: IrPoint,
    /// The position of the end of the function: the one of the cleanup of a
    /// function that falls off its end. A position inside no statement is an
    /// error of the compiler, except this one (A7).
    pub end_position: azro_ownership::Position,
    /// The owner locals, in the order of their declaration.
    pub owners: Vec<OwnerLocal>,
}

/// The refusal of the ownership analysis: the diagnostics of one `mem
/// explicit` function the analysis did not accept (AZ-0145, A3). The function
/// is not translated further and no artifact is produced for the file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnershipRefusal {
    /// The name of the function.
    pub function: String,
    /// The diagnostics, in the order of the positions.
    pub diagnostics: Vec<azro_ownership::Diagnostic>,
}

impl OwnershipRefusal {
    /// The diagnostics in the form of the proposal (section 7), separated by
    /// blank lines, each naming `file`.
    pub fn render(&self, file: &str) -> String {
        self.diagnostics
            .iter()
            .map(|diagnostic| diagnostic.render(file))
            .collect::<Vec<_>>()
            .join("\n\n")
    }

    /// The function and its diagnostics as one line each, without a file.
    pub fn describe(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diagnostic| {
                format!(
                    "{} {}: {}",
                    self.function, diagnostic.position, diagnostic.message
                )
            })
            .collect()
    }
}

/// The result a function declares where the Typed IR of its definition says
/// `dynamic` (AZ-0314): the collection the box holds, `-> list` or `-> dict`.
/// The Typed IR has one type for every box, so the annotation of the file
/// is the only place the kind of such a result stands; the translation of a
/// unit records it ([`TranslatedModule::annotations`]) and the interface of
/// the unit carries it to its importers ([`Entry::declared`]).
///
/// The other annotations of a result refine nothing. A declared `int` never
/// replaces an inferred `dynamic`: a box crosses a function boundary as two
/// words and an `int` as one, so the declaration an importer writes must keep
/// the type of the definition; and the translation does not bind a function to
/// its `-> int` (a `str` returned is typed `str`). A declared `str` is
/// inferred as `str` already, the translation refusing any other `return`
/// and a path that falls off the end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Declared {
    /// `-> list`.
    List,
    /// `-> dict`.
    Dict,
}

impl Declared {
    /// The declared result the annotation `written` names: `Some` for `list`
    /// and for `dict`, `None` for no annotation and for any other one.
    fn of(written: &Option<azro_ast::TypeExpr>) -> Option<Self> {
        match written {
            Some(azro_ast::TypeExpr::Name(name)) if name == "list" => Some(Self::List),
            Some(azro_ast::TypeExpr::Name(name)) if name == "dict" => Some(Self::Dict),
            _ => None,
        }
    }
}

/// What the translation of a file publishes for the native compiler: its
/// Typed IR, for each `mem explicit` function, the verdict of the ownership
/// analysis with the correspondence the lowering reads, the functions its
/// `export` statements mark and the result each function declares as a
/// collection.
#[derive(Debug)]
pub struct TranslatedModule {
    /// The Typed IR of the file.
    pub module: azro_ir::Module,
    /// Each `mem explicit` function of the file, by name.
    pub explicit: BTreeMap<String, ExplicitFunction>,
    /// The functions of the file its `export` statements mark (AZ-0304):
    /// the name of each, in the sorted order and without a repeat. An
    /// `export` of anything else refuses the file
    /// ([`translate_module_with_ownership`]).
    pub exports: BTreeSet<String>,
    /// The result each function of the top level declares as a collection
    /// (AZ-0314): the name of the function and the collection its `-> list`
    /// or `-> dict` annotation gives. The Typed IR types such a result
    /// `dynamic`, a box; the interface of the unit gives the entry its
    /// declared collection where the Typed IR says `dynamic` and the
    /// annotation stands ([`Entry::declared`]). A function whose annotation
    /// is absent or names another type, the module body and a lifted method
    /// have no entry.
    pub annotations: BTreeMap<String, Declared>,
}

impl TranslatedModule {
    /// The publication of the `mem explicit` function `name`, if the file
    /// holds one.
    pub fn explicit_of(&self, name: &str) -> Option<&ExplicitFunction> {
        self.explicit.get(name)
    }
}

/// Why the native entry refuses a file: a construct outside the subset, one
/// diagnostic per function that holds one, or a `mem explicit` function the
/// ownership analysis refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TranslateError {
    /// Constructs outside the subset the native entry translates.
    Outside(Vec<TranslationDiagnostic>),
    /// The ownership analysis refused a function of the explicit domain.
    Ownership(OwnershipRefusal),
}

impl TranslateError {
    /// The diagnostics of the translation: those of [`Self::Outside`], or one
    /// per ownership diagnostic of [`Self::Ownership`], at its position.
    pub fn diagnostics(&self, lines: &Lines) -> Vec<TranslationDiagnostic> {
        match self {
            Self::Outside(diagnostics) => diagnostics.clone(),
            Self::Ownership(refusal) => refusal
                .diagnostics
                .iter()
                .map(|diagnostic| {
                    let offset = lines.offset(diagnostic.position.line, diagnostic.position.column);
                    TranslationDiagnostic {
                        function: refusal.function.clone(),
                        span: Span::new(offset, offset),
                        line: diagnostic.position.line as u32,
                        column: diagnostic.position.column as u32,
                        message: diagnostic.message.clone(),
                    }
                })
                .collect(),
        }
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
/// and the edition, on every function of the file and on its module body: the
/// statements of the top level are the body of `@module` ([`MODULE_BODY`]), a
/// function without a parameter and without a clause, so that a call at the
/// top level of the file is a call site like any other. An artifact is
/// permitted only when every required obligation is PROVEN and nothing stayed
/// outside the fragment, the top level included. The function takes shared
/// references only and writes no file.
pub fn verify_module(module: &Module, edition: &Edition, source: &str) -> FileReport {
    verify_module_in_program(module, edition, source, &Imports::none())
}

/// Verifies one source file that is a unit of a program, with the units it
/// imports (AZ-0313): [`verify_module`] on a file whose `import` statements
/// name other units of the program.
///
/// `imports` is what the caller resolved for the unit, as [`translate_unit`]
/// reads it. The translation of the functions and of the module body binds
/// the units as the translation of a unit does: `c.f(args)` is a call of the
/// function `f` its unit exports, translated and checked, and the import
/// statement of a unit is no construct outside the fragment. A `from` import
/// that names no function of its unit is refused where it stands, by name.
/// The analysis reads each function of a unit the file calls as its
/// declaration, with the signature of the interface and no clause: the
/// interface of a unit carries none, so no precondition of that function is
/// an obligation at the call. Without a unit ([`Imports::none`]) the gate is
/// [`verify_module`]: a file alone that imports a unit is refused as before.
/// The function takes shared references only and writes no file.
pub fn verify_module_in_program(
    module: &Module,
    edition: &Edition,
    source: &str,
    imports: &Imports,
) -> FileReport {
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
    // The units the import statements of the top level bind (AZ-0313): the
    // caller resolved them in `imports`, as for the translation of a unit. A
    // `from` import that names no function of its unit is refused here, where
    // it stands, by name.
    let mut bound = FileImports::default();
    let mut units = false;
    for stmt in &module.stmts {
        match translate::file_imports::binding(stmt, imports) {
            Some(Ok(binding)) => {
                bound.record(&binding);
                units = true;
            }
            Some(Err(construct)) => diagnostics.push(TranslationDiagnostic::new(
                MODULE_BODY,
                Outside::new(&construct, stmt.span),
                &lines,
            )),
            None => {}
        }
    }
    let bound = units.then_some(bound);
    let mut declarations: Vec<Function> = Vec::new();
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
            Ok(params) => translate::translate_function_with_units(
                def,
                function.span,
                params.clone(),
                &callees,
                &lines,
                bound.as_ref(),
            ),
            Err(outside) => Err(outside.clone()),
        };
        match translated {
            Ok(translated) => {
                functions.push(translated.function);
                bodies.push(translated.ownership);
                has_body.push(true);
                declarations.extend(translated.declarations);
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

    // The module body is a function of the file (AZ-0152, the condition C6 of
    // VERIFY-39; the decision (224)): the statements of the top level are the
    // body of `@module`, without a parameter and without a clause, verified
    // as the body of any function, so that every call at the top level of the
    // file is a call site. The body comes after the functions: the callee of
    // a call is the first function of the file that carries its name, and a
    // function of the file named `module` must remain the callee of a call of
    // `module`.
    let (module_def, module_span) = module_body_in_program(module, source, imports);
    contracts.push(Contract {
        requires: Vec::new(),
        ensures: Vec::new(),
    });
    let signature = check_signature(&module_def, module_span);
    let translated = match &signature {
        Ok(params) => translate::translate_function_with_units(
            &module_def,
            module_span,
            params.clone(),
            &callees,
            &lines,
            bound.as_ref(),
        ),
        Err(outside) => Err(outside.clone()),
    };
    match translated {
        Ok(translated) => {
            functions.push(translated.function);
            bodies.push(translated.ownership);
            has_body.push(true);
            declarations.extend(translated.declarations);
            parameter_facts.push(ParameterFacts {
                names: Vec::new(),
                implicit: Vec::new(),
                at_return: AtReturn {
                    values: translated.at_return,
                    outside: None,
                },
            });
        }
        Err(outside) => {
            // The construct is at the top level of the file, not inside a
            // function: the gate names it as the top level names it, an
            // export by the decision of the file on it.
            let outside = top_level_outside(module, &module_def.body, outside);
            diagnostics.push(TranslationDiagnostic::new(
                MODULE_BODY,
                outside.clone(),
                &lines,
            ));
            functions.push(stub(
                &module_def,
                signature.unwrap_or_default(),
                &outside,
                &lines,
            ));
            has_body.push(false);
            // The body is a stub: the obligations that depend on it stay
            // UNKNOWN, and the file fails closed.
            parameter_facts.push(ParameterFacts {
                names: Vec::new(),
                implicit: Vec::new(),
                at_return: AtReturn {
                    values: BTreeMap::new(),
                    outside: Some(outside.construct.clone()),
                },
            });
        }
    }

    // The functions of the units the file calls (AZ-0313): each declaration
    // the translation met, once per symbol, as a function the analysis can
    // read ([`empty_function`]) with the signature of the interface, no
    // clause and no implicit parameter: the interface of a unit carries none.
    // A call of one is then decided at its call site against that signature
    // alone, and is no callee outside the file.
    let mut seen = BTreeSet::new();
    for declaration in declarations {
        if !seen.insert(declaration.name.as_str().to_owned()) {
            continue;
        }
        let (mut function, body) = empty_function(declaration.name.as_str(), &lines);
        function.params = declaration.params;
        function.result = declaration.result;
        functions.push(function);
        bodies.push(body);
        has_body.push(true);
        contracts.push(Contract {
            requires: Vec::new(),
            ensures: Vec::new(),
        });
        parameter_facts.push(ParameterFacts::default());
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
/// [`translate_admitted`] instead, or to [`translate_unit_admitted`] for a
/// unit of a program: the file goes through the gate once, and its
/// `mem explicit` functions through the ownership analysis, as here.
///
/// Every function of the file goes through [`translate::check_signature`] and
/// the translation of its body, which [`verify_module`] uses as well, in the
/// mode of the native entry: a `while` loop with `break` and `continue`,
/// `and` and `or`, and a call of a function defined before it, written with
/// the result of that function. The statements of the top level are the module
/// body `@module`, the last function as the fixtures of the backend are. An
/// import statement at the top level binds a name for the file and is never
/// translated ([`translate::Imported`], AZ-0121); one of a module the native
/// path does not know is refused where it stands, by name. An import of a
/// unit of the program is translated by [`translate_unit`] alone. An
/// `export name` statement at the top level that names a function of the file
/// is recorded
/// in [`TranslatedModule::exports`] and is never translated (AZ-0304); one
/// that names anything else is refused where it stands, by name. A
/// construct outside the subset gives one diagnostic per function that holds
/// one, with the function, the construct and its position, and no function is
/// produced for it: the result is then `Err` with the diagnostics. A contract
/// clause that reaches the translation is a clause without the directive
/// (the error E-VFY-DIRECTIVE of decision D0023), which no verification
/// erased: it is refused the same way. A `mem explicit` function is
/// translated as [`translate_module_with_ownership`] describes; the
/// diagnostics of the ownership analysis are returned here as diagnostics of
/// the translation, one per ownership diagnostic, at its position. The entry
/// that takes the report of the gate, [`translate_admitted`], translates the
/// function the same way. The function takes shared references only and
/// writes no file.
pub fn translate_module(
    module: &Module,
    name: &str,
    source: &str,
) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    let lines = Lines::new(source);
    translate_module_with_ownership(module, name, source)
        .map(|translated| translated.module)
        .map_err(|error| error.diagnostics(&lines))
}

/// Translates a file as [`translate_module`] does and publishes, beside its
/// Typed IR, what the lowering of a `mem explicit` function needs (AZ-0145,
/// slice 1): the side tables of the ownership analysis of each such function
/// and the correspondence between the positions of the tables and the points
/// of the IR. The analysis runs here, at the end of the translation of the
/// function, and a function it refuses refuses the file with
/// [`TranslateError::Ownership`]: no artifact is produced for it. A construct
/// outside the subset is [`TranslateError::Outside`], as before. The lowering
/// never runs the analysis: it reads the tables ([`ExplicitFunction`]).
pub fn translate_module_with_ownership(
    module: &Module,
    name: &str,
    source: &str,
) -> Result<TranslatedModule, TranslateError> {
    translate_unit(module, name, source, &Imports::none())
}

/// The module of a verified file as the native entry translates it: a
/// verified file goes through the gate first and is erased when admitted
/// (decisions D0019 and D0022), an ordinary file is translated as it is.
fn admitted_module<'a>(
    module: &'a Module,
    source: &str,
) -> Result<Cow<'a, Module>, TranslationDiagnostic> {
    if !module.verification().is_verified {
        return Ok(Cow::Borrowed(module));
    }
    // The gate, before anything is translated or erased. The commands
    // verify with the edition they open; the same edition decides here.
    let edition = Edition::open_default();
    let report = verify_module(module, &edition, source);
    erased_admitted(module, &report)
}

/// Translates a unit of a program: a file whose `import` statements may name
/// other units of the program, as [`translate_module_with_ownership`]
/// translates a file alone (the gate of a verified file, the functions, the
/// `mem explicit` functions, the exports and the refusals are the same).
///
/// `imports` is what the caller resolved for this unit (AZ-0306; the rules
/// R-IMP1, R-V3 and R-I1 of the multi-file build). An `import` whose bound
/// name is a key of [`Imports::modules`] binds that unit: `c.f(args)` is a
/// call of the function `f` its interface lists, and the Typed IR of this
/// unit gains the declaration of `f`, a function without block named by the
/// mangled symbol of `f` in its unit, with the signature of the interface. A
/// `from` import whose bound name is a key of [`Imports::names`] binds the
/// function it names in that unit, and `g(args)` calls the same declaration.
/// Where the interface says that the result of `f` is a `list` or a `dict`
/// its unit declares ([`Entry::declared`], AZ-0314), the result of the call
/// is a collection the translation knows: `make().append(1)` is translated.
/// An import statement that names no unit of `imports` is decided as it is
/// without the units: a built-in module binds its name, any other module is
/// refused by name.
///
/// Refused by name, where it stands: a `from` import of a function its unit
/// does not export (E-IMPORT-NOT-EXPORTED), a reference `c.f` to one, a use
/// of an imported function as a value, and the body of a unit, imported or
/// called from the source. When `imports.entry` is true and
/// [`Imports::bodies`] is not empty, the module body of the unit begins
/// with one call of the body of each unit named there, in order, each to
/// the declaration of that body; a unit that is not the entry calls none.
/// The declarations come before the module body in
/// [`TranslatedModule::module`], in the sorted order of their symbols, and
/// the Typed IR verifies ([`verify_translated`]).
///
/// The caller translates each unit of the program in the order the
/// discovery gives them (the dependencies first), hands the interface of
/// each unit to the units that import it, and hands the entry the module
/// names of the bodies of every other unit. Nothing is lowered, linked or
/// run here.
pub fn translate_unit(
    module: &Module,
    name: &str,
    source: &str,
    imports: &Imports,
) -> Result<TranslatedModule, TranslateError> {
    let lines = Lines::new(source);
    let module = admitted_module(module, source)
        .map_err(|diagnostic| TranslateError::Outside(vec![diagnostic]))?;
    translate_plain(&module, name, source, &lines, imports)
}

/// Translates a unit of a program whose verification the caller already ran,
/// as [`translate_admitted`] translates a file whose verification the caller
/// ran: so that the unit goes through the gate exactly once when the caller
/// keeps the report of the gate to show it (AZ-0307).
///
/// `report` is the answer of [`verify_module`] on `module`, the same parsed
/// unit, under the edition the commands open, and `imports` is what the
/// caller resolved for the unit, as [`translate_unit`] reads it. The gate
/// does not run here: a report that refuses the unit refuses it with the one
/// diagnostic of [`translate_unit`] and none of its functions is translated;
/// a report that admits the unit has it erased of its proof evidence and
/// translated as [`translate_unit`] does. Only the report of a verified file
/// admits a verified file: handed the report of a file that is not one, the
/// function refuses and nothing is erased. An ordinary file is translated as
/// it is, whatever the report. The refusals are those of [`translate_unit`].
pub fn translate_unit_admitted(
    module: &Module,
    name: &str,
    source: &str,
    imports: &Imports,
    report: &FileReport,
) -> Result<TranslatedModule, TranslateError> {
    let lines = Lines::new(source);
    let module: Cow<'_, Module> = if module.verification().is_verified {
        if !report.is_verified() {
            return Err(TranslateError::Outside(vec![refused_here(
                NO_REPORT_OF_A_VERIFIED_FILE,
            )]));
        }
        erased_admitted(module, report)
            .map_err(|diagnostic| TranslateError::Outside(vec![diagnostic]))?
    } else {
        Cow::Borrowed(module)
    };
    translate_plain(&module, name, source, &lines, imports)
}

/// Translates a file whose verification the caller already ran: the entry
/// point of the translation of a file handed with the report of its
/// verification, for a command that shows the report of the gate itself
/// (`azroc run`, `azroc build`), so that the file goes through the gate
/// exactly once. A unit of a program goes through [`translate_unit_admitted`],
/// which holds the same contract.
///
/// `report` is the answer of [`verify_module`] on `module`, the same parsed
/// file, under the edition the commands open. The gate does not run here.
/// The contract of the entry point is two checks on the file and its report,
/// each bound by a test of `tests/admitted_entry.rs`:
///
/// 1. Only the report of a verified file decides a verified file. Handed the
///    report of a file that is not a verified file, the function refuses with
///    one diagnostic, in the module body at 1:1, saying that the file has no
///    report of its verification, and nothing is erased nor translated
///    (`a_verified_file_handed_the_report_of_a_file_that_is_not_one_is_refused`).
///    Handed the report of a verified file, the file is decided by it: a
///    report that refuses the file refuses it with the one diagnostic of
///    [`translate_module`] and none of its functions is translated; a report
///    that admits the file has it erased of its proof evidence and translated
///    as [`translate_module`] does
///    (`tests/single_verification.rs`).
/// 2. An ordinary file is translated as it is, whatever the report: no report
///    refuses it and none has it erased
///    (`an_ordinary_file_is_translated_as_it_is_whatever_the_report`).
///
/// A function declared `mem explicit` goes through the ownership analysis
/// here as in every entry ([`translate_module_with_ownership`]): a function
/// the analysis refuses refuses the file with its diagnostics, one per
/// ownership diagnostic, at its position. The side tables of the analysis are
/// not returned here; a caller that lowers them takes them from
/// [`translate_module_with_ownership`] for a file and from
/// [`translate_unit_admitted`] for a unit. The diagnostics of the translation
/// are those of [`translate_module`].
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
    translate_plain(&module, name, source, &lines, &Imports::none())
        .map_err(|error| error.diagnostics(&lines))
        .map(|translated| translated.module)
}

/// Verifies the Typed IR of a translated file with the structural verifier of
/// `azro-ir` ([`azro_ir::verify::verify_module`]): the check the lowering
/// runs before it lowers. `translated` is the translation of one file
/// ([`translate_module_with_ownership`]); the result is `Ok(())` when the
/// verifier admits its Typed IR, otherwise the report of the verifier. Needs
/// no LLVM, so a command that answers without codegen reaches the verifier
/// through here.
pub fn verify_translated(
    translated: &TranslatedModule,
) -> Result<(), azro_ir::verify::VerifierError> {
    azro_ir::verify::verify_module(&translated.module)
}

/// The refusal of the translation of the module body: the construct is a
/// statement of the top level of the file, so the gate names it as the top
/// level names it ([`translate::describe_top_level_at`]) and not as a
/// construct inside a function. An export statement the top level refuses
/// (AZ-0304) keeps the body, so that the gate refuses the file on it as on
/// any other construct; it is named by the decision of the file on it
/// ([`translate::describe_export_at`]).
fn top_level_outside(module: &Module, body: &[Stmt], mut outside: Outside) -> Outside {
    let exported = translate::ExportNames::of(module);
    if let Some(construct) = translate::describe_export_at(&exported, body, outside.span)
        .or_else(|| translate::describe_top_level_at(body, outside.span))
    {
        outside.construct = construct;
    }
    outside
}

/// The refusal of the translation of the module body by the native entry
/// when it falls on an import (AZ-0121; the decision (372) of the Director):
/// the body translates as a function, which names the statement as inside
/// one; an import inside a block of the top level is named as the gate names
/// it ([`translate::describe_import_at`]; for a unit of the program,
/// [`translate::describe_unit_import_at`]), with the refusal of the import
/// itself when the native path refuses it. Any other construct keeps the
/// name of the translation of a function body.
fn import_outside(body: &[Stmt], mut outside: Outside, imports: &Imports) -> Outside {
    if let Some(construct) = translate::describe_unit_import_at(body, outside.span, imports)
        .or_else(|| translate::describe_import_at(body, outside.span))
    {
        outside.construct = construct;
    }
    outside
}

/// The module body of `module`: the function that holds the statements of the
/// top level of the file, as the native entry ([`translate_plain`]) and the
/// gate ([`verify_module`]) both translate it. It is `@module`
/// ([`MODULE_BODY`]), without a parameter, without a declared result and
/// without a clause; a function definition is a function of the file, not a
/// statement of the body. An import statement the native path knows binds a
/// name and does nothing (AZ-0121): it is not a statement of the body; one
/// the native path refuses stays, so that the gate refuses the file on it.
/// An export statement that names a function of the file is not a statement
/// of the body either (AZ-0304); one the top level refuses stays, so that
/// the gate refuses the file on it with the name of its refusal
/// ([`top_level_outside`]). The definition spans the whole file.
fn module_body(module: &Module, source: &str) -> (FnDef, Span) {
    let exported = translate::ExportNames::of(module);
    let body: Vec<Stmt> = module
        .stmts
        .iter()
        .filter(|stmt| !matches!(stmt.node, StmtKind::FnDef(_)))
        .filter(|stmt| {
            !matches!(
                stmt.node,
                StmtKind::Import { .. } | StmtKind::FromImport { .. }
            ) || translate::imported(stmt).is_err()
        })
        .filter(|stmt| match &stmt.node {
            StmtKind::Export { name } => exported.export(name).is_err(),
            _ => true,
        })
        .cloned()
        .collect();
    (
        FnDef {
            name: MODULE_BODY.to_owned(),
            params: Vec::new(),
            return_ty: None,
            body,
            mem_explicit: None,
            is_async: false,
            contracts: Vec::new(),
        },
        Span::new(0, source.len()),
    )
}

/// [`module_body`] for a unit of a program (AZ-0313): an import statement
/// that names a unit of `imports` binds that unit and is no statement of the
/// body either, as in the translation of a unit.
fn module_body_in_program(module: &Module, source: &str, imports: &Imports) -> (FnDef, Span) {
    let (mut def, span) = module_body(module, source);
    def.body
        .retain(|stmt| !matches!(translate::file_imports::binding(stmt, imports), Some(Ok(_))));
    (def, span)
}

/// A function of a unit the file calls, as the analysis reads it (AZ-0313):
/// a function of one block that returns, named by the symbol of the function,
/// with a body of ownership facts that holds nothing. The analysis starts a
/// function at its first block and decides an obligation of ownership on a
/// body of facts; a declaration alone has neither. Nothing of the callee is
/// stated: its path summary holds no call and no clause, and the ownership
/// analysis emits no diagnostic on the empty body.
fn empty_function(name: &str, lines: &Lines) -> (Function, azro_ownership::Body) {
    let def = FnDef {
        name: name.to_owned(),
        params: Vec::new(),
        return_ty: None,
        body: Vec::new(),
        mem_explicit: None,
        is_async: false,
        contracts: Vec::new(),
    };
    let translated = translate_function(&def, Span::new(0, 0), Vec::new(), &[], lines)
        .expect("a function without a body is inside the fragment");
    (translated.function, translated.ownership)
}

/// The translation of a file that carries no proof evidence: an ordinary
/// file, or a verified file an admitting report erased. Every function and
/// the top level are translated as [`translate_module`] describes. The
/// concatenation with a box and the argument of a parameter annotated `str`
/// are decided for the result of a call by a second pass, over the Typed IR
/// of the module once every function of it is translated
/// ([`translate::refuse_unproven_call_results`]), since the fact of the callee
/// is a fact of the module.
fn translate_plain(
    module: &Module,
    name: &str,
    source: &str,
    lines: &Lines,
    imports: &Imports,
) -> Result<TranslatedModule, TranslateError> {
    let mut diagnostics = Vec::new();
    let at_file = |construct: &str, span: Span| {
        TranslationDiagnostic::new(MODULE_BODY, Outside::new(construct, span), lines)
    };
    // The block form of the modifier (D-W10; AZ-0145, section 3.6 rule 1):
    // the statements of a `mem explicit` block lie in the list that contains
    // the block, so the block is refused here by its span, before anything is
    // translated as automatic code.
    for block in &module.mem_explicit_blocks {
        let function = module
            .functions()
            .iter()
            .find(|function| {
                function.span.start <= block.span.start && block.span.end <= function.span.end
            })
            .map_or(MODULE_BODY, |function| function.def.name.as_str());
        diagnostics.push(TranslationDiagnostic::new(
            function,
            Outside::new(
                "a `mem explicit` block: the modifier applies to a function (`fn f() mem explicit`); \
                 a block is refused until a later card reads it",
                block.span,
            ),
            lines,
        ));
    }
    let mut defs: Vec<&FnDef> = Vec::new();
    let mut spans: Vec<Span> = Vec::new();
    // The names the import statements of the top level bind (AZ-0121): a
    // binding of the translation, never an instruction. An import the native
    // path refuses is refused here, where it stands, before anything
    // translates.
    let mut bound: BoundImports = BTreeMap::new();
    // The names the import statements of the top level bind to the units of
    // the program (AZ-0306): the caller resolved them in `imports`; a
    // statement that names a unit of it binds that unit here.
    let mut units = FileImports::default();
    // The functions of the file its `export` statements mark (AZ-0304): the
    // decision on each statement is taken by the names of the top level,
    // built once here.
    let mut exports: BTreeSet<String> = BTreeSet::new();
    let mut exported = translate::ExportNames::of(module);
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
                        "a contract clause without the directive `@verify` (E-VFY-DIRECTIVE)",
                    ));
                }
                // A `mem explicit` function is translated with its body kept
                // and its ownership analysed (AZ-0145, slice 1); an `async`
                // function under the modifier is refused above as `async`.
                defs.push(def);
                spans.push(stmt.span);
            }
            StmtKind::Import { .. } | StmtKind::FromImport { .. } => {
                // A statement that names a unit of the program binds it
                // (AZ-0306); one that names none binds a built-in module or
                // is refused, as before.
                match translate::file_imports::binding(stmt, imports) {
                    Some(Ok(binding)) => {
                        exported.bind_import(binding.name());
                        units.record(&binding);
                    }
                    Some(Err(construct)) => diagnostics.push(at_file(&construct, stmt.span)),
                    None => match translate::imported(stmt) {
                        Ok((name, imported)) => {
                            bound.insert(name, imported);
                        }
                        Err(construct) => diagnostics.push(at_file(&construct, stmt.span)),
                    },
                }
            }
            // An export statement (AZ-0304): the function of the file it
            // names is recorded; anything else is refused here, by name and
            // where it stands. The module body holds no export statement.
            StmtKind::Export { name } => match exported.export(name) {
                Ok(()) => {
                    exports.insert(name.clone());
                }
                Err(construct) => diagnostics.push(at_file(&construct, stmt.span)),
            },
            _ => {
                if let Some(construct) = translate::describe_top_level(stmt) {
                    diagnostics.push(at_file(&construct, stmt.span));
                }
            }
        }
    }
    // The classes of the file (AZ-0158): declared at the top level alone,
    // read by the pre-scan before anything translates. Each method is lifted
    // as a function of the module, `self` a box of `dynamic` type first; a
    // class the scan refuses is no class of the file, and its refusal is a
    // diagnostic of the file here.
    let (classes, class_refusals) = translate::Classes::scan(module);
    for (construct, span) in class_refusals {
        diagnostics.push(at_file(&construct, span));
    }
    // The functions of the passes: those of the top level, then the methods
    // of the classes in source order. A method takes the parameters the
    // scan built for it, its signature being checked there.
    let entries: Vec<(&FnDef, Span, Option<&translate::LiftedMethod>)> = defs
        .iter()
        .zip(&spans)
        .map(|(def, span)| (*def, *span, None))
        .chain(
            classes
                .methods
                .iter()
                .map(|method| (&method.def, method.span, Some(method))),
        )
        .collect();
    // The result of a function is the type its `return` statements give, and
    // a call writes the result of its callee: the results are settled by
    // iteration, the last pass refusing a result that stayed open.
    // The result each function of the top level declares as a collection
    // (AZ-0314): `-> list` or `-> dict`, which the Typed IR of its definition
    // types `dynamic`. The interface of the unit hands it to the units that
    // import the function.
    let annotations: BTreeMap<String, Declared> = defs
        .iter()
        .filter_map(|def| Declared::of(&def.return_ty).map(|declared| (def.name.clone(), declared)))
        .collect();
    // The functions of the file whose return annotation is `dict` (AZ-0099,
    // slice 4d): the result of a call of one of them is a dict the
    // translation knows, as a parameter annotated `dict` is.
    let dict_callees: std::collections::HashSet<String> = defs
        .iter()
        .filter(
            |def| matches!(&def.return_ty, Some(azro_ast::TypeExpr::Name(name)) if name == "dict"),
        )
        .map(|def| def.name.clone())
        .collect();
    // The parameters of the file annotated `dict`, by function and by
    // position (AZ-0099, TYPES-19; P11 of VERIFY-52): a list the translation
    // knows is refused by name as the argument of one of them, at the call.
    let dict_params: HashMap<String, Vec<bool>> = defs
        .iter()
        .map(|def| {
            (
                def.name.clone(),
                def.params
                    .iter()
                    .map(|param| {
                        matches!(&param.ty, Some(azro_ast::TypeExpr::Name(name)) if name == "dict")
                    })
                    .collect(),
            )
        })
        .collect();
    let mut results: HashMap<String, Type> = HashMap::new();
    let mut functions: Vec<Function> = Vec::new();
    // The declarations of the functions of other units the unit calls
    // (AZ-0306, R-IMP1): one per symbol, in the sorted order of the symbols.
    let mut declarations: BTreeMap<String, Function> = BTreeMap::new();
    let mut explicit: BTreeMap<String, ExplicitFunction> = BTreeMap::new();
    // The module-level bindings a function may read (AZ-0149), with the type
    // of their value: those of the module body, translated as the native
    // entry translates it, with the results of the callees the former pass
    // settled (open in the first pass). They are learned again before each
    // pass: the kind of a value a call gives a binding follows the result of
    // its callee, which the functions state as the passes go, so a function
    // of the last pass reads the bindings the settled results give. The names
    // the functions load are kept, each declared as a module-level slot; the
    // module body stores them, and a function reads them through
    // `load.global`.
    let mut bindings: HashMap<String, ModuleBinding> = HashMap::new();
    let mut slots: Vec<SlotDecl> = Vec::new();
    let mut read: HashMap<String, ModuleBinding>;
    for pass in 0..=defs.len() + 1 {
        let settled = pass == defs.len() + 1;
        let mut next = HashMap::new();
        functions.clear();
        declarations.clear();
        explicit.clear();
        bindings = module_binding_types(
            module,
            source,
            lines,
            &bound,
            Some(&units),
            &results,
            &classes,
        );
        for (def, span, method) in &entries {
            // Every function of the file is a callee: a function calls itself
            // and the functions defined after it (mutual recursion).
            let callees: Vec<(String, usize)> = defs
                .iter()
                .map(|defined| (defined.name.clone(), defined.params.len()))
                .collect();
            let translated = match method {
                Some(method) => Ok(method.params.clone()),
                None => check_signature(def, *span).map_err(Refusal::Outside),
            }
            .and_then(|params| {
                translate::translate_entry_annotated(
                    def,
                    *span,
                    params,
                    &callees,
                    &results,
                    !settled,
                    lines,
                    def.mem_explicit.is_some(),
                    &dict_callees,
                    &dict_params,
                    &bound,
                    Some(&units),
                    &bindings,
                    Some(&classes),
                )
            });
            match translated {
                Ok(translated) => {
                    if !translated.result_open {
                        next.insert(def.name.clone(), translated.function.result.clone());
                    }
                    if let Some(published) = translated.explicit {
                        explicit.insert(def.name.clone(), published);
                    }
                    functions.push(translated.function);
                    // The functions lifted from the lambdas of the body
                    // (AZ-0066, slice 1) are functions of the module.
                    functions.extend(translated.lambdas);
                    for declaration in translated.declarations {
                        declarations
                            .entry(declaration.name.as_str().to_owned())
                            .or_insert(declaration);
                    }
                }
                Err(refusal) => match refusal {
                    Refusal::Outside(outside) => {
                        if settled {
                            diagnostics.push(TranslationDiagnostic::new(&def.name, outside, lines));
                        }
                        if let Some(ty) = results.get(&def.name) {
                            next.insert(def.name.clone(), ty.clone());
                        }
                    }
                    Refusal::Ownership(refusal) => {
                        return Err(TranslateError::Ownership(refusal));
                    }
                },
            }
        }
        results = next;
    }
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|def| (def.name.clone(), def.params.len()))
        .collect();
    let (mut module_def, module_span) = module_body(module, source);
    // The import statements of the top level bound their names above and are
    // refused above when the native path does not know them: the body of the
    // native entry holds none, so that no import is translated twice. An
    // export statement the top level refused (AZ-0304) is refused once, there.
    module_def.body.retain(|stmt| {
        !matches!(
            stmt.node,
            StmtKind::Import { .. } | StmtKind::FromImport { .. } | StmtKind::Export { .. }
        )
    });
    // The module-level slots the functions read (AZ-0149), declared once
    // each; the module body stores these alone.
    let mut declared: BTreeSet<String> = BTreeSet::new();
    declare_slot_loads(&functions, &mut declared, &mut slots);
    // The functions lifted from the lambdas of the module body read
    // module-level bindings the same way (AZ-0344): the body is translated
    // once here, before its slots are fixed, with every binding a function
    // may read, so that a lambda of the body resolves any of them — a
    // binding no function of the file reads, or one the body binds after
    // the lambda. The functions this translation lifts are kept for their
    // loads alone: a slot they load is declared, and the module body stores
    // it below, as it stores the slots the named functions read. The
    // translation itself is discarded; a body it refuses is refused again by
    // the translation below, which names the construct.
    if let Ok(discovered) = translate::translate_entry_annotated(
        &module_def,
        module_span,
        Vec::new(),
        &callees,
        &results,
        false,
        lines,
        false,
        &dict_callees,
        &dict_params,
        &bound,
        Some(&units),
        &bindings,
        Some(&classes),
    ) {
        declare_slot_loads(&discovered.lambdas, &mut declared, &mut slots);
    }
    read = bindings.clone();
    read.retain(|name, _| declared.contains(&format!("global.{name}")));
    match translate::translate_entry_annotated(
        &module_def,
        module_span,
        Vec::new(),
        &callees,
        &results,
        false,
        lines,
        false,
        &dict_callees,
        &dict_params,
        &bound,
        Some(&units),
        &read,
        Some(&classes),
    ) {
        Ok(translated) if translated.function.result == Type::None => {
            let mut body = translated.function;
            // The entry runs the bodies of the other units of the program
            // before its own statements (AZ-0306, R-I1).
            if imports.entry {
                translate::file_imports::call_bodies(&mut body, &imports.bodies, &mut declarations);
            }
            functions.push(body);
            // The functions lifted from the lambdas of the top level
            // (AZ-0066, slice 1).
            functions.extend(translated.lambdas);
            for declaration in translated.declarations {
                declarations
                    .entry(declaration.name.as_str().to_owned())
                    .or_insert(declaration);
            }
        }
        Ok(_) => diagnostics.push(at_file(
            "a `return` with a value at the top level of the file",
            Span::new(0, 0),
        )),
        Err(Refusal::Outside(outside)) => {
            // An import inside a block of the top level is named as the gate
            // names it (AZ-0121), so that the two entries name it alike.
            let outside = import_outside(&module_def.body, outside, imports);
            diagnostics.push(TranslationDiagnostic::new(MODULE_BODY, outside, lines));
        }
        Err(Refusal::Ownership(_)) => unreachable!("the module body is never under the modifier"),
    }
    // The call path of an explicit function does no work of the collector
    // (AZ-0145; the decision (308) of the Director): a call, inside a `mem
    // explicit` function, of a function that puts a managed object on the
    // path of its caller is refused here, at the line of the call. The forms
    // of the function's own frame are refused by name during its translation;
    // the lowering refuses the call again on its side.
    let managed = azro_ir::managed::managed_functions(&functions);
    for (function, callee, loc) in managed_callee_calls(&functions, &explicit, &managed) {
        let offset = lines.offset(loc.line as usize, loc.column as usize);
        diagnostics.push(TranslationDiagnostic {
            span: Span::new(offset, offset),
            line: loc.line,
            column: loc.column,
            message: format!(
                "a call of `{callee}` inside a `mem explicit` function: `{callee}` creates or reads a \
                 managed object, directly or through its own callees, so it puts a managed object on \
                 the call path of `{function}`, and the call path of a `mem explicit` function does no \
                 work of the collector ({})",
                translate::MEM_MANAGED
            ),
            function,
        });
    }
    if !diagnostics.is_empty() {
        return Err(TranslateError::Outside(diagnostics));
    }
    // The declarations precede the module body, which stays the last
    // function, as the fixtures of the backend read it.
    let at_body = functions
        .iter()
        .position(|function| function.name.as_str() == MODULE_BODY)
        .unwrap_or(functions.len());
    functions.splice(at_body..at_body, declarations.into_values());
    let module = azro_ir::Module {
        classes: classes.descriptors,
        name: name.to_owned(),
        slots,
        functions,
    };
    // The two refusals of AZ-0324 for the result of a call (AZ-0336): whether
    // a callee returns a string box on every exit is a fact of the module
    // (the rule 6 of `azro_ir::strings`), which the pass over a function at
    // its end does not hold and leaves undecided. The pass over the module
    // decides them here, on the Typed IR once every function of it is
    // translated, as the verifier and the lowering decide them; the pass over
    // the function has decided every other form.
    let refused = translate::refuse_unproven_call_results(&module, lines);
    if !refused.is_empty() {
        return Err(TranslateError::Outside(refused));
    }
    Ok(TranslatedModule {
        module,
        explicit,
        exports,
        annotations,
    })
}

/// Declares a module-level slot for every `load.global` of `functions` not
/// declared yet (AZ-0149), in `slots`, and records each in `declared`.
fn declare_slot_loads(
    functions: &[Function],
    declared: &mut BTreeSet<String>,
    slots: &mut Vec<SlotDecl>,
) {
    for function in functions {
        for instruction in function.blocks.iter().flat_map(|block| block.instrs.iter()) {
            if let Op::LoadGlobal { slot } = &instruction.op
                && declared.insert(slot.as_str().to_owned())
            {
                slots.push(SlotDecl {
                    name: slot.clone(),
                    comment: None,
                });
            }
        }
    }
}

/// The module-level bindings a function may read (AZ-0149), with the type of
/// their value and the collection of a `dynamic` one: the locals of the
/// module body, which every top-level assignment binds. The body is
/// translated as the native entry translates it, with the imports of the
/// file ([`translate::imported`]) and with `results`, the results of the
/// callees the former pass settled: a name an import bound is a binding of
/// the translation and never an instruction, so a body that uses one at the
/// top level gives its bindings as any other body does, and a binding that
/// takes the value of a call has the kind that call gives. A body the
/// translation refuses states the bindings of the statements that translate
/// ([`skip_statement_at`]; the decision (B-57)): a statement the pass refuses
/// is left out of the body the pass translates, and the functions of the file
/// read the bindings the other statements state, so a refusal of the body
/// alone is reported once, for the body, by the translation that makes a
/// function of the module of it. A value of the explicit domain names no
/// binding a function reads. A binding whose every value in the body is a
/// list, or is a dict, carries that collection ([`translate::Collection`]),
/// so a function that mutates it names the right service; the functions of
/// the file annotated `-> dict` are known to this pass as to the last one, so
/// a dict a callee gives a binding is a dict here too.
///
/// A lambda of the body reads the module-level bindings through the map a
/// function reads (AZ-0344), and this pass is the one that learns them: the
/// body is translated here before any is published, and a lambda of the body
/// that reads one is refused by its lifted function. That refusal does not
/// refuse the body here (the translation of a lambda, `translate/lambda.rs`):
/// the locals of the body are published with their types, and the translation
/// of the body that makes a function of the module of a lambda of it names
/// the construct.
fn module_binding_types(
    module: &Module,
    source: &str,
    lines: &Lines,
    imports: &BoundImports,
    units: Option<&FileImports>,
    results: &HashMap<String, Type>,
    classes: &translate::Classes,
) -> HashMap<String, ModuleBinding> {
    let (mut module_def, module_span) = module_body(module, source);
    // The import statements are not statements of the body (LANG-25).
    module_def.body.retain(|stmt| {
        !matches!(
            stmt.node,
            StmtKind::Import { .. } | StmtKind::FromImport { .. }
        )
    });
    let callees: Vec<(String, usize)> = module
        .functions()
        .iter()
        .map(|function| (function.def.name.clone(), function.def.params.len()))
        .collect();
    let dict_callees: std::collections::HashSet<String> = module
        .functions()
        .iter()
        .filter(
            |function| matches!(&function.def.return_ty, Some(azro_ast::TypeExpr::Name(name)) if name == "dict"),
        )
        .map(|function| function.def.name.clone())
        .collect();
    // A statement the pass refuses is left out of the body and the body is
    // translated again (AZ-0348; the decision (B-57)): the body is translated
    // here before the results of its callees are stated, so a call through a
    // value that holds one of those results (`h()`), or the helper of a
    // default that reads a binding, is refused here and admitted by the
    // translation of the module. Each round leaves out one statement more,
    // so the rounds end: with the bindings of the statements that translate,
    // or with none when no statement holds the refusal. The type of a
    // binding is the one a translation of the body states; none is typed
    // before the body states it (a binding typed `dynamic` makes the string
    // analysis refuse `s + "c"` inside a lambda of the body, as AZ-0344
    // observed).
    let translated = loop {
        match translate::translate_entry_annotated(
            &module_def,
            module_span,
            Vec::new(),
            &callees,
            results,
            true,
            lines,
            false,
            &dict_callees,
            &HashMap::new(),
            imports,
            units,
            &HashMap::new(),
            Some(classes),
        ) {
            Ok(translated) => break Some(translated),
            Err(Refusal::Outside(outside)) => {
                if !skip_statement_at(&mut module_def.body, outside.span) {
                    break None;
                }
            }
            Err(Refusal::Ownership(_)) => {
                unreachable!("the module body is never under the modifier")
            }
        }
    };
    let Some(translated) = translated else {
        return HashMap::new();
    };
    // A function value is a binding a function reads and calls through its
    // value (`dyn.call`), as the top level calls it.
    translated
        .locals
        .into_iter()
        .filter(|(_, ty)| {
            matches!(
                ty,
                Type::Int
                    | Type::Float
                    | Type::Bool
                    | Type::Str
                    | Type::None
                    | Type::Dynamic
                    | Type::Union(_)
                    | Type::Function
            )
        })
        .map(|(name, ty)| {
            let collection = (ty == Type::Dynamic)
                .then(|| translated.collections.get(&name).copied())
                .flatten();
            // The class of a binding that holds a class box or an instance
            // (AZ-0158).
            let class = translated.classes_of.get(&name).cloned();
            // A string the module body built and the binding holds (the
            // decision (561)): a string to every function, as a binding typed
            // `str` is.
            let built_string = translated.built_strings.contains(&name);
            (
                name,
                ModuleBinding {
                    ty,
                    collection,
                    class,
                    built_string,
                },
            )
        })
        .collect()
}

/// Replaces with `pass` the innermost statement of `body` that holds `span`,
/// and tells whether it did (AZ-0348; the decision (B-57)). The pass that
/// settles the bindings ([`module_binding_types`]) translates the module body
/// before the results of its callees are stated, so a statement of the body
/// may be refused there that the translation of the module admits on a later
/// pass. The statement the pass refused is left out of the body it
/// translates, and the body is translated again: the bindings of the
/// statements that translate are published. The statement is looked for at
/// any depth of a block of a statement of `body`; a statement of a block is
/// left out alone, and the rest of the block translates as it stands.
/// `false` when no statement of `body` holds `span`, or when the one that
/// holds it is `pass` already: nothing more can be left out.
fn skip_statement_at(body: &mut [Stmt], span: Span) -> bool {
    let Some(stmt) = body
        .iter_mut()
        .find(|stmt| stmt.span.start <= span.start && span.end <= stmt.span.end)
    else {
        return false;
    };
    let nested = match &mut stmt.node {
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => {
            skip_statement_at(then_body, span)
                || elif_clauses
                    .iter_mut()
                    .any(|(_, block)| skip_statement_at(block, span))
                || else_body
                    .as_mut()
                    .is_some_and(|block| skip_statement_at(block, span))
        }
        StmtKind::Unless {
            body, else_body, ..
        } => {
            skip_statement_at(body, span)
                || else_body
                    .as_mut()
                    .is_some_and(|block| skip_statement_at(block, span))
        }
        StmtKind::While { body, .. }
        | StmtKind::Until { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Repeat { body, .. } => skip_statement_at(body, span),
        StmtKind::Match {
            arms, else_body, ..
        } => {
            arms.iter_mut()
                .any(|arm| skip_statement_at(&mut arm.body, span))
                || else_body
                    .as_mut()
                    .is_some_and(|block| skip_statement_at(block, span))
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            skip_statement_at(body, span)
                || catch_clause
                    .as_mut()
                    .is_some_and(|catch| skip_statement_at(&mut catch.body, span))
                || finally_body
                    .as_mut()
                    .is_some_and(|block| skip_statement_at(block, span))
        }
        // A function defined inside a block of the top level is lifted as a
        // lambda is; a statement of its body is left out as any other.
        StmtKind::FnDef(def) => skip_statement_at(&mut def.body, span),
        _ => false,
    };
    if nested {
        return true;
    }
    if matches!(stmt.node, StmtKind::Pass) {
        return false;
    }
    stmt.node = StmtKind::Pass;
    true
}

/// For each function of `functions` that `explicit` publishes, the first
/// `call` whose callee stands in `managed`
/// ([`azro_ir::managed::managed_functions`]): the function, the callee and
/// the position of the call, in the entry block of the function or in a
/// block of a branch of it.
fn managed_callee_calls(
    functions: &[Function],
    explicit: &BTreeMap<String, ExplicitFunction>,
    managed: &BTreeSet<&str>,
) -> Vec<(String, String, azro_ir::SourceLoc)> {
    functions
        .iter()
        .filter(|function| explicit.contains_key(function.name.as_str()))
        .filter_map(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| block.instrs.iter())
                .find_map(|instruction| match &instruction.op {
                    azro_ir::Op::Call { callee, .. }
                        if azro_ir::managed::calls_managed_function(instruction, managed) =>
                    {
                        Some((
                            function.name.as_str().to_owned(),
                            callee.as_str().to_owned(),
                            instruction.loc,
                        ))
                    }
                    _ => None,
                })
        })
        .collect()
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

#[cfg(test)]
mod verify_translated_tests {
    use super::*;

    /// The Typed IR of a file that translates is admitted; once the callee of
    /// a call is no longer a function of the module, the verifier refuses the
    /// module with its report.
    #[test]
    fn a_translated_file_is_admitted_and_a_callee_outside_its_module_is_refused() {
        let source = "fn inc(x: int) -> int\n    x + 1\n\n? inc(1)\n";
        let module = azro_parser::parse(source).expect("the file parses");
        let mut translated = translate_module_with_ownership(&module, "inc", source)
            .expect("an ordinary file translates");
        assert_eq!(
            verify_translated(&translated).map_err(|report| report.to_string()),
            Ok(())
        );
        // The function `inc` leaves the module: the call of the module body
        // names a function the module no longer holds.
        translated
            .module
            .functions
            .retain(|function| function.name.as_str() != "inc");
        let report = verify_translated(&translated).expect_err("the verifier refuses the module");
        assert_eq!(report.id, "V2");
        assert!(
            report
                .message
                .contains("call names @inc, which is not a function of the module"),
            "{}",
            report.message
        );
    }
}
