//! The verified-file pipeline (item 8 of the brief): the second policy of
//! the crate, separate from [`crate::ordinary::analyze_ordinary`].
//!
//! A file is a list of functions with their contract and, for the `memory`
//! and `init` properties, their body of ownership facts. A profile selects
//! the properties that are obligations. The file passes when every required
//! obligation is PROVEN; otherwise it fails with the list of the obligations
//! in VIOLATION or in UNKNOWN. An UNKNOWN is never a pass.
//!
//! The obligations of the `contracts` property are the `ensures` clauses,
//! one per normal exit of the function, and the `requires` clauses of the
//! callee at every call site of the file. The `requires` clauses of a
//! function are its assumptions: they are NOT APPLICABLE in the function
//! itself. The `memory` and `init` properties come from the ownership
//! analysis of `azro-ownership`, outside the kernel; the `int` property
//! comes from [`crate::ordinary`]. No obligation is ever established
//! without the kernel, except by an analysis that says so in its evidence.

use azro_ir::{Function, SourceLoc, Type as IrType};
use azro_ownership::{Body, DiagnosticKind, analyze as analyze_ownership};
use azro_verify_kernel::{Expr, Prop};

use crate::contract::{self, Arg, Clause, Contract, Elaborated, Env};
use crate::edition::Edition;
use crate::ordinary::{self, DEFAULT_PATH_STEPS, DEFAULT_STEPS, OrdinaryOptions};
use crate::paths::{self, AtReturn, BoolSym, CallSite, Path, Summary, Sym};
use crate::synth::{Proof, Prover, Witness, witness};
use crate::vocabulary::{Diagnostic, Evidence, Finding, Limit, Outcome, Property};

/// The properties that a verified file must establish.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Profile {
    /// The `ensures` clauses and the `requires` clauses at the call sites.
    Contracts,
    /// Moves, borrows, aliasing and cleanup.
    Memory,
    /// Definite initialization before every use.
    Init,
    /// No division by zero, no wrap.
    Int,
    /// Indexes within the bounds of their sequences.
    Bounds,
    /// The audit of unsafe blocks.
    Unsafe,
    /// The short form `all`: every property except `Int` (proposal section
    /// 1.4: integer safety is an obligation only when `int` is selected).
    All,
}

impl Profile {
    /// The name of the profile.
    pub fn name(&self) -> &'static str {
        match self {
            Profile::Contracts => "contracts",
            Profile::Memory => "memory",
            Profile::Init => "init",
            Profile::Int => "int",
            Profile::Bounds => "bounds",
            Profile::Unsafe => "unsafe",
            Profile::All => "all",
        }
    }

    /// Whether the profile makes the property an obligation. `all` selects
    /// every property except `Int`.
    pub fn includes(self, property: Property) -> bool {
        match (self, property) {
            (Profile::All, Property::Int) => false,
            (Profile::All, _) => true,
            (Profile::Contracts, Property::Contracts)
            | (Profile::Memory, Property::Memory)
            | (Profile::Init, Property::Init)
            | (Profile::Int, Property::Int)
            | (Profile::Bounds, Property::Bounds)
            | (Profile::Unsafe, Property::Unsafe) => true,
            _ => false,
        }
    }
}

/// What the translation of a verified file states about the parameters of
/// a function (decisions D0024 and D0025). A function given without these
/// facts (hand-written Typed IR) has named parameters that keep the value
/// they have at the entry.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ParameterFacts {
    /// The name of every parameter, in the order of the parameters.
    pub names: Vec<String>,
    /// The indexes of the parameters without annotation: they carry the
    /// implicit precondition that the argument is an integer.
    pub implicit: Vec<usize>,
    /// The final values of the parameters at the returns of the body.
    pub at_return: AtReturn,
}

/// A function of a verified file.
pub struct FunctionInput<'a> {
    /// The function.
    pub function: &'a Function,
    /// Its contract.
    pub contract: Contract,
    /// Its body of ownership facts, when the profile needs the `memory` or
    /// the `init` property.
    pub ownership: Option<&'a Body>,
    /// What the translation states about its parameters.
    pub parameters: ParameterFacts,
}

impl<'a> FunctionInput<'a> {
    /// A function and its contract.
    pub fn new(function: &'a Function, contract: Contract) -> Self {
        FunctionInput {
            function,
            contract,
            ownership: None,
            parameters: ParameterFacts::default(),
        }
    }

    /// The same function, with what the translation states about its
    /// parameters ([`ParameterFacts`]).
    pub fn with_parameters(mut self, facts: ParameterFacts) -> Self {
        self.parameters = facts;
        self
    }

    /// The same function, with its body of ownership facts.
    pub fn with_ownership(mut self, body: &'a Body) -> Self {
        self.ownership = Some(body);
        self
    }
}

/// A verified file: its functions, its profiles, its edition and its budgets.
pub struct VerifiedFile<'a> {
    /// The functions of the file.
    pub functions: Vec<FunctionInput<'a>>,
    /// The profiles in force, as a directive of the front end lists them. A
    /// property is an obligation when at least one of them includes it.
    pub profiles: Vec<Profile>,
    /// The single Full edition, with a validated local corpus.
    pub edition: &'a Edition,
    /// The budgets of the analyses.
    pub options: OrdinaryOptions,
}

impl<'a> VerifiedFile<'a> {
    /// A file under the default profile `all`.
    pub fn new(functions: Vec<FunctionInput<'a>>, edition: &'a Edition) -> Self {
        VerifiedFile {
            functions,
            profiles: vec![Profile::All],
            edition,
            options: OrdinaryOptions {
                steps: DEFAULT_STEPS,
                path_steps: DEFAULT_PATH_STEPS,
            },
        }
    }

    /// The same file under one profile.
    pub fn with_profile(mut self, profile: Profile) -> Self {
        self.profiles = vec![profile];
        self
    }

    /// The same file under several profiles, in the order written.
    pub fn with_profiles(mut self, profiles: impl IntoIterator<Item = Profile>) -> Self {
        self.profiles = profiles.into_iter().collect();
        self
    }

    /// Whether the profiles of the file make the property an obligation. A
    /// file without a profile requires nothing.
    pub fn requires(&self, property: Property) -> bool {
        self.profiles.iter().any(|p| p.includes(property))
    }
}

/// The verdict on a verified file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FileVerdict {
    /// Every required obligation is PROVEN (or NOT APPLICABLE).
    Pass {
        /// Every finding.
        findings: Vec<Finding>,
    },
    /// At least one required obligation is in VIOLATION or in UNKNOWN.
    Fail {
        /// The obligations in VIOLATION or in UNKNOWN.
        failed: Vec<Finding>,
        /// Every finding.
        findings: Vec<Finding>,
    },
}

impl FileVerdict {
    /// Whether the file passes.
    pub fn is_pass(&self) -> bool {
        matches!(self, FileVerdict::Pass { .. })
    }

    /// Every finding.
    pub fn findings(&self) -> &[Finding] {
        match self {
            FileVerdict::Pass { findings } | FileVerdict::Fail { findings, .. } => findings,
        }
    }

    /// The obligations in VIOLATION or in UNKNOWN; empty when the file
    /// passes.
    pub fn failed(&self) -> &[Finding] {
        match self {
            FileVerdict::Pass { .. } => &[],
            FileVerdict::Fail { failed, .. } => failed,
        }
    }

    /// The verdict in one line per finding.
    pub fn describe(&self) -> String {
        let head = match self {
            FileVerdict::Pass { .. } => "PASS".to_owned(),
            FileVerdict::Fail { failed, .. } => {
                format!("FAIL: {} obligation(s) not proven", failed.len())
            }
        };
        let lines: Vec<String> = std::iter::once(head)
            .chain(self.findings().iter().map(Finding::describe))
            .collect();
        lines.join("\n")
    }
}

/// What the kernel decides for an obligation on one path.
enum Decision {
    Proven(Evidence),
    Violation(Vec<Proof>, Witness),
    Unknown(Limit),
}

/// Verifies a file: PASS if and only if every obligation of its profile is
/// PROVEN, otherwise FAIL with the obligations that are not.
pub fn verify_file(file: &VerifiedFile<'_>) -> FileVerdict {
    let mut prover = Prover::new(file.options.steps, file.edition.corpus());
    let mut findings: Vec<Finding> = Vec::new();
    for input in &file.functions {
        let function = input.function;
        let name = function.name.to_string();
        if file.requires(Property::Contracts) {
            verify_contracts(input, file, &mut prover, &mut findings);
        }
        if file.requires(Property::Memory) || file.requires(Property::Init) {
            verify_ownership(input, &mut findings);
        }
        if file.requires(Property::Int) {
            // The `requires` clauses are the hypotheses of every path of the
            // `int` profile, as of the `ensures` clauses (AZ-0207).
            let hypotheses = hypotheses(input);
            findings.extend(ordinary::analyze_ordinary_in(
                function,
                &file.options,
                &ordinary::OrdinaryInput {
                    names: &input.parameters.names,
                    hypotheses: &hypotheses,
                },
            ));
        }
        if file.requires(Property::Bounds) {
            findings.push(Finding::not_applicable(
                &name,
                Property::Bounds,
                None,
                "the Typed IR slice has no sequence operation: there is no index to check"
                    .to_owned(),
            ));
        }
        if file.requires(Property::Unsafe) {
            findings.push(Finding::not_applicable(
                &name,
                Property::Unsafe,
                None,
                "the Typed IR has no unsafe block: the audit of unsafe blocks belongs to the front end"
                    .to_owned(),
            ));
        }
    }
    let failed: Vec<Finding> = findings
        .iter()
        .filter(|f| {
            matches!(
                f.outcome,
                Outcome::Violation { .. } | Outcome::Unknown { .. }
            )
        })
        .cloned()
        .collect();
    if failed.is_empty() {
        FileVerdict::Pass { findings }
    } else {
        FileVerdict::Fail { failed, findings }
    }
}

/// The types of the parameters of a function.
fn param_types(function: &Function) -> Vec<IrType> {
    function.params.iter().map(|p| p.ty.clone()).collect()
}

/// The `requires` clauses of a function as propositions: the hypotheses of
/// every path of its analysis, for its `ensures` clauses and for its `int`
/// profile (AZ-0207). A clause outside the fragment gives none.
fn hypotheses(input: &FunctionInput<'_>) -> Vec<Prop> {
    let types = param_types(input.function);
    input
        .contract
        .requires
        .iter()
        .filter_map(
            |clause| match contract::elaborate(&clause.expr, &Env::requires(&types)) {
                Elaborated::Prop(p) => Some(p),
                _ => None,
            },
        )
        .collect()
}

/// The obligations of the contracts of a function.
fn verify_contracts(
    input: &FunctionInput<'_>,
    file: &VerifiedFile<'_>,
    prover: &mut Prover,
    findings: &mut Vec<Finding>,
) {
    let function = input.function;
    let name = function.name.to_string();
    let types = param_types(function);
    let requires = hypotheses(input);
    for clause in &input.contract.requires {
        findings.push(Finding::not_applicable(
            &name,
            Property::Contracts,
            Some(clause.position),
            "a requires clause is an assumption of the function; it is an obligation at each call site"
                .to_owned(),
        ));
    }
    let summary = paths::summarize_with(
        function,
        &requires,
        prover,
        file.options.path_steps,
        &input.parameters.at_return,
    );
    for clause in &input.contract.ensures {
        findings.push(Finding::new(
            &name,
            Property::Contracts,
            Some(clause.position),
            verify_ensures(clause, &input.parameters.names, &types, &summary, prover),
        ));
    }
    for call in &summary.calls {
        verify_call_site(call, &name, &types, file, prover, findings);
    }
}

/// Decides an `ensures` clause: PROVEN when it holds on every normal exit.
fn verify_ensures(
    clause: &Clause,
    names: &[String],
    types: &[IrType],
    summary: &Summary,
    prover: &mut Prover,
) -> Outcome {
    if summary.exits.is_empty() {
        return if summary.complete && summary.dropped == 0 {
            Outcome::Proven {
                evidence: Evidence::Vacuous {
                    detail: "the function has no normal return, and an ensures clause speaks of a normal return only"
                        .to_owned(),
                },
            }
        } else if !summary.complete {
            Outcome::Unknown {
                limit: summary.budget_limit(),
            }
        } else {
            Outcome::Unknown {
                limit: Limit::AbsentInvariant(paths::LOOP.to_owned()),
            }
        };
    }
    // A path summary that dropped paths (a loop was entered again) speaks
    // for the first iteration only: an exit reached later is not covered.
    if summary.dropped > 0 {
        return Outcome::Unknown {
            limit: Limit::AbsentInvariant(paths::LOOP.to_owned()),
        };
    }
    // A summary that stopped at its budget has not seen every exit: the
    // exits it did reach are no evidence that the clause holds on all of them.
    if !summary.complete {
        return Outcome::Unknown {
            limit: summary.budget_limit(),
        };
    }
    let mut evidence = Vec::new();
    for exit in &summary.exits {
        // A parameter names its final value at this exit (D0024).
        let at_return: Vec<Arg> = exit.parameters.iter().map(argument).collect();
        for (index, arg) in at_return.iter().enumerate() {
            if let Arg::Unknown(why) = arg
                && contract::mentions(&clause.expr, index)
            {
                return Outcome::Unknown {
                    limit: parameter_limit(names, index, why),
                };
            }
        }
        let env = match &exit.value {
            Sym::Int(result) => Env::ensures(types, result).at_return(&at_return),
            Sym::Bool(_) => Env::ensures_absent(
                types,
                "a boolean result: only an integer result is in the fragment",
            )
            .at_return(&at_return),
            Sym::Tainted(why) => Env::ensures_absent(types, why).at_return(&at_return),
        };
        let elaborated = contract::elaborate(&clause.expr, &env);
        let goal = match elaborated {
            Elaborated::Prop(goal) => goal,
            Elaborated::Unsupported(why) => {
                return Outcome::Unknown {
                    limit: match why.strip_prefix("the returned value: ") {
                        Some(construct) => paths::taint_limit(construct),
                        None => Limit::Unsupported(why),
                    },
                };
            }
            Elaborated::IllFormed(why) => {
                return Outcome::Unknown {
                    limit: Limit::IllFormed(why),
                };
            }
        };
        match decide(&goal, &exit.path, types, prover) {
            Decision::Proven(e) => evidence.push(e),
            Decision::Violation(proofs, witness) => {
                return violation(
                    "the ensures clause does not hold on a normal return",
                    names,
                    &proofs,
                    &witness,
                );
            }
            Decision::Unknown(limit) => return Outcome::Unknown { limit },
        }
    }
    Outcome::Proven {
        evidence: Evidence::Set(evidence),
    }
}

/// Decides the `requires` clauses of the callee at a call site of the file.
/// `caller_types` are the types of the parameters of the caller, whose path
/// the call lies on.
fn verify_call_site(
    call: &CallSite,
    caller: &str,
    caller_types: &[IrType],
    file: &VerifiedFile<'_>,
    prover: &mut Prover,
    findings: &mut Vec<Finding>,
) {
    let Some(callee) = file
        .functions
        .iter()
        .find(|f| f.function.name == call.callee)
    else {
        findings.push(Finding::unknown(
            caller,
            Property::Contracts,
            Some(call.position),
            Limit::Unsupported(format!(
                "interprocedural: the contract of `{}` is not in the file",
                call.callee
            )),
        ));
        return;
    };
    let types = param_types(callee.function);
    // The names of the parameters of the caller, as the program writes them:
    // the path is the caller's, and its witness names them. `caller` carries
    // the sigil of a function name; the name of the file carries none.
    let caller_names: Vec<String> = file
        .functions
        .iter()
        .find(|f| f.function.name.as_str() == caller.trim_start_matches('@'))
        .map(|f| f.parameters.names.clone())
        .unwrap_or_default();
    let args: Vec<Arg> = call
        .args
        .iter()
        .map(|arg| match arg {
            Sym::Int(e) => Arg::Int(e.clone()),
            Sym::Bool(BoolSym::Lit(b)) => Arg::Bool(Expr::Bool(*b)),
            Sym::Bool(BoolSym::Var(l)) => Arg::Bool(Expr::Var(*l)),
            Sym::Bool(BoolSym::Cmp(..)) => {
                Arg::Unknown("a comparison passed as an argument".to_owned())
            }
            Sym::Bool(BoolSym::Tainted(why)) | Sym::Tainted(why) => Arg::Unknown(why.clone()),
        })
        .collect();
    // A parameter without annotation carries the implicit precondition that
    // its argument is an integer (D0025): it is checked here, at the call.
    for &index in &callee.parameters.implicit {
        let name = parameter_name(&callee.parameters.names, index);
        let outcome = match args.get(index) {
            Some(Arg::Int(_)) => Outcome::Proven {
                evidence: Evidence::Analysis {
                    analysis: "path summary (azro-analysis)",
                    detail: format!(
                        "the argument of the parameter {name} is translated as an integer value: its implicit precondition that it is an integer holds"
                    ),
                },
            },
            Some(Arg::Bool(_)) => Outcome::Unknown {
                limit: Limit::Unsupported(format!(
                    "the argument of the parameter {name} is a boolean, not an integer"
                )),
            },
            Some(Arg::Unknown(why)) => Outcome::Unknown {
                limit: Limit::Unsupported(format!(
                    "the argument of the parameter {name} is not an integer value: {why}"
                )),
            },
            None => Outcome::Unknown {
                limit: Limit::IllFormed(format!(
                    "the call passes no argument for the parameter {name}"
                )),
            },
        };
        findings.push(Finding::new(
            caller,
            Property::Contracts,
            Some(call.position),
            outcome,
        ));
    }
    for clause in &callee.contract.requires {
        let outcome = match contract::elaborate(&clause.expr, &Env::call_site(&types, &args)) {
            // The path is the caller's: the search of a witness assigns the
            // parameters of the caller, so it receives their types; the types
            // of the callee serve the elaboration of the clause alone.
            Elaborated::Prop(goal) => match decide(&goal, &call.path, caller_types, prover) {
                Decision::Proven(evidence) => Outcome::Proven { evidence },
                Decision::Violation(proofs, witness) => violation(
                    "the requires clause of the callee does not hold at the call",
                    &caller_names,
                    &proofs,
                    &witness_of_caller(&witness, caller_types.len()),
                ),
                Decision::Unknown(limit) => Outcome::Unknown { limit },
            },
            Elaborated::Unsupported(why) => Outcome::Unknown {
                limit: Limit::Unsupported(why),
            },
            Elaborated::IllFormed(why) => Outcome::Unknown {
                limit: Limit::IllFormed(why),
            },
        };
        findings.push(Finding::new(
            caller,
            Property::Contracts,
            Some(call.position),
            outcome,
        ));
    }
}

/// The witness of a violation at a call site, as an assignment of the
/// parameters of the caller alone: the path of a call is a path of the
/// caller, and the parameters of the callee are no levels of it (the
/// arguments take their place in the obligation). The search receives the
/// types of the caller (`verify_call_site`), so the witness it finds has one
/// value by parameter of the caller already; the truncation keeps the rule
/// true whatever it returns. A caller without a parameter, as the module body
/// of a file, has an empty witness: the message then says that the path is
/// taken whatever the values of the program (AZ-0152, V40-6; AZ-0202).
fn witness_of_caller(witness: &Witness, parameters: usize) -> Witness {
    Witness {
        values: witness.values.iter().take(parameters).copied().collect(),
    }
}

/// The symbolic value of a parameter at a return, as an argument.
fn argument(value: &Sym) -> Arg {
    match value {
        Sym::Int(e) => Arg::Int(e.clone()),
        Sym::Bool(_) => Arg::Unknown("a boolean value".to_owned()),
        Sym::Tainted(why) => Arg::Unknown(why.clone()),
    }
}

/// The name of the parameter of index `index`, as a message prints it.
fn parameter_name(names: &[String], index: usize) -> String {
    match names.get(index) {
        Some(name) => format!("`{name}`"),
        None => format!("of index {index}"),
    }
}

/// The limit of a clause that speaks of a parameter whose final value is
/// outside the fragment: it names the parameter and the construct.
fn parameter_limit(names: &[String], index: usize, why: &str) -> Limit {
    let name = parameter_name(names, index);
    match paths::taint_limit(why) {
        limit @ (Limit::AbsentInvariant(_) | Limit::Nonlinear) => limit,
        _ => Limit::Unsupported(format!("the final value of the parameter {name}: {why}")),
    }
}

/// Decides an obligation on one path: PROVEN when the kernel accepts a
/// certificate of the obligation; VIOLATION when the kernel accepts a
/// certificate of its negation and an assignment of the parameters shows
/// that the path is taken; UNKNOWN otherwise.
fn decide(goal: &Prop, path: &Path, types: &[IrType], prover: &mut Prover) -> Decision {
    let ctx = path.check_ctx();
    let limit = match prover.prove(goal, &ctx) {
        Ok(proof) => return Decision::Proven(proof.evidence),
        Err(limit) => limit,
    };
    let proofs = match prover.refute(goal, &ctx) {
        Ok(proofs) => proofs,
        Err(_) => return Decision::Unknown(limit),
    };
    let mut facts = path.facts.clone();
    facts.extend(proofs.iter().map(|p| p.goal.clone()));
    let assignment = if path.undetermined == 0 {
        witness(&facts, types)
    } else {
        None
    };
    match assignment {
        Some(assignment) => Decision::Violation(proofs, assignment),
        None => Decision::Unknown(Limit::Reachability),
    }
}

/// The outcome of a clause that does not hold on a reachable path. The path
/// is named as a representative path of the analysis, by
/// [`Witness::representative_path`] with `names`, the names of the parameters
/// of the function whose path it is, as the program writes them: a number of
/// the path is a choice of the analysis, never a value of the program.
fn violation(what: &str, names: &[String], proofs: &[Proof], witness: &Witness) -> Outcome {
    let certificates: Vec<String> = proofs
        .iter()
        .filter_map(|p| match &p.evidence {
            Evidence::Certificate { digest, via, .. } => Some(format!("{via} {digest}")),
            _ => None,
        })
        .collect();
    Outcome::Violation {
        diagnostic: Diagnostic::new(
            "AZ-V-CONTRACT",
            format!(
                "{what} on {} (certificates checked by the kernel: {})",
                witness.representative_path(names),
                certificates.join(", ")
            ),
        ),
    }
}

/// The obligations of the `memory` and `init` properties: the diagnostics
/// of the ownership analysis of `azro-ownership`, outside the kernel.
fn verify_ownership(input: &FunctionInput<'_>, findings: &mut Vec<Finding>) {
    let name = input.function.name.to_string();
    let Some(body) = input.ownership else {
        for property in [Property::Memory, Property::Init] {
            findings.push(Finding::unknown(
                &name,
                property,
                None,
                Limit::IllFormed(
                    "no body of ownership facts: the function has nothing to analyse".to_owned(),
                ),
            ));
        }
        return;
    };
    let analysis = analyze_ownership(body);
    let mut memory = 0;
    let mut init = 0;
    for diagnostic in &analysis.diagnostics {
        let uninitialized = matches!(diagnostic.kind, DiagnosticKind::Uninitialized);
        let property = if uninitialized {
            init += 1;
            Property::Init
        } else {
            memory += 1;
            Property::Memory
        };
        findings.push(Finding::violation(
            &name,
            property,
            Some(SourceLoc::new(
                diagnostic.position.line as u32,
                diagnostic.position.column as u32,
            )),
            diagnostic.kind.identifier(),
            format!("{}: {}", diagnostic.place, diagnostic.message),
        ));
    }
    if memory == 0 {
        findings.push(Finding::by_analysis(
            &name,
            Property::Memory,
            None,
            "ownership analysis (azro-ownership)",
            "no use of a moved value, no conflicting loan and no escaping borrow: the analysis emits no diagnostic"
                .to_owned(),
        ));
    }
    if init == 0 {
        findings.push(Finding::by_analysis(
            &name,
            Property::Init,
            None,
            "ownership analysis (azro-ownership)",
            "every local is initialized on every path before its use: the analysis emits no diagnostic"
                .to_owned(),
        ));
    }
}
