//! The gate (`VERIFIED_OPTIMIZATION_LAYER_SPEC`, sections 2 and 5): the
//! only way a pass changes the accepted snapshot.
//!
//! The gate holds the accepted snapshot, establishes the common
//! preconditions before a pass runs, runs the pass, hands the candidate and
//! the claims to the checker, writes the evidence record of the run and
//! applies the verdict. A verdict other than PASS rejects only the
//! candidate: the accepted snapshot is never touched, so the pipeline
//! continues with the last verified module.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use azro_ir::Module;

use crate::checker::{self, Probe};
use crate::contract::{CHECKER_ID, CHECKER_VERSION, Context, Contract, Limits};
use crate::evidence::{
    CheckEntry, ENVIRONMENT_MEMBERS, Evidence, Outcome, Residual, RunKind, Verdict,
};
use crate::json::{self, Json};
use crate::passes::{Pass, PassOutput};
use crate::snapshot::{
    Acceptance, CANONICAL_FORM_VERSION, IR_SCHEMA_VERSION, SEMANTICS_VERSION, Snapshot,
};
use crate::vocabulary;

/// What the driver of the pipeline measured about its build and its run.
/// The gate adds the names of the environment variables of the process
/// itself; it never reads their values (EV-07).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnvironmentInput {
    /// The commit of the compiler.
    pub commit: String,
    /// The operating system.
    pub os: String,
    /// The processor.
    pub cpu: String,
    /// The memory of the host.
    pub ram: String,
    /// The version of the compiler.
    pub compiler_version: String,
    /// The version of the runtime the compiler targets.
    pub runtime_version: String,
    /// The LLVM patch of the build.
    pub llvm_patch: String,
    /// The version of Inkwell of the build.
    pub inkwell_version: String,
    /// The features of Inkwell of the build.
    pub inkwell_features: Vec<String>,
    /// The options of the compiler run, in the order of the command line.
    pub flags: Vec<String>,
    /// The command line of the compiler run.
    pub exact_command: String,
}

/// The outcome of one transaction, with its record.
#[derive(Debug)]
pub struct Transaction {
    /// The verdict of the checker.
    pub verdict: Verdict,
    /// The reason of the verdict, when it is not PASS.
    pub reason: Option<String>,
    /// The path of `evidence.json`.
    pub record_path: PathBuf,
    /// The record.
    pub evidence: Evidence,
    /// The new accepted snapshot, only when the verdict is PASS.
    pub accepted: Option<Snapshot>,
}

impl Transaction {
    /// Whether the candidate became the accepted snapshot.
    #[must_use]
    pub fn is_accepted(&self) -> bool {
        self.accepted.is_some()
    }
}

/// A refusal of the gate before or around a run.
#[derive(Debug)]
pub enum GateError {
    /// The versions of the contract differ from those of the snapshot
    /// (PRE-05); the pass did not run.
    Versions {
        /// The versions of the contract.
        contract: String,
        /// The versions of the snapshot.
        snapshot: String,
    },
    /// A file of the run directory could not be written.
    Io { path: PathBuf, message: String },
    /// The record the gate wrote does not validate: the gate fails closed.
    Evidence(String),
}

impl std::fmt::Display for GateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Versions { contract, snapshot } => write!(
                f,
                "the contract is written for `{contract}` and the snapshot is `{snapshot}`"
            ),
            Self::Io { path, message } => write!(f, "{}: {message}", path.display()),
            Self::Evidence(message) => write!(f, "the evidence record is invalid: {message}"),
        }
    }
}

impl std::error::Error for GateError {}

enum PassRun {
    Returned(PassOutput),
    Aborted,
    OverLimit,
}

/// Runs the pass and applies G-04: a panic is caught and a run longer than
/// the limit of the contract is refused. The time is wall-clock time, an
/// upper bound of the CPU time of the pass; a pass that never returns is
/// not interrupted (a bound of this version).
fn invoke(pass: &dyn Pass, input: &Module, context: &Context, limits: &Limits) -> PassRun {
    let start = Instant::now();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        pass.run(input, context, limits)
    }));
    let elapsed = start.elapsed();
    match result {
        Ok(output) if elapsed <= Duration::from_millis(limits.pass_cpu_ms as u64) => {
            PassRun::Returned(output)
        }
        Ok(_) => PassRun::OverLimit,
        Err(_) => PassRun::Aborted,
    }
}

/// What a run leaves besides the record.
struct Artifacts {
    candidate: Snapshot,
    acceptance: Option<Acceptance>,
    semantic_failure: Option<checker::SemanticFailure>,
}

/// The parts of a record that change from one run to the next.
struct RecordParts {
    output: Option<Json>,
    claims: Option<Json>,
    checks: Vec<CheckEntry>,
    verdict: Outcome,
    residual: Vec<Residual>,
}

/// The gate of one compilation: one context, one build directory, one kind
/// of run.
pub struct Gate {
    context: Context,
    build_dir: PathBuf,
    run_kind: RunKind,
    environment: EnvironmentInput,
}

impl Gate {
    /// A gate that writes its records under
    /// `<build directory>/verified-opt/`.
    pub fn new(
        context: Context,
        build_dir: impl Into<PathBuf>,
        run_kind: RunKind,
        environment: EnvironmentInput,
    ) -> Self {
        Self {
            context,
            build_dir: build_dir.into(),
            run_kind,
            environment,
        }
    }

    /// The context every pass and the checker receive.
    #[must_use]
    pub fn context(&self) -> &Context {
        &self.context
    }

    /// Runs one transaction. The accepted snapshot is read only; the
    /// candidate of the pass becomes the new accepted snapshot only through
    /// the acceptance of the checker (G-06).
    pub fn run(
        &self,
        accepted: &Snapshot,
        contract: &Contract,
        pass: &dyn Pass,
    ) -> Result<Transaction, GateError> {
        // PRE-05: the versions agree, else the pass does not run.
        let versions_agree = contract.ir_schema_version() == IR_SCHEMA_VERSION
            && contract.semantics_version() == SEMANTICS_VERSION
            && contract.canonical_form_version() == CANONICAL_FORM_VERSION;
        if !versions_agree {
            return Err(GateError::Versions {
                contract: format!(
                    "{}/{}/{}",
                    contract.ir_schema_version(),
                    contract.semantics_version(),
                    contract.canonical_form_version()
                ),
                snapshot: format!(
                    "{IR_SCHEMA_VERSION}/{SEMANTICS_VERSION}/{CANONICAL_FORM_VERSION}"
                ),
            });
        }
        let input = accepted.module();
        let limits = contract.limits();
        // PRE-03: every declared precondition holds on the input.
        for condition in contract.preconditions() {
            match condition.evaluate(input, None) {
                Ok(true) => {}
                Ok(false) => {
                    return self.not_run(
                        contract,
                        accepted,
                        "precondition-false",
                        "a precondition of the contract does not hold on the input",
                    );
                }
                Err(message) => return self.not_run(contract, accepted, "not-run", &message),
            }
        }
        // CT-05: a construct outside the supported subset is not transformed.
        let (families, types) = vocabulary::outside_subset(
            input,
            contract.supported_families(),
            contract.supported_types(),
        );
        if !families.is_empty() || !types.is_empty() {
            let outside = families
                .iter()
                .chain(types.iter())
                .copied()
                .collect::<Vec<_>>()
                .join(", ");
            return self.not_run(
                contract,
                accepted,
                "unsupported-construct",
                &format!("the input uses {outside}, outside the supported subset of the pass"),
            );
        }
        // G-04: the pass runs, and its abnormal ends are caught.
        let output = match invoke(pass, input, &self.context, &limits) {
            PassRun::Returned(output) => output,
            PassRun::Aborted => {
                return self.not_run(
                    contract,
                    accepted,
                    "pass-aborted",
                    "the pass panicked before it returned",
                );
            }
            PassRun::OverLimit => {
                return self.not_run(
                    contract,
                    accepted,
                    "pass-limit-exceeded",
                    &format!("the pass ran longer than {} ms", limits.pass_cpu_ms),
                );
            }
        };
        // Everything the pass produced is untrusted input: the claims go
        // through the trusted parser before anyone reads them.
        let claims = match output.claims.write() {
            Ok(text) => match json::parse(&text) {
                Ok(claims) => claims,
                Err(error) => {
                    return self.not_run(
                        contract,
                        accepted,
                        "evidence-malformed",
                        &format!("the claims are not JSON: {error}"),
                    );
                }
            },
            Err(error) => {
                return self.not_run(
                    contract,
                    accepted,
                    "evidence-malformed",
                    &format!("the claims do not serialize: {error}"),
                );
            }
        };
        if claims.depth() > limits.checker_recursion_depth as usize {
            return self.not_run(
                contract,
                accepted,
                "resource-limit",
                &format!(
                    "the claims nest deeper than {} levels",
                    limits.checker_recursion_depth
                ),
            );
        }
        // POST-08: the second run of the probe, when the contract asks for it.
        let second = if contract.determinism_probe(self.run_kind) {
            match invoke(pass, input, &self.context, &limits) {
                PassRun::Returned(output) => Some(output.candidate),
                PassRun::Aborted => {
                    return self.not_run(
                        contract,
                        accepted,
                        "pass-aborted",
                        "the pass panicked before it returned, on its second run",
                    );
                }
                PassRun::OverLimit => {
                    return self.not_run(
                        contract,
                        accepted,
                        "pass-limit-exceeded",
                        &format!(
                            "the second run of the pass ran longer than {} ms",
                            limits.pass_cpu_ms
                        ),
                    );
                }
            }
        } else {
            None
        };
        let candidate = Snapshot::of(output.candidate);
        let report = checker::check(
            input,
            candidate.module(),
            contract,
            &self.context,
            &claims,
            Probe {
                run_kind: self.run_kind,
                second_candidate: second.as_ref(),
            },
        );
        let evidence = self.evidence(
            contract,
            accepted,
            RecordParts {
                output: Some(candidate.record()),
                claims: Some(claims),
                checks: report.entries,
                verdict: report.verdict,
                residual: report.residual,
            },
        );
        self.persist(
            contract,
            accepted,
            evidence,
            Some(Artifacts {
                candidate,
                acceptance: report.acceptance,
                semantic_failure: report.semantic_failure,
            }),
        )
    }

    /// The record of a run whose checker did not run: one entry, for
    /// `integrity`, INCONCLUSIVE with the reason of the cause (EV-02).
    fn not_run(
        &self,
        contract: &Contract,
        accepted: &Snapshot,
        reason: &str,
        diagnostic: &str,
    ) -> Result<Transaction, GateError> {
        let evidence = self.not_run_record(contract, accepted, reason, diagnostic);
        self.persist(contract, accepted, evidence, None)
    }

    fn not_run_record(
        &self,
        contract: &Contract,
        accepted: &Snapshot,
        reason: &str,
        diagnostic: &str,
    ) -> Evidence {
        let checks = vec![CheckEntry::not_passed(
            "integrity",
            "integrity",
            Outcome::Inconclusive,
            reason,
            diagnostic,
            Vec::new(),
        )];
        let residual = vec![Residual {
            kind: "skipped-construct".to_owned(),
            text: format!("the checker did not run: {diagnostic}"),
        }];
        self.evidence(
            contract,
            accepted,
            RecordParts {
                output: None,
                claims: None,
                checks,
                verdict: Outcome::Inconclusive,
                residual,
            },
        )
    }

    fn evidence(&self, contract: &Contract, accepted: &Snapshot, parts: RecordParts) -> Evidence {
        Evidence {
            run_kind: self.run_kind,
            pass_id: contract.id().to_owned(),
            pass_version: contract.version().to_owned(),
            contract_digest: contract.digest().to_owned(),
            input: accepted.record(),
            output: parts.output,
            context: self.context.to_json(),
            claims: parts.claims,
            limits: contract.limits().to_json(),
            checks: parts.checks,
            verdict: parts.verdict,
            environment: self.environment_json(accepted.digest()),
            residual_trusted: parts.residual,
        }
    }

    /// The `environment` of the record (section 5.6).
    fn environment_json(&self, input_digest: &str) -> Json {
        let mut names = std::env::vars_os()
            .filter_map(|(name, _)| name.into_string().ok())
            .filter(|name| !name.contains('='))
            .collect::<Vec<_>>();
        names.sort();
        names.dedup();
        let input = &self.environment;
        let value_of = |name: &str| -> Json {
            match name {
                "inkwell_features" => Json::strings(&input.inkwell_features),
                "flags" => Json::strings(&input.flags),
                "environment_variables" => Json::strings(&names),
                "commit" => Json::string(&input.commit),
                "os" => Json::string(&input.os),
                "cpu" => Json::string(&input.cpu),
                "ram" => Json::string(&input.ram),
                "compiler_version" => Json::string(&input.compiler_version),
                "runtime_version" => Json::string(&input.runtime_version),
                "llvm_patch" => Json::string(&input.llvm_patch),
                "inkwell_version" => Json::string(&input.inkwell_version),
                "input_hash" => Json::string(input_digest),
                "exact_command" => Json::string(&input.exact_command),
                _ => unreachable!("the member is one of the thirteen"),
            }
        };
        let mut members = vec![(
            "checker",
            Json::object(vec![
                ("id", Json::string(CHECKER_ID)),
                ("version", Json::string(CHECKER_VERSION)),
            ]),
        )];
        for name in ENVIRONMENT_MEMBERS {
            members.push((name, value_of(name)));
        }
        Json::object(members)
    }

    fn run_directory(&self, contract: &Contract, accepted: &Snapshot, last: &str) -> PathBuf {
        self.build_dir
            .join("verified-opt")
            .join(self.run_kind.as_str())
            .join(contract.pass_directory())
            .join(accepted.digest())
            .join(self.context.digest())
            .join(last)
    }

    fn write(&self, path: &Path, bytes: &[u8]) -> Result<(), GateError> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|message| GateError::Io {
                path: parent.to_path_buf(),
                message: message.to_string(),
            })?;
        }
        std::fs::write(path, bytes).map_err(|message| GateError::Io {
            path: path.to_path_buf(),
            message: message.to_string(),
        })
    }

    fn text_of(evidence: &Evidence) -> Result<String, GateError> {
        evidence
            .write()
            .map_err(|error| GateError::Evidence(error.message))
    }

    fn persist(
        &self,
        contract: &Contract,
        accepted: &Snapshot,
        evidence: Evidence,
        artifacts: Option<Artifacts>,
    ) -> Result<Transaction, GateError> {
        let mut artifacts = artifacts;
        let mut run_dir = self.run_directory(
            contract,
            accepted,
            artifacts
                .as_ref()
                .map_or("no-candidate", |run| run.candidate.digest()),
        );
        let mut text = Self::text_of(&evidence)?;
        // EV-09: the size of the record is bounded.
        if text.len() > contract.limits().evidence_bytes as usize {
            let diagnostic = format!(
                "the record has {} bytes, above the limit of the contract ({})",
                text.len(),
                contract.limits().evidence_bytes
            );
            let bounded = self.not_run_record(contract, accepted, "resource-limit", &diagnostic);
            text = Self::text_of(&bounded)?;
            artifacts = None;
            run_dir = self.run_directory(contract, accepted, "no-candidate");
        }
        let evidence = {
            let parsed =
                json::parse(&text).map_err(|error| GateError::Evidence(error.to_string()))?;
            Evidence::from_json(&parsed, contract).map_err(GateError::Evidence)?
        };
        let record_path = run_dir.join("evidence.json");
        self.write(&record_path, text.as_bytes())?;
        if evidence.verdict != Outcome::Pass {
            // The failure artifacts of the run (EV-11).
            self.write(
                &run_dir.join("input.tir"),
                accepted.canonical_form().as_bytes(),
            )?;
            if let Some(run) = &artifacts {
                self.write(
                    &run_dir.join("candidate.tir"),
                    run.candidate.canonical_form().as_bytes(),
                )?;
            }
            if let Some(failure) = artifacts
                .as_ref()
                .and_then(|run| run.semantic_failure.as_ref())
            {
                let directory = run_dir.join("artifacts").join("counterexample");
                self.write(
                    &directory.join("input.tir"),
                    accepted.canonical_form().as_bytes(),
                )?;
                if let Some(run) = &artifacts {
                    self.write(
                        &directory.join("candidate.tir"),
                        run.candidate.canonical_form().as_bytes(),
                    )?;
                }
                let distinguishing = Json::object(vec![
                    ("position", Json::string(&failure.position)),
                    ("claimed", Json::string(&failure.claimed)),
                    ("computed", Json::string(&failure.computed)),
                ])
                .write()
                .map_err(|error| GateError::Evidence(error.message))?;
                self.write(
                    &directory.join("distinguishing-input.json"),
                    distinguishing.as_bytes(),
                )?;
            }
        }
        // The verdict is applied only now: PASS installs the candidate behind
        // the acceptance of the checker; anything else keeps the input.
        let accepted_new = match artifacts {
            Some(run) if evidence.verdict == Outcome::Pass => match run.acceptance {
                Some(acceptance) if acceptance.candidate_digest() == run.candidate.digest() => {
                    Some(Snapshot::from_candidate(
                        run.candidate.into_module(),
                        &acceptance,
                    ))
                }
                _ => None,
            },
            _ => None,
        };
        let reason = evidence
            .checks
            .iter()
            .find(|entry| entry.outcome != Outcome::Pass)
            .and_then(|entry| entry.reason.clone());
        Ok(Transaction {
            verdict: evidence.verdict,
            reason,
            record_path,
            evidence,
            accepted: accepted_new,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::time::Duration;

    use azro_ir::{Module, Op, SourceLoc};

    use super::{EnvironmentInput, Gate, GateError};
    use crate::contract::{Context, Contract, Limits};
    use crate::evidence::{Outcome, RunKind};
    use crate::json::Json;
    use crate::passes::{ConstFold, Pass, PassOutput};
    use crate::snapshot::Snapshot;
    use crate::test_support;

    fn context() -> Context {
        Context::new(
            "x86_64-unknown-linux-gnu".to_owned(),
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
                .to_owned(),
            "none".to_owned(),
            "azro_abi_version_1".to_owned(),
            "azro-object-model/1".to_owned(),
            [
                "not-linked".to_owned(),
                "none".to_owned(),
                "none".to_owned(),
            ],
        )
        .expect("a context")
    }

    fn environment() -> EnvironmentInput {
        EnvironmentInput {
            commit: "0000000000000000000000000000000000000000".to_owned(),
            os: "linux".to_owned(),
            cpu: "test-cpu".to_owned(),
            ram: "0".to_owned(),
            compiler_version: "0.1.0".to_owned(),
            runtime_version: "azro-runtime/1".to_owned(),
            llvm_patch: "23.1.0".to_owned(),
            inkwell_version: "0.11.0".to_owned(),
            inkwell_features: vec!["llvm23-1".to_owned()],
            flags: Vec::new(),
            exact_command: "cargo test -p azro-opt".to_owned(),
        }
    }

    fn build_dir(name: &str) -> std::path::PathBuf {
        let path =
            std::env::temp_dir().join(format!("azro-opt-gate-tests/{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a build directory");
        path
    }

    fn gate(name: &str, kind: RunKind) -> Gate {
        Gate::new(context(), build_dir(name), kind, environment())
    }

    fn accepted() -> Snapshot {
        Snapshot::from_frontend(test_support::sum_module()).expect("a valid module")
    }

    fn contract() -> Contract {
        ConstFold::new().contract()
    }

    fn contract_with(edit: impl FnOnce(&mut Json)) -> Contract {
        let mut value = crate::json::parse(ConstFold::CONTRACT).expect("the contract is JSON");
        edit(&mut value);
        let text = value.write().expect("the contract stays JSON");
        Contract::from_bytes(text.as_bytes()).expect("a contract")
    }

    /// A pass that folds, then lets a test change what it returns.
    struct Then<F: Fn(&mut PassOutput)>(F);

    impl<F: Fn(&mut PassOutput)> Pass for Then<F> {
        fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
            let mut output = ConstFold::new().run(input, context, limits);
            (self.0)(&mut output);
            output
        }

        fn contract_bytes(&self) -> &[u8] {
            ConstFold::CONTRACT.as_bytes()
        }
    }

    struct Panicking;

    impl Pass for Panicking {
        fn run(&self, _: &Module, _: &Context, _: &Limits) -> PassOutput {
            panic!("the pass is broken")
        }

        fn contract_bytes(&self) -> &[u8] {
            ConstFold::CONTRACT.as_bytes()
        }
    }

    struct Sleepy;

    impl Pass for Sleepy {
        fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
            std::thread::sleep(Duration::from_millis(20));
            ConstFold::new().run(input, context, limits)
        }

        fn contract_bytes(&self) -> &[u8] {
            ConstFold::CONTRACT.as_bytes()
        }
    }

    /// Counts its runs.
    struct Counting(Cell<usize>);

    impl Pass for Counting {
        fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
            self.0.set(self.0.get() + 1);
            ConstFold::new().run(input, context, limits)
        }

        fn contract_bytes(&self) -> &[u8] {
            ConstFold::CONTRACT.as_bytes()
        }
    }

    /// Returns another candidate on its second run.
    struct FlipFlop(Cell<usize>);

    impl Pass for FlipFlop {
        fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
            let mut output = ConstFold::new().run(input, context, limits);
            let run = self.0.get();
            self.0.set(run + 1);
            if run == 1 {
                output.candidate.functions[0].blocks[0].instrs[0].op = Op::ConstInt(7);
            }
            output
        }

        fn contract_bytes(&self) -> &[u8] {
            ConstFold::CONTRACT.as_bytes()
        }
    }

    fn set(contract: &mut Json, member: &str, name: &str, value: Json) {
        *contract
            .get_mut(member)
            .and_then(|limits| limits.get_mut(name))
            .expect("a member of the contract") = value;
    }

    #[test]
    fn a_correct_candidate_is_accepted_and_recorded() {
        let gate = gate("accepted", RunKind::Validation);
        let accepted = accepted();
        let before = accepted.digest().to_owned();
        let transaction = gate
            .run(&accepted, &contract(), &ConstFold::new())
            .expect("a transaction");
        assert_eq!(
            transaction.verdict,
            Outcome::Pass,
            "{:?}",
            transaction.reason
        );
        let new = transaction
            .accepted
            .as_ref()
            .expect("the candidate is accepted");
        assert_ne!(new.digest(), before);
        assert_eq!(accepted.digest(), before);
        assert!(matches!(
            new.module().functions[0].blocks[0].instrs[2].op,
            Op::ConstInt(3)
        ));
        let steps = transaction
            .evidence
            .claims
            .as_ref()
            .expect("claims")
            .as_object()
            .expect("an object")[..]
            .iter()
            .find(|(name, _)| name == "witness")
            .and_then(|(_, witness)| witness.get("steps"))
            .and_then(Json::as_array)
            .expect("the steps of the witness");
        assert_eq!(steps.len(), 1);
        let text = std::fs::read_to_string(&transaction.record_path).expect("the record");
        assert!(text.contains("\"verdict\":\"PASS\""));
        let path = &transaction.record_path;
        // The comparison is by path components, not by the text of the path:
        // a separator is `/` on Linux and `\` on Windows (the mirror runs both).
        let expected = std::path::PathBuf::from("verified-opt")
            .join("validation")
            .join("azro.const-fold@1.0.0")
            .join(&before)
            .join(context().digest())
            .join(new.digest())
            .join("evidence.json");
        assert!(path.ends_with(&expected), "{}", path.display());
    }

    #[test]
    fn the_record_is_reproducible() {
        let first = gate("repro-a", RunKind::Validation)
            .run(&accepted(), &contract(), &ConstFold::new())
            .expect("a transaction");
        let second = gate("repro-b", RunKind::Validation)
            .run(&accepted(), &contract(), &ConstFold::new())
            .expect("a transaction");
        let a = std::fs::read_to_string(first.record_path).expect("the record");
        let b = std::fs::read_to_string(second.record_path).expect("the record");
        assert_eq!(a, b);
        assert_eq!(first.evidence, second.evidence);
    }

    #[test]
    fn a_tampered_candidate_is_rejected_and_keeps_the_input() {
        let gate = gate("tampered", RunKind::Validation);
        let accepted = accepted();
        let transaction = gate
            .run(
                &accepted,
                &contract(),
                &Then(|output| {
                    output.candidate.functions[0].blocks[0].instrs[2].op = Op::ConstInt(4);
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
        assert!(transaction.accepted.is_none());
        assert!(matches!(
            accepted.module().functions[0].blocks[0].instrs[2].op,
            Op::Binary {
                op: azro_ir::BinaryOp::IAdd,
                ..
            }
        ));
        let directory = transaction.record_path.parent().expect("a directory");
        assert!(directory.join("input.tir").is_file());
        assert!(directory.join("candidate.tir").is_file());
        assert!(!directory.join("artifacts").exists());
    }

    #[test]
    fn a_lying_witness_produces_the_counterexample_artifact() {
        let gate = gate("lying", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    let steps = output
                        .claims
                        .get_mut("witness")
                        .and_then(|witness| witness.get_mut("steps"))
                        .and_then(Json::as_array_mut)
                        .expect("the steps");
                    steps[0]
                        .get_mut("value")
                        .expect("a value")
                        .clone_from(&Json::Int(4));
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("witness-invalid"));
        let directory = transaction.record_path.parent().expect("a directory");
        let distinguishing = std::fs::read_to_string(
            directory
                .join("artifacts")
                .join("counterexample")
                .join("distinguishing-input.json"),
        )
        .expect("the counterexample");
        assert!(distinguishing.contains("/entry/2"), "{distinguishing}");
        assert!(distinguishing.contains("const.int"));
    }

    #[test]
    fn a_panicking_pass_is_inconclusive_and_the_input_survives() {
        // The panic message the test harness prints is expected.
        let gate = gate("panicking", RunKind::Compile);
        let accepted = accepted();
        let transaction = gate
            .run(&accepted, &contract(), &Panicking)
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Inconclusive);
        assert_eq!(transaction.reason.as_deref(), Some("pass-aborted"));
        assert!(transaction.accepted.is_none());
        assert!(transaction.evidence.claims.is_none());
        assert!(transaction.evidence.output.is_none());
        assert!(
            transaction
                .record_path
                .ends_with(std::path::Path::new("no-candidate/evidence.json")),
            "{}",
            transaction.record_path.display()
        );
        assert!(matches!(
            accepted.module().functions[0].blocks[0].instrs[2].op,
            Op::Binary {
                op: azro_ir::BinaryOp::IAdd,
                ..
            }
        ));
    }

    #[test]
    fn a_pass_cannot_write_the_verdict() {
        let gate = gate("forged", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    output.claims = Json::object(vec![
                        ("strategy", Json::string("certificate")),
                        ("verdict", Json::string("PASS")),
                    ]);
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("evidence-forged"));
    }

    #[test]
    fn a_wrong_input_digest_in_the_claims_is_a_binding_mismatch() {
        let gate = gate("binding", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    if let Json::Object(members) = &mut output.claims {
                        members.push(("input_digest".to_owned(), Json::string("0".repeat(64))));
                    }
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("binding-mismatch"));
    }

    #[test]
    fn an_invented_location_is_refused() {
        let gate = gate("location", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    output.candidate.functions[0].blocks[0].instrs[2].loc = SourceLoc::new(42, 7);
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("location-invented"));
    }

    #[test]
    fn a_broken_candidate_is_refused() {
        let gate = gate("broken", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    output.candidate.functions[0].blocks[0].instrs[0].result =
                        Some(test_support::value("moved"));
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert!(matches!(
            transaction.reason.as_deref(),
            Some("invariant-violated" | "witness-invalid")
        ));
        assert!(transaction.accepted.is_none());
    }

    #[test]
    fn a_module_outside_the_subset_does_not_reach_the_pass() {
        let gate = gate("subset", RunKind::Validation);
        let contract = contract_with(|value| {
            let families = value
                .get_mut("supported_subset")
                .and_then(|subset| subset.get_mut("families"))
                .and_then(Json::as_array_mut)
                .expect("the families");
            families.retain(|family| family.as_str() != Some("integer-arithmetic"));
        });
        let counting = Counting(Cell::new(0));
        let transaction = gate
            .run(&accepted(), &contract, &counting)
            .expect("a transaction");
        assert_eq!(counting.0.get(), 0);
        assert_eq!(transaction.verdict, Outcome::Inconclusive);
        assert_eq!(transaction.reason.as_deref(), Some("unsupported-construct"));
        assert!(
            transaction
                .record_path
                .ends_with(std::path::Path::new("no-candidate/evidence.json")),
            "{}",
            transaction.record_path.display()
        );
    }

    #[test]
    fn a_false_precondition_does_not_invoke_the_pass() {
        let gate = gate("precondition", RunKind::Compile);
        let contract = contract_with(|value| {
            value
                .get_mut("preconditions")
                .and_then(Json::as_array_mut)
                .expect("the preconditions")
                .push(Json::object(vec![
                    ("name", Json::string("count")),
                    (
                        "args",
                        Json::Array(vec![
                            Json::string("constants"),
                            Json::string(">"),
                            Json::string("100"),
                        ]),
                    ),
                ]));
        });
        let counting = Counting(Cell::new(0));
        let transaction = gate
            .run(&accepted(), &contract, &counting)
            .expect("a transaction");
        assert_eq!(counting.0.get(), 0);
        assert_eq!(transaction.verdict, Outcome::Inconclusive);
        assert_eq!(transaction.reason.as_deref(), Some("precondition-false"));
    }

    #[test]
    fn the_determinism_probe_runs_the_pass_twice_in_a_validation_run() {
        let gate = gate("probe", RunKind::Validation);
        let counting = Counting(Cell::new(0));
        let transaction = gate
            .run(&accepted(), &contract(), &counting)
            .expect("a transaction");
        assert_eq!(counting.0.get(), 2);
        assert_eq!(transaction.verdict, Outcome::Pass);
        let flip_gate = self::gate("probe-flip", RunKind::Validation);
        let transaction = flip_gate
            .run(&accepted(), &contract(), &FlipFlop(Cell::new(0)))
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("nondeterministic-pass"));
        assert!(transaction.accepted.is_none());
    }

    #[test]
    fn a_compile_run_has_no_probe() {
        let gate = gate("compile-probe", RunKind::Compile);
        let counting = Counting(Cell::new(0));
        let transaction = gate
            .run(&accepted(), &contract(), &counting)
            .expect("a transaction");
        assert_eq!(counting.0.get(), 1);
        assert_eq!(transaction.verdict, Outcome::Pass);
    }

    #[test]
    fn an_oversized_record_is_replaced_by_a_bounded_one() {
        let gate = gate("oversized", RunKind::Validation);
        let contract = contract_with(|value| {
            set(value, "limits", "evidence_bytes", Json::Int(200));
        });
        let transaction = gate
            .run(&accepted(), &contract, &ConstFold::new())
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Inconclusive);
        assert_eq!(transaction.reason.as_deref(), Some("resource-limit"));
        assert!(transaction.accepted.is_none());
        let text = std::fs::read_to_string(&transaction.record_path).expect("the record");
        assert!(text.contains("resource-limit"), "{text}");
        assert!(transaction.evidence.claims.is_none());
    }

    #[test]
    fn a_slow_pass_is_refused() {
        let gate = gate("slow", RunKind::Compile);
        let contract = contract_with(|value| {
            set(value, "limits", "pass_cpu_ms", Json::Int(5));
        });
        let transaction = gate
            .run(&accepted(), &contract, &Sleepy)
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Inconclusive);
        assert_eq!(transaction.reason.as_deref(), Some("pass-limit-exceeded"));
        assert!(transaction.accepted.is_none());
    }

    #[test]
    fn a_contract_of_another_semantics_does_not_run() {
        let gate = gate("versions", RunKind::Compile);
        let contract = contract_with(|value| {
            *value.get_mut("semantics_version").expect("the member") =
                Json::string("azro-semantics-slice0/2");
        });
        let counting = Counting(Cell::new(0));
        let error = gate
            .run(&accepted(), &contract, &counting)
            .expect_err("the versions differ");
        assert!(matches!(error, GateError::Versions { .. }));
        assert!(error.to_string().contains("azro-semantics-slice0/2"));
        assert_eq!(counting.0.get(), 0);
    }

    #[test]
    fn a_claim_of_another_context_is_a_binding_mismatch() {
        let gate = gate("context", RunKind::Validation);
        let transaction = gate
            .run(
                &accepted(),
                &contract(),
                &Then(|output| {
                    *output.claims.get_mut("context_digest").expect("the member") =
                        Json::string("f".repeat(64));
                }),
            )
            .expect("a transaction");
        assert_eq!(transaction.verdict, Outcome::Fail);
        assert_eq!(transaction.reason.as_deref(), Some("binding-mismatch"));
    }
}
