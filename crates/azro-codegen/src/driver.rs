//! The pipeline driver of the AOT path (card AZ-0061): the typed phase
//! graph from a Typed IR module to an executable, with the Verified
//! Optimization Layer between the structural verifier of the Typed IR and
//! the lowering. The lowering itself is the slice-0 path of AZ-0023
//! ([`crate::compile`]); the driver only calls it and records its stages.
//!
//! Every phase has a typed input and output, a version, the digest of its
//! input and of its output and a status. A phase that fails leaves the
//! failure artifacts of the stages before it in the output directory.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use azro_opt::contract::Context;
use azro_opt::evidence::RunKind;
use azro_opt::gate::{EnvironmentInput, Gate};
use azro_opt::passes::{ConstFold, Pass};
use azro_opt::sha256::sha256_hex;
use azro_opt::snapshot::Snapshot;

use crate::abi::ABI_VERSION_SYMBOL;
use crate::compile::{DEFAULT_PIPELINE, compile_slice_observed, native_target};
use crate::link;
use crate::{CodegenError, CompileOptions, LoweringError, Optimization};

/// The phases of the graph, in the order the driver runs them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseId {
    /// The structural verifier of the Typed IR on the module of the frontend.
    TypedIrVerify,
    /// The transactions of the Verified Optimization Layer.
    VerifiedOpt,
    /// The lowering of the accepted Typed IR to LLVM IR.
    LlvmLower,
    /// The LLVM verifier on the module as lowered.
    LlvmVerifyBefore,
    /// The default pipeline of the new pass manager.
    LlvmOptimize,
    /// The LLVM verifier on the module after the pipeline.
    LlvmVerifyAfter,
    /// The emission of the object file.
    ObjectEmit,
    /// The link with the static library of the runtime.
    Link,
}

impl PhaseId {
    /// Every phase, in order.
    pub const ALL: [PhaseId; 8] = [
        PhaseId::TypedIrVerify,
        PhaseId::VerifiedOpt,
        PhaseId::LlvmLower,
        PhaseId::LlvmVerifyBefore,
        PhaseId::LlvmOptimize,
        PhaseId::LlvmVerifyAfter,
        PhaseId::ObjectEmit,
        PhaseId::Link,
    ];

    /// The name of the phase in the report.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            PhaseId::TypedIrVerify => "typed-ir-verify",
            PhaseId::VerifiedOpt => "verified-opt",
            PhaseId::LlvmLower => "llvm-lower",
            PhaseId::LlvmVerifyBefore => "llvm-verify-before",
            PhaseId::LlvmOptimize => "llvm-optimize",
            PhaseId::LlvmVerifyAfter => "llvm-verify-after",
            PhaseId::ObjectEmit => "object-emit",
            PhaseId::Link => "link",
        }
    }
}

/// How a phase ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseStatus {
    /// The phase produced its output.
    Done,
    /// The phase had nothing to do or its output was not applied; the
    /// pipeline continues with the input of the phase.
    Skipped,
    /// The phase refused; the pipeline stops here.
    Failed,
}

/// The record of one phase: its version, its digests and how it ended.
#[derive(Debug, Clone)]
pub struct PhaseRecord {
    /// The phase.
    pub id: PhaseId,
    /// The version of the component that ran the phase.
    pub version: String,
    /// How the phase ended.
    pub status: PhaseStatus,
    /// The SHA-256 digest of the canonical input of the phase.
    pub input_digest: Option<String>,
    /// The SHA-256 digest of the canonical output of the phase.
    pub output_digest: Option<String>,
    /// How long the phase ran.
    pub duration: Duration,
    /// Why the phase was skipped or failed; empty when it ran.
    pub detail: String,
}

/// The report of one compilation: the phase graph and what it left behind.
#[derive(Debug)]
pub struct PipelineReport {
    /// One record per phase the driver reached, in order.
    pub phases: Vec<PhaseRecord>,
    /// The evidence records of the transactions of the Verified
    /// Optimization Layer.
    pub evidence: Vec<PathBuf>,
    /// The executable, when the link succeeded.
    pub executable: Option<PathBuf>,
    /// The version of LLVM the driver used.
    pub llvm_version: String,
}

impl PipelineReport {
    /// The record of one phase.
    #[must_use]
    pub fn phase(&self, id: PhaseId) -> Option<&PhaseRecord> {
        self.phases.iter().find(|record| record.id == id)
    }

    /// The first phase that failed.
    #[must_use]
    pub fn failed(&self) -> Option<&PhaseRecord> {
        self.phases
            .iter()
            .find(|record| record.status == PhaseStatus::Failed)
    }
}

/// The options of the driver.
pub struct DriverOptions {
    /// The LLVM pipeline: the default pipeline, or none.
    pub optimization: Optimization,
    /// Where the driver writes its files.
    pub out_dir: PathBuf,
    /// The stem of the object and of the executable.
    pub stem: String,
    /// The static library of the runtime; located automatically when absent.
    pub runtime_staticlib: Option<PathBuf>,
    /// The transactions of the Verified Optimization Layer, in order.
    pub passes: Vec<Box<dyn Pass>>,
    /// The LLVM target triple of the target of the object; absent, the
    /// default, the target is the host. It is handed to
    /// [`CompileOptions::target_triple`](crate::CompileOptions::target_triple),
    /// and the context of the transactions carries the triple and the data
    /// layout of the same target.
    pub target_triple: Option<String>,
}

/// The options print the identifiers of their transactions, never the
/// transactions themselves: a pass is a trait object without `Debug`.
impl std::fmt::Debug for DriverOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DriverOptions")
            .field("optimization", &self.optimization)
            .field("out_dir", &self.out_dir)
            .field("stem", &self.stem)
            .field("runtime_staticlib", &self.runtime_staticlib)
            .field(
                "passes",
                &self
                    .passes
                    .iter()
                    .map(|pass| pass.contract().id().to_owned())
                    .collect::<Vec<String>>(),
            )
            .field("target_triple", &self.target_triple)
            .finish()
    }
}

impl DriverOptions {
    /// The default driver: the default LLVM pipeline and `azro.const-fold`.
    /// The target is the host.
    pub fn new(out_dir: impl Into<PathBuf>, stem: impl Into<String>) -> Self {
        Self {
            optimization: Optimization::Default,
            out_dir: out_dir.into(),
            stem: stem.into(),
            runtime_staticlib: None,
            passes: vec![Box::new(ConstFold::new())],
            target_triple: None,
        }
    }

    /// The driver without the layer and without the LLVM pipeline: the
    /// verifications still run.
    pub fn without_optimization(out_dir: impl Into<PathBuf>, stem: impl Into<String>) -> Self {
        Self {
            optimization: Optimization::None,
            passes: Vec::new(),
            ..Self::new(out_dir, stem)
        }
    }
}

fn environment() -> EnvironmentInput {
    let (major, minor, patch) = inkwell::support::get_llvm_version();
    let args = std::env::args().collect::<Vec<_>>();
    EnvironmentInput {
        commit: std::env::var("AZRO_COMMIT").unwrap_or_else(|_| "unknown".to_owned()),
        os: std::env::consts::OS.to_owned(),
        cpu: first_field("/proc/cpuinfo", "model name")
            .unwrap_or_else(|| std::env::consts::ARCH.to_owned()),
        ram: first_field("/proc/meminfo", "MemTotal").unwrap_or_else(|| "unknown".to_owned()),
        compiler_version: env!("CARGO_PKG_VERSION").to_owned(),
        runtime_version: ABI_VERSION_SYMBOL.to_owned(),
        llvm_patch: format!("{major}.{minor}.{patch}"),
        inkwell_version: "0.11.0".to_owned(),
        inkwell_features: vec!["llvm23-1".to_owned()],
        flags: args.iter().skip(1).cloned().collect(),
        exact_command: args.join(" "),
    }
}

/// The first `name: value` line of a file of the host.
fn first_field(path: &str, name: &str) -> Option<String> {
    let text = std::fs::read_to_string(path).ok()?;
    text.lines()
        .find(|line| line.starts_with(name))
        .map(|line| line.split(':').nth(1).unwrap_or("").trim().to_owned())
}

fn record(
    id: PhaseId,
    version: &str,
    status: PhaseStatus,
    input_digest: Option<String>,
    output_digest: Option<String>,
    duration: Duration,
    detail: &str,
) -> PhaseRecord {
    PhaseRecord {
        id,
        version: version.to_owned(),
        status,
        input_digest,
        output_digest,
        duration,
        detail: detail.to_owned(),
    }
}

/// Runs the transactions on the accepted snapshot and returns the snapshot
/// the lowering receives, with the detail of the phase.
fn verified_optimizations(
    input: &Snapshot,
    options: &DriverOptions,
    report: &mut PipelineReport,
) -> Result<(Snapshot, String), String> {
    if options.passes.is_empty() {
        return Ok((input.clone(), "no transaction registered".to_owned()));
    }
    let (triple, data_layout) = native_target(options.target_triple.as_deref())
        .map_err(|error| format!("the target of the context: {error:?}"))?;
    let context = Context::new(
        triple,
        data_layout,
        "none".to_owned(),
        ABI_VERSION_SYMBOL.to_owned(),
        "azro-object-model/1".to_owned(),
        [
            "not-linked".to_owned(),
            "none".to_owned(),
            "none".to_owned(),
        ],
    )
    .map_err(|error| error.0)?;
    let gate = Gate::new(
        context,
        options.out_dir.clone(),
        RunKind::Compile,
        environment(),
    );
    let mut accepted = input.clone();
    let mut details = Vec::new();
    for pass in &options.passes {
        let id = pass.contract().id().to_owned();
        match gate.run(&accepted, &pass.contract(), pass.as_ref()) {
            Ok(transaction) => {
                report.evidence.push(transaction.record_path.clone());
                // The verdict carries the name it has in the record (`PASS`,
                // `FAIL`, `INCONCLUSIVE`), so that a reader of the report and a
                // reader of the evidence read the same word.
                let outcome = match &transaction.reason {
                    Some(reason) => {
                        format!("{} {reason}", transaction.verdict.as_str())
                    }
                    None => transaction.verdict.as_str().to_owned(),
                };
                match transaction.accepted {
                    Some(new) => accepted = new,
                    None => {
                        // Fail closed: the last verified module stays.
                        details.push(format!("{id}: {outcome}"));
                    }
                }
            }
            Err(error) => details.push(format!("{id}: the gate refused the run: {error}")),
        }
    }
    let detail = if details.is_empty() {
        format!("{} transaction(s) applied", options.passes.len())
    } else {
        details.join("; ")
    };
    Ok((accepted, detail))
}

/// Runs the phase graph on one module.
pub fn drive(
    ir: &azro_ir::Module,
    options: &DriverOptions,
) -> Result<PipelineReport, CodegenError> {
    let mut report = PipelineReport {
        phases: Vec::new(),
        evidence: Vec::new(),
        executable: None,
        llvm_version: {
            let (major, minor, patch) = inkwell::support::get_llvm_version();
            format!("{major}.{minor}.{patch}")
        },
    };
    let digest_of =
        |module: &azro_ir::Module| sha256_hex(azro_ir::printer::print_module(module).as_bytes());
    let (major, minor, patch) = inkwell::support::get_llvm_version();

    // Phase 1: the structural verifier of the Typed IR.
    let start = Instant::now();
    let input_digest = digest_of(ir);
    let accepted = match Snapshot::from_frontend(ir.clone()) {
        Ok(snapshot) => snapshot,
        Err(error) => {
            let detail = format!("{} {}: {}", error.id, error.name, error.message);
            report.phases.push(record(
                PhaseId::TypedIrVerify,
                "azro-ir/1",
                PhaseStatus::Failed,
                Some(input_digest),
                None,
                start.elapsed(),
                &detail,
            ));
            return Err(CodegenError::Lowering(LoweringError::TypedIr(detail)));
        }
    };
    let verified_digest = accepted.digest().to_owned();
    report.phases.push(record(
        PhaseId::TypedIrVerify,
        "azro-ir/1",
        PhaseStatus::Done,
        Some(input_digest.clone()),
        Some(verified_digest.clone()),
        start.elapsed(),
        "",
    ));

    // Phase 2: the Verified Optimization Layer.
    let start = Instant::now();
    let (accepted, detail) =
        verified_optimizations(&accepted, options, &mut report).map_err(CodegenError::Emit)?;
    let optimized_digest = accepted.digest().to_owned();
    let status = if optimized_digest == verified_digest {
        PhaseStatus::Skipped
    } else {
        PhaseStatus::Done
    };
    report.phases.push(record(
        PhaseId::VerifiedOpt,
        "azro-opt/1",
        status,
        Some(verified_digest),
        Some(optimized_digest.clone()),
        start.elapsed(),
        &detail,
    ));

    // Phases 3 to 7: the path of AZ-0023, observed stage by stage.
    let compile_options = CompileOptions {
        optimization: options.optimization,
        out_dir: options.out_dir.clone(),
        stem: options.stem.clone(),
        target_triple: options.target_triple.clone(),
    };
    let mut observed: Vec<PhaseRecord> = Vec::new();
    let mut last = Instant::now();
    let mut observer = |stage: &str, text: &str| {
        let now = Instant::now();
        let duration = now.duration_since(last);
        last = now;
        // The digest of the input of a stage: the output of the stage before
        // it, or the digest of the accepted module for the first stage. It is
        // always known here, and `record` takes an `Option` because a phase
        // that fails before it runs has no output.
        let input = Some(
            observed
                .last()
                .and_then(|previous| previous.output_digest.clone())
                .unwrap_or_else(|| optimized_digest.clone()),
        );
        let text_digest = Some(sha256_hex(text.as_bytes()));
        match stage {
            "lowered" => observed.push(record(
                PhaseId::LlvmLower,
                "azro-codegen/1",
                PhaseStatus::Done,
                input,
                text_digest,
                duration,
                "",
            )),
            "verified-before" => observed.push(record(
                PhaseId::LlvmVerifyBefore,
                "llvm-verifier",
                PhaseStatus::Done,
                input,
                text_digest,
                duration,
                "",
            )),
            "optimized" => {
                if options.optimization == Optimization::Default {
                    observed.push(record(
                        PhaseId::LlvmOptimize,
                        DEFAULT_PIPELINE,
                        PhaseStatus::Done,
                        input.clone(),
                        text_digest.clone(),
                        duration,
                        "",
                    ));
                } else {
                    observed.push(record(
                        PhaseId::LlvmOptimize,
                        "none",
                        PhaseStatus::Skipped,
                        input.clone(),
                        input.clone(),
                        Duration::ZERO,
                        "no LLVM pipeline was requested",
                    ));
                }
                observed.push(record(
                    PhaseId::LlvmVerifyAfter,
                    "llvm-verifier",
                    PhaseStatus::Done,
                    input,
                    text_digest,
                    duration,
                    "",
                ));
            }
            "object" => {
                let digest = std::fs::read(text).map(|bytes| sha256_hex(&bytes)).ok();
                observed.push(record(
                    PhaseId::ObjectEmit,
                    &format!("llvm-{major}.{minor}.{patch}"),
                    PhaseStatus::Done,
                    input,
                    digest,
                    duration,
                    "",
                ));
            }
            _ => {}
        }
    };
    // The driver lowers a module of the fixtures, which holds no `mem
    // explicit` function: a form of the explicit domain is refused by the
    // lowering (AZ-0145), which never releases an owner without a plan.
    let compiled = match compile_slice_observed(
        accepted.module(),
        &Default::default(),
        &compile_options,
        &mut observer,
    ) {
        Ok(compiled) => compiled,
        Err(error) => {
            let failed = match &error {
                CodegenError::Lowering(_) => PhaseId::LlvmLower,
                CodegenError::Verify { stage, .. } => match stage {
                    crate::Stage::BeforeOptimization => PhaseId::LlvmVerifyBefore,
                    crate::Stage::AfterOptimization => PhaseId::LlvmVerifyAfter,
                },
                CodegenError::Optimize(_) => PhaseId::LlvmOptimize,
                _ => PhaseId::ObjectEmit,
            };
            let detail = format!("{error:?}");
            observed.push(record(
                failed,
                "",
                PhaseStatus::Failed,
                None,
                None,
                Duration::ZERO,
                &detail,
            ));
            report.phases.extend(observed);
            return Err(error);
        }
    };
    report.phases.extend(observed);

    // Phase 8: the link with the runtime.
    let start = Instant::now();
    let executable = options.out_dir.join(if cfg!(windows) {
        format!("{}.exe", options.stem)
    } else {
        options.stem.clone()
    });
    let runtime = match &options.runtime_staticlib {
        Some(path) => path.clone(),
        None => match link::locate_runtime_staticlib() {
            Ok(path) => path,
            Err(message) => {
                report.phases.push(record(
                    PhaseId::Link,
                    "cc",
                    PhaseStatus::Failed,
                    Some(sha256_hex(
                        &std::fs::read(&compiled.object_path).unwrap_or_default(),
                    )),
                    None,
                    start.elapsed(),
                    &message,
                ));
                return Ok(report);
            }
        },
    };
    let object_digest = sha256_hex(&std::fs::read(&compiled.object_path).unwrap_or_default());
    if let Err(error) = link::link_executable(&compiled.object_path, &runtime, &executable) {
        report.phases.push(record(
            PhaseId::Link,
            "cc",
            PhaseStatus::Failed,
            Some(object_digest),
            None,
            start.elapsed(),
            &format!("{error:?}"),
        ));
        return Ok(report);
    }
    let executable_digest = std::fs::read(&executable)
        .map(|bytes| sha256_hex(&bytes))
        .ok();
    report.phases.push(record(
        PhaseId::Link,
        "cc",
        PhaseStatus::Done,
        Some(object_digest),
        executable_digest,
        start.elapsed(),
        "",
    ));
    report.executable = Some(executable);
    Ok(report)
}
