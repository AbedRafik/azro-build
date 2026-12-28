//! The differential comparison of the AOT pipeline end to end (`llvm23-1`,
//! card AZ-0107, item 2). Every case the driver accepts, the fixtures of
//! [`common::fixtures`], has a recorded run (the `.out` and `.status` files
//! of its corpus case, or the recording of [`common::recorded_case`]) and
//! runs twice: as the executable the driver builds WITHOUT the transaction
//! of the Verified Optimization Layer, and as the executable it builds WITH
//! it. The exit status and the standard output of the two runs must agree
//! with the recorded run and with each other; a difference fails the test
//! naming the case and the three results.
//!
//! The two builds differ in the transaction only: both run `default<O2>`. A
//! witness build, with neither the transaction nor the LLVM pipeline, runs
//! too; its result is printed with the others, so that the log of a
//! difference tells a fault of the transaction from a fault of the LLVM
//! pipeline. The phase records are checked as well: a failed phase, a
//! missing evidence record or a transaction applied where none is
//! registered is a failure of the case.
//!
//! The standard error of a failing binary holds the text of the `.status`
//! file and the complete text of the error as the runtime prints it
//! (`differential.rs`).
//!
//! Artifacts stay under `<profile dir>/azro-driver/<case>/` (the IR files,
//! the object, the executable and `evidence.json` of every build).

#![cfg(feature = "llvm23-1")]

mod common;

use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use azro_codegen::driver::{DriverOptions, PhaseId, PhaseStatus, PipelineReport, drive};
use azro_ir::Module;
use common::{
    Expectation, PROGRAM_LIMIT_SECONDS, STACK_OVERFLOW_ERROR, corpus_dir, fixtures, read_case,
    recorded_case, run_program, runtime_error_text,
};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// `<profile dir>/azro-driver`: four levels above the test executable.
fn artifacts_dir() -> PathBuf {
    let exe = std::env::current_exe().expect("the test executable");
    exe.ancestors()
        .nth(4)
        .expect("the profile directory")
        .join("azro-driver")
}

/// One run of a case: its exit status, its standard output and, for a
/// failing run, its error (the standard error of a binary).
#[derive(Debug, Clone, PartialEq, Eq)]
struct Outcome {
    status: Option<i32>,
    stdout: Vec<u8>,
    error: Option<String>,
}

impl Outcome {
    fn agrees(&self, other: &Outcome) -> bool {
        self.status == other.status && self.stdout == other.stdout
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "exit {:?}, stdout {:?}, error {:?}",
            self.status,
            String::from_utf8_lossy(&self.stdout),
            self.error
        )
    }
}

/// The recorded run of a case: its outcome, and the text of the error its
/// `.status` file records (`None` for a program that ends). A case the corpus
/// does not hold ends with status 0 ([`common::recorded_case`]).
fn recorded_outcome(corpus: &Path, name: &str) -> Result<(Outcome, Option<String>), String> {
    if name == "stack_overflow" {
        let error = STACK_OVERFLOW_ERROR.to_owned();
        let outcome = Outcome {
            status: Some(1),
            stdout: Vec::new(),
            error: Some(error.clone()),
        };
        return Ok((outcome, Some(error)));
    }
    if let Some(recorded) = recorded_case(name) {
        // A case recorded in `common` (the corpus is not written by this
        // crate): the recorded output of a program that ends with status 0.
        let outcome = Outcome {
            status: Some(0),
            stdout: recorded.stdout.to_vec(),
            error: None,
        };
        return Ok((outcome, None));
    }
    let case = read_case(corpus, name)?;
    let corpus_error = match &case.expectation {
        Expectation::Ok => None,
        Expectation::Error(text) => Some(text.clone()),
    };
    // The complete text of the error, as the runtime prints it.
    let error = corpus_error.as_deref().map(runtime_error_text);
    let outcome = Outcome {
        status: Some(i32::from(error.is_some())),
        stdout: case.stdout,
        error: error.map(str::to_owned),
    };
    Ok((outcome, corpus_error))
}

/// Drives the module with `options`, runs the executable and returns how
/// the run ended, with the report of the pipeline.
fn build(module: &Module, options: DriverOptions) -> Result<(Outcome, PipelineReport), String> {
    let report = drive(module, &options).map_err(|error| format!("the driver stops: {error:?}"))?;
    let Some(executable) = report.executable.clone() else {
        let stopped = report
            .phases
            .iter()
            .find(|phase| phase.status == PhaseStatus::Failed)
            .map_or_else(
                || "no phase failed and no executable was produced".to_owned(),
                |phase| format!("{}: {}", phase.id.name(), phase.detail),
            );
        return Err(format!("no executable: {stopped}"));
    };
    let output = run_program(&executable, PROGRAM_LIMIT_SECONDS)
        .map_err(|error| format!("cannot run {}: {error}", executable.display()))?;
    let status = output.status.code();
    let outcome = Outcome {
        status,
        stdout: output.stdout,
        error: (status == Some(1)).then(|| String::from_utf8_lossy(&output.stderr).into_owned()),
    };
    Ok((outcome, report))
}

/// Reads the phase records: no phase failed; with a transaction registered
/// one evidence record is left; without one the phase `verified-opt` is
/// skipped (`no transaction registered`), no evidence is left and the LLVM
/// pipeline still runs.
fn check_phases(report: &PipelineReport, with_transaction: bool) -> Result<(), String> {
    for id in PhaseId::ALL {
        let phase = report
            .phase(id)
            .ok_or_else(|| format!("no record for the phase {}", id.name()))?;
        if phase.status == PhaseStatus::Failed {
            return Err(format!("the phase {} failed: {}", id.name(), phase.detail));
        }
    }
    let opt = report
        .phase(PhaseId::VerifiedOpt)
        .ok_or_else(|| "no record for the phase verified-opt".to_owned())?;
    if with_transaction {
        if report.evidence.len() != 1 {
            return Err(format!(
                "{} evidence records: one transaction is registered",
                report.evidence.len()
            ));
        }
        return match opt.status {
            PhaseStatus::Done | PhaseStatus::Skipped => Ok(()),
            PhaseStatus::Failed => Err(format!("verified-opt: {}", opt.detail)),
        };
    }
    if opt.status != PhaseStatus::Skipped || !opt.detail.contains("no transaction registered") {
        return Err(format!(
            "without a transaction verified-opt is skipped with `no transaction registered`, not {:?}: {}",
            opt.status, opt.detail
        ));
    }
    if !report.evidence.is_empty() {
        return Err(format!(
            "{} evidence records without a transaction",
            report.evidence.len()
        ));
    }
    if !report
        .phase(PhaseId::LlvmOptimize)
        .is_some_and(|phase| phase.status == PhaseStatus::Done)
    {
        return Err("without the transaction the LLVM pipeline still runs".to_owned());
    }
    Ok(())
}

/// The verdict of the evidence record of a transaction, for the log.
fn verdict(report: &PipelineReport) -> String {
    report
        .evidence
        .first()
        .and_then(|path| std::fs::read_to_string(path).ok())
        .and_then(|evidence| {
            evidence
                .split("\"verdict\":\"")
                .nth(1)
                .and_then(|rest| rest.split('"').next())
                .map(str::to_owned)
        })
        .unwrap_or_else(|| "no evidence record".to_owned())
}

fn show(label: &str, outcome: &Outcome) -> String {
    format!("{label} ({outcome})")
}

#[test]
fn every_accepted_case_agrees_between_its_recorded_run_and_both_binaries() {
    let _guard = lock();
    let corpus = corpus_dir();
    let artifacts = artifacts_dir();
    let _ = std::fs::remove_dir_all(&artifacts);
    let (major, minor, patch) = inkwell::support::get_llvm_version();
    println!(
        "LLVM {major}.{minor}.{patch}; artifacts {}",
        artifacts.display()
    );

    let mut failures: Vec<String> = Vec::new();
    let mut ran = 0;
    let mut transactions_applied = 0;

    for (name, module) in fixtures() {
        let out_dir = artifacts.join(name);
        let (recorded, corpus_error) = match recorded_outcome(&corpus, name) {
            Ok(recorded) => recorded,
            Err(error) => {
                failures.push(format!("{name}: {error}"));
                continue;
            }
        };

        let with = build(&module, DriverOptions::new(&out_dir, "with"))
            .and_then(|built| check_phases(&built.1, true).map(|()| built))
            .map_err(|problem| format!("with the transaction: {problem}"));
        let without_options = DriverOptions {
            passes: Vec::new(),
            ..DriverOptions::new(&out_dir, "without")
        };
        let without = build(&module, without_options)
            .and_then(|built| check_phases(&built.1, false).map(|()| built))
            .map_err(|problem| format!("without the transaction: {problem}"));
        // The witness tells a fault of the transaction from a fault of the
        // LLVM pipeline when the two builds differ.
        let witness = build(
            &module,
            DriverOptions::without_optimization(&out_dir, "plain"),
        );

        let (with, without) = match (with, without) {
            (Ok(with), Ok(without)) => (with, without),
            (Err(problem), _) | (_, Err(problem)) => {
                failures.push(format!("{name}: {problem}"));
                continue;
            }
        };
        let (with, with_report) = with;
        let (without, without_report) = without;
        ran += 1;
        let applied = with_report
            .phase(PhaseId::VerifiedOpt)
            .is_some_and(|phase| phase.status == PhaseStatus::Done);
        if applied {
            transactions_applied += 1;
        }

        let mut mismatches: Vec<String> = Vec::new();
        for (run, other, run_label, other_label) in [
            (
                &recorded,
                &without,
                "the recorded run",
                "without the transaction",
            ),
            (&recorded, &with, "the recorded run", "with the transaction"),
            (
                &without,
                &with,
                "without the transaction",
                "with the transaction",
            ),
        ] {
            if !run.agrees(other) {
                mismatches.push(format!(
                    "{run_label} and {other_label} differ: {} vs {}",
                    show(run_label, run),
                    show(other_label, other)
                ));
            }
        }
        // The rule of the corpus (`compat_corpus.rs` of `azro-cli`): the
        // standard error of a failing binary contains the text of the
        // `.status` file, and the complete text of the error as the runtime
        // prints it (see `differential.rs`).
        if let Some(text) = &corpus_error {
            let line = format!("error: {}", runtime_error_text(text));
            for (label, outcome) in [
                ("without the transaction", &without),
                ("with the transaction", &with),
            ] {
                if let Some(stderr) = &outcome.error {
                    if !stderr.contains(text) {
                        mismatches.push(format!(
                            "{label}: stderr {stderr:?} does not contain {text:?}"
                        ));
                    }
                    if !stderr.contains(&line) {
                        mismatches.push(format!(
                            "{label}: stderr {stderr:?} does not contain {line:?}"
                        ));
                    }
                }
            }
        }

        let detail = |report: &PipelineReport| {
            report
                .phase(PhaseId::VerifiedOpt)
                .map_or(String::new(), |phase| phase.detail.clone())
        };
        let witness = witness
            .as_ref()
            .map_or_else(|_| "not built".to_owned(), |built| built.0.to_string());
        println!(
            "case {name}: the recorded run ({recorded}), without the transaction ({without}; {}), with the transaction ({with}; verdict {}, {}), witness ({witness}){}",
            detail(&without_report),
            verdict(&with_report),
            detail(&with_report),
            if mismatches.is_empty() {
                " (match)"
            } else {
                " (MISMATCH)"
            }
        );
        if !mismatches.is_empty() {
            let results = [
                show("the recorded run", &recorded),
                show("without the transaction", &without),
                show("with the transaction", &with),
                witness.as_str().to_owned(),
            ];
            failures.push(format!(
                "{name}: {} differential results:\n  {}\n  artifacts {}",
                mismatches.join("\n  "),
                results.join("\n  "),
                out_dir.display()
            ));
        }
    }

    assert_eq!(
        ran,
        fixtures().len(),
        "every case the driver accepts must compile, link and run"
    );
    // How many cases the transaction changed is information, not a
    // requirement: a fixture with nothing to fold leaves the phase Done
    // with nothing applied or Skipped.
    println!(
        "{} case(s) ran; the phase verified-opt is Done on {}",
        ran, transactions_applied
    );
    assert!(
        failures.is_empty(),
        "{} differential failures:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
