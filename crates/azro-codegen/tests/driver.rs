#![cfg(feature = "llvm23-1")]
//! The AOT pipeline driver, end to end: the phase graph, the transaction of
//! the Verified Optimization Layer with its evidence record, and the
//! executable the program produces (card AZ-0061).

mod common;

use std::path::PathBuf;

use azro_codegen::driver::{DriverOptions, PhaseId, PhaseStatus, drive};
use azro_ir::{Instruction, Module, SourceLoc};
use azro_opt::contract::{Context, Limits};
use azro_opt::passes::{ConstFold, Pass, PassOutput};
use azro_opt::sha256::sha256_hex;

fn out_dir(name: &str) -> PathBuf {
    let path =
        std::env::temp_dir().join(format!("azro-codegen-driver/{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).expect("an output directory");
    path
}

fn first_fixture() -> Module {
    common::fixtures().remove(0).1
}

/// A transaction whose candidate carries a location the input never had:
/// the checker must refuse it.
struct InventingLocation;

impl Pass for InventingLocation {
    fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
        let mut output = ConstFold::new().run(input, context, limits);
        let first: Option<&mut Instruction> = output
            .candidate
            .functions
            .iter_mut()
            .flat_map(|function| function.blocks.iter_mut())
            .flat_map(|block| block.instrs.iter_mut())
            .next();
        if let Some(Instruction { loc, .. }) = first {
            *loc = SourceLoc::new(99, 99);
        }
        output
    }

    fn contract_bytes(&self) -> &[u8] {
        ConstFold::CONTRACT.as_bytes()
    }
}

#[test]
fn the_driver_compiles_links_and_records_the_transaction() {
    let module = first_fixture();
    let out = out_dir("end-to-end");
    let options = DriverOptions::new(&out, "program");
    let report = drive(&module, &options).expect("the pipeline runs");
    for id in PhaseId::ALL {
        let phase = report
            .phase(id)
            .unwrap_or_else(|| panic!("no record for {}", id.name()));
        assert_eq!(
            phase.status,
            PhaseStatus::Done,
            "{}: {}",
            id.name(),
            phase.detail
        );
        assert!(phase.input_digest.is_some(), "{}", id.name());
        assert!(phase.output_digest.is_some(), "{}", id.name());
    }
    assert_eq!(report.evidence.len(), 1);
    let evidence = std::fs::read_to_string(&report.evidence[0]).expect("evidence.json");
    assert!(evidence.contains("\"verdict\":\"PASS\""), "{evidence}");
    assert!(evidence.contains("\"run_kind\":\"compile\""), "{evidence}");
    let executable = report.executable.expect("the executable");
    let output =
        common::run_program(&executable, common::PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!output.stdout.is_empty(), "the program prints nothing");
}

#[test]
fn without_the_layer_and_the_pipeline_the_verifications_still_run() {
    let module = first_fixture();
    let out = out_dir("no-opt");
    let options = DriverOptions::without_optimization(&out, "plain");
    let report = drive(&module, &options).expect("the pipeline runs");
    assert_eq!(
        report.phase(PhaseId::VerifiedOpt).expect("a record").status,
        PhaseStatus::Skipped
    );
    assert_eq!(
        report
            .phase(PhaseId::LlvmOptimize)
            .expect("a record")
            .status,
        PhaseStatus::Skipped
    );
    assert_eq!(
        report
            .phase(PhaseId::LlvmVerifyBefore)
            .expect("a record")
            .status,
        PhaseStatus::Done
    );
    assert_eq!(
        report
            .phase(PhaseId::LlvmVerifyAfter)
            .expect("a record")
            .status,
        PhaseStatus::Done
    );
    assert!(report.evidence.is_empty());
    assert!(report.executable.is_some());
}

#[test]
fn a_refused_transaction_keeps_the_last_verified_module() {
    let module = first_fixture();
    let out = out_dir("refused");
    let mut options = DriverOptions::new(&out, "refused");
    options.passes = vec![Box::new(InventingLocation)];
    let report = drive(&module, &options).expect("the pipeline runs with the input");
    let phase = report.phase(PhaseId::VerifiedOpt).expect("a record");
    assert_eq!(phase.status, PhaseStatus::Skipped, "{}", phase.detail);
    assert!(phase.detail.contains("FAIL"), "{}", phase.detail);
    let input_digest = sha256_hex(azro_ir::printer::print_module(&module).as_bytes());
    // The lowering received the module the verifier accepted, not the candidate.
    assert_eq!(
        report
            .phase(PhaseId::LlvmLower)
            .expect("a record")
            .input_digest,
        Some(input_digest)
    );
    assert_eq!(report.evidence.len(), 1);
    let evidence = std::fs::read_to_string(&report.evidence[0]).expect("evidence.json");
    assert!(evidence.contains("\"verdict\":\"FAIL\""), "{evidence}");
    assert!(evidence.contains("location-invented"), "{evidence}");
}
