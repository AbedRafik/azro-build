//! The option of the target triple with LLVM 23.1 (`llvm23-1`):
//! [`CompileOptions::target_triple`] and [`DriverOptions::target_triple`]. A
//! triple LLVM cannot serve is a [`CodegenError::Emit`] that names it and
//! writes nothing, a known triple is written in the IR before the pipeline,
//! the absent option leaves the triple of the host in the IR, and the driver
//! hands its option to the options of the slice.
//!
//! The tests read the IR as LLVM prints it. The triple of the host is never
//! written here: the test of the absent option asserts the presence of its
//! line only.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::PathBuf;
use std::sync::{Mutex, MutexGuard};

use azro_codegen::driver::{DriverOptions, PhaseId, PhaseStatus, drive};
use azro_codegen::{CodegenError, CompileOptions, Optimization, compile_slice};
use common::fixtures;

/// LLVM's initialisation of its targets is not a per-context service: the
/// tests of this binary take this lock so that they do not initialise it
/// concurrently.
static LLVM: Mutex<()> = Mutex::new(());

/// A known triple, of the shape `<arch>-<vendor>-<os>-<env>`.
const KNOWN_TRIPLE: &str = "x86_64-unknown-linux-gnu";
/// A string outside the shape of a triple.
const REFUSED_TRIPLE: &str = "a triple LLVM cannot serve";
/// A triple of the shape of a real one whose architecture LLVM does not know.
const REFUSED_SHAPED_TRIPLE: &str = "azro64-unknown-linux-gnu";

fn lock() -> MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn out_dir(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "azro-codegen-target-triple-{tag}-{}",
        std::process::id()
    ))
}

fn options(tag: &str, optimization: Optimization, target_triple: Option<&str>) -> CompileOptions {
    CompileOptions {
        optimization,
        out_dir: out_dir(tag),
        stem: tag.to_owned(),
        target_triple: target_triple.map(str::to_owned),
    }
}

fn fixture() -> azro_ir::Module {
    fixtures()
        .into_iter()
        .find(|(name, _)| *name == "int_literals")
        .expect("the fixture `int_literals`")
        .1
}

/// The triple of an IR as LLVM prints it: the value between the quotes of its
/// line `target triple = "..."`; absent when the IR has no such line.
fn triple_of(ir: &str) -> Option<&str> {
    let line = ir
        .lines()
        .find(|line| line.starts_with("target triple = \""))?;
    line.strip_prefix("target triple = \"")?.strip_suffix('"')
}

/// Compiles the fixture with `options` and expects LLVM to refuse the triple
/// of `options`: the result is [`CodegenError::Emit`], nothing is written, and
/// the message is returned.
fn refused(options: &CompileOptions) -> String {
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let error = compile_slice(&fixture(), options).expect_err("LLVM must refuse the triple");
    let CodegenError::Emit(message) = &error else {
        panic!("a refused triple must be `CodegenError::Emit`, got {error:?}");
    };
    assert!(!options.out_dir.exists(), "a refused triple writes nothing");
    message.clone()
}

/// A triple LLVM cannot serve is a refusal that names it.
#[test]
fn a_triple_llvm_cannot_serve_is_refused_and_named() {
    let _guard = lock();
    let message = refused(&options(
        "refused",
        Optimization::None,
        Some(REFUSED_TRIPLE),
    ));
    assert!(
        message.contains(REFUSED_TRIPLE),
        "the error must name the triple: {message}"
    );
}

/// A triple of the shape of a real one whose architecture LLVM does not know
/// is refused like a string outside the shape: the error names the triple that
/// was asked for, so the compiler did not fall back to the host.
#[test]
fn an_unknown_triple_with_the_shape_of_a_real_one_is_refused_not_replaced() {
    let _guard = lock();
    let message = refused(&options(
        "refused-shaped",
        Optimization::None,
        Some(REFUSED_SHAPED_TRIPLE),
    ));
    assert!(
        message.contains(REFUSED_SHAPED_TRIPLE),
        "the error must name the triple: {message}"
    );
}

/// A known triple is the triple of the lowered module, read before the
/// pipeline runs and written to the file of the IR before the pipeline.
#[test]
fn a_known_triple_is_written_in_the_ir_before_the_pipeline() {
    let _guard = lock();
    let options = options("known", Optimization::Default, Some(KNOWN_TRIPLE));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let compiled = compile_slice(&fixture(), &options).unwrap_or_else(|error| {
        panic!("the triple {KNOWN_TRIPLE} does not compile: {error} ({error:?})")
    });
    assert_eq!(
        triple_of(&compiled.ir_before),
        Some(KNOWN_TRIPLE),
        "the IR before the pipeline:\n{}",
        compiled.ir_before
    );
    let written = std::fs::read_to_string(&compiled.ir_before_path)
        .expect("the file of the IR before the pipeline");
    assert_eq!(
        triple_of(&written),
        Some(KNOWN_TRIPLE),
        "the file of the IR before the pipeline:\n{written}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The absent option: the triple of the module is the one of the host. The
/// value is the host's and is not written in a test; the line must be there.
#[test]
fn the_absent_option_leaves_the_triple_of_the_host_in_the_ir() {
    let _guard = lock();
    let options = options("host", Optimization::None, None);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let compiled = compile_slice(&fixture(), &options)
        .unwrap_or_else(|error| panic!("the host target does not compile: {error} ({error:?})"));
    assert!(
        triple_of(&compiled.ir_before).is_some(),
        "the IR carries no line `target triple = \"...\"`:\n{}",
        compiled.ir_before
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The driver hands `DriverOptions::target_triple` to the `CompileOptions` of
/// the slice. Without a transaction no context is built, so the triple is
/// read by the slice alone: a refused triple comes back as the refusal of the
/// slice, and the IR the slice of the driver writes carries a known triple.
#[test]
fn the_driver_hands_its_triple_to_the_options_of_the_slice() {
    let _guard = lock();

    let mut driver = DriverOptions::without_optimization(out_dir("driver-refused"), "program");
    driver.target_triple = Some(REFUSED_TRIPLE.to_owned());
    let error = drive(&fixture(), &driver).expect_err("LLVM must refuse the triple");
    let CodegenError::Emit(message) = &error else {
        panic!("a refused triple must be `CodegenError::Emit`, got {error:?}");
    };
    assert!(
        message.contains(REFUSED_TRIPLE),
        "the error must name the triple: {message}"
    );
    assert!(
        !message.starts_with("the target of the context"),
        "the refusal must come from the slice, not from the context of the transactions: {message}"
    );
    assert!(!driver.out_dir.exists(), "a refused triple writes nothing");

    let mut driver = DriverOptions::without_optimization(out_dir("driver-known"), "program");
    driver.target_triple = Some(KNOWN_TRIPLE.to_owned());
    let report = drive(&fixture(), &driver).unwrap_or_else(|error| {
        panic!("the driver does not compile the triple {KNOWN_TRIPLE}: {error} ({error:?})")
    });
    assert_eq!(
        report.phase(PhaseId::ObjectEmit).map(|phase| phase.status),
        Some(PhaseStatus::Done),
        "the object of the target is emitted"
    );
    let ir_before_path = driver
        .out_dir
        .join(format!("program.before.{}", azro_codegen::IR_EXTENSION));
    let written = std::fs::read_to_string(&ir_before_path)
        .expect("the file of the IR before the pipeline, written by the slice of the driver");
    assert_eq!(
        triple_of(&written),
        Some(KNOWN_TRIPLE),
        "the IR the driver wrote:\n{written}"
    );
    let _ = std::fs::remove_dir_all(&driver.out_dir);
}

/// The context of the transactions carries the triple of the driver: with a
/// transaction registered, a refused triple stops the driver before the
/// lowering, and the error says where it comes from and names the triple.
#[test]
fn the_context_of_the_transactions_carries_the_triple_of_the_driver() {
    let _guard = lock();
    let mut driver = DriverOptions::new(out_dir("driver-context"), "program");
    driver.target_triple = Some(REFUSED_SHAPED_TRIPLE.to_owned());
    let error = drive(&fixture(), &driver).expect_err("LLVM must refuse the triple");
    let CodegenError::Emit(message) = &error else {
        panic!("a refused triple must be `CodegenError::Emit`, got {error:?}");
    };
    assert!(
        message.starts_with("the target of the context: Emit("),
        "the refusal must come from the context of the transactions: {message}"
    );
    assert!(
        message.contains(REFUSED_SHAPED_TRIPLE),
        "the error must name the triple: {message}"
    );
    assert!(!driver.out_dir.exists(), "a refused triple writes nothing");
}
