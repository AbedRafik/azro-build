//! The property V of the card AZ-0152 on the LLVM module (`llvm23-1`): the
//! module LLVM prints is the same for a verified file and for its ordinary
//! twin, before the default pipeline and after it, and so is the object
//! emitted from it: the two objects are compared byte for byte, read before
//! the output directories are removed. The pairs are those of
//! `crates/azro-verify-pipeline/tests/verification_leaves_the_typed_ir_unchanged.rs`:
//! a file with contract clauses under the directive `@verify contracts`
//! against the same file without its clauses, and a file that carries the
//! directive without a clause against the same file without the directive.
//! Each file goes through the native entry, [`compile_source`]: the gate, the
//! erasure of the evidence, the translation, the lowering and the pipeline.
//! A file whose `ensures` is false is refused before LLVM builds anything.

#![cfg(feature = "llvm23-1")]

use std::sync::{Mutex, MutexGuard};

use azro_codegen::{CompileOptions, CompiledSlice, Optimization, SourceError, compile_source};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The directive of the verified files of these tests.
const DIRECTIVE: &str = "@verify contracts\n";

/// A file with a function that carries a `requires` and an `ensures`, one
/// that carries an `ensures` alone and one that carries a `requires` alone.
/// Every clause holds.
const CLAUSES: &str = "fn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    \
                       ensures lo <= result and result <= hi\n    if x < lo:\n        \
                       return lo\n    if x > hi:\n        return hi\n    x\n\n\
                       fn identity(x: int) -> int\n    ensures result == x\n    x\n\n\
                       fn small(x: int) -> int\n    requires x < 1000\n    x\n\n\
                       ? clamp(150, 0, 100)\n? clamp(-5, 0, 100)\n? identity(7)\n? small(3)\n";

/// [`CLAUSES`] with an `ensures` that does not hold: `identity` returns `x`.
const FALSE_ENSURES: &str = "fn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    \
                             ensures lo <= result and result <= hi\n    if x < lo:\n        \
                             return lo\n    if x > hi:\n        return hi\n    x\n\n\
                             fn identity(x: int) -> int\n    ensures result == x + 1\n    x\n\n\
                             fn small(x: int) -> int\n    requires x < 1000\n    x\n\n\
                             ? clamp(150, 0, 100)\n? clamp(-5, 0, 100)\n? identity(7)\n\
                             ? small(3)\n";

/// A file that carries no clause.
const NO_CLAUSE: &str = "fn add(a: int, b: int) -> int\n    a + b\n\n? add(1, 2)\n";

/// The options of a compilation named `tag`: the default pipeline, a
/// directory of its own.
fn options(tag: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!("azro-az0152-{tag}-{}", std::process::id())),
        stem: "program".to_owned(),
        target_triple: None,
    }
}

/// A compilation, with the bytes of its object.
struct Compiled {
    slice: CompiledSlice,
    object: Vec<u8>,
}

/// `source` through the native entry, named `program`. The object is read
/// before its directory is removed: nothing of the compilation stays behind.
fn compile(tag: &str, source: &str) -> Compiled {
    let options = options(tag);
    let slice = compile_source(source, "program", &options)
        .unwrap_or_else(|error| panic!("{tag}: the file does not compile: {error}"));
    let object_path = &slice.object_path;
    let object = std::fs::read(object_path).unwrap_or_else(|error| {
        panic!(
            "{tag}: the object {} is not read: {error}",
            object_path.display()
        )
    });
    let _ = std::fs::remove_dir_all(&options.out_dir);
    Compiled { slice, object }
}

/// The twin of `source` without the lines of its proof evidence: the
/// directive and the clauses removed, every other line as written.
fn without_evidence(source: &str) -> String {
    source
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("@verify")
                && !line.starts_with("requires ")
                && !line.starts_with("ensures ")
        })
        .map(|line| format!("{line}\n"))
        .collect()
}

/// The difference of two objects that are not the same file: their sizes,
/// and the bytes around the first that differs.
fn describe_difference(verified: &[u8], plain: &[u8], first: Option<usize>) -> String {
    let mut text = format!("{} and {} bytes", verified.len(), plain.len());
    if let Some(at) = first {
        text.push_str(&format!(", the first difference at byte {at}:"));
        for (name, object) in [("verified", verified), ("plain", plain)] {
            let from = at.saturating_sub(8);
            let to = (at + 9).min(object.len());
            text.push_str(&format!("\n{name}: {:02x?}", &object[from..to]));
        }
    }
    text
}

/// The two objects are the same file, byte for byte.
fn assert_same_object(verified: &[u8], plain: &[u8]) {
    let first = verified
        .iter()
        .zip(plain)
        .position(|(byte, other)| byte != other);
    assert!(
        first.is_none() && verified.len() == plain.len(),
        "the object: {}",
        describe_difference(verified, plain, first)
    );
}

/// The two compilations give the same LLVM module, before and after the
/// pipeline, and the same object.
fn assert_same_module(verified: &Compiled, plain: &Compiled) {
    assert!(
        verified.slice.ir_before.contains("@azro_program_main("),
        "the text is the module of the program:\n{}",
        verified.slice.ir_before
    );
    assert_eq!(
        verified.slice.ir_before, plain.slice.ir_before,
        "the module before the pipeline"
    );
    assert_eq!(
        verified.slice.ir_after, plain.slice.ir_after,
        "the module after the pipeline"
    );
    assert_same_object(&verified.object, &plain.object);
}

#[test]
fn a_file_with_clauses_lowers_to_the_module_of_the_file_without_them() {
    let _guard = lock();
    let source = format!("{DIRECTIVE}{CLAUSES}");
    // The gate admits the verified file: the native entry compiles it.
    let verified = compile("clauses_verified", &source);
    let plain = compile("clauses_plain", &without_evidence(&source));
    assert_same_module(&verified, &plain);
}

#[test]
fn a_file_with_the_directive_alone_lowers_to_the_module_of_the_file_without_it() {
    let _guard = lock();
    let source = format!("{DIRECTIVE}{NO_CLAUSE}");
    let verified = compile("directive_verified", &source);
    let plain = compile("directive_plain", NO_CLAUSE);
    assert_same_module(&verified, &plain);
}

#[test]
fn a_file_whose_ensures_is_false_is_refused_before_llvm() {
    let _guard = lock();
    let source = format!("{DIRECTIVE}{FALSE_ENSURES}");
    let options = options("false_ensures");
    let error =
        compile_source(&source, "program", &options).expect_err("the gate refuses the file");
    assert!(
        matches!(error, SourceError::Translate(ref refusal) if refusal.len() == 1),
        "{error}"
    );
    assert!(!options.out_dir.join("program.before.ll").exists());
}
