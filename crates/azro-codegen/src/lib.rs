//! azro-codegen: the LLVM backend boundary of the Azro compiler.
//!
//! LLVM 23.1 is reached through Inkwell 0.11.0 and is the optional cargo
//! feature `llvm23-1`, so the default build needs no LLVM installation.
//! Inkwell types stay inside this crate: callers use [`compile_slice`],
//! [`link::link_executable`] and the smoke module in both configurations.
//!
//! The first vertical slice (AZ-0023) lowers a Typed IR module of the
//! subset [`abi::SLICE_SUBSET`], verifies the LLVM IR before optimisation,
//! runs the default LLVM pipeline, verifies it again and emits the object;
//! [`link::link_executable`] links that object with the static library of
//! `azro-runtime` into a native executable.

use std::fmt;
use std::path::PathBuf;

pub mod abi;
#[cfg(feature = "llvm23-1")]
pub(crate) mod compile;
#[cfg(feature = "llvm23-1")]
pub mod driver;
/// The interface of a unit, read from its Typed IR: what an importer reads
/// of a compiled file (AZ-0304), free of LLVM.
pub mod interface;
pub mod link;
#[cfg(feature = "llvm23-1")]
pub mod lower;
/// The driver over the units of a program: the translation of every unit
/// with the interfaces of its dependencies, free of LLVM, and behind the
/// `llvm23-1` feature the lowering of each unit with its role and the link
/// into one executable (AZ-0307).
pub mod program;
/// The plan of the releases of a `mem explicit` function, free of LLVM
/// (AZ-0145, slice 1).
pub mod release_plan;
mod smoke;
pub mod units;

pub use azro_verify_pipeline::ExplicitFunction;
pub use program::{ProgramError, TranslatedProgram, TranslatedUnit};
pub use release_plan::{PlanError, ReleasePlan};

pub use smoke::{SmokeError, SmokeModule, emit_smoke_module};

/// File extension of the textual LLVM IR files.
pub const IR_EXTENSION: &str = "ll";
/// File extension of the object file: `obj` on Windows, `o` elsewhere.
pub const OBJECT_EXTENSION: &str = if cfg!(windows) { "obj" } else { "o" };

/// Which LLVM pipeline a compilation runs: the default pipeline of the new
/// pass manager (`default<O2>`), or none. The mandatory verifications run in
/// both cases.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Optimization {
    /// `default<O2>`.
    #[default]
    Default,
    /// No pass runs between the two verifications.
    None,
}

/// Where the LLVM verifier ran when it failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    /// On the module as lowered.
    BeforeOptimization,
    /// On the module after the pipeline.
    AfterOptimization,
}

/// A refusal of the lowering: deterministic, with the position of the cause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweringError {
    /// The structural verifier of the Typed IR refused the module; the string
    /// is its report.
    TypedIr(String),
    /// An instruction, type, parameter or slot outside the slice.
    Unsupported {
        /// `@function/block/index` of an instruction, `@function` otherwise.
        position: String,
        /// What is outside the slice.
        instruction: String,
        /// Why.
        reason: &'static str,
    },
    /// The plan of the releases of a `mem explicit` function cannot be
    /// built: the translation and the ownership analysis disagree, or name
    /// a point the lowering would never reach. An error of the compiler.
    Plan {
        /// `@function`.
        position: String,
        /// The message.
        message: String,
    },
    /// LLVM could not build an instruction or a block, or an operand the
    /// verifier admitted is not available where it is used.
    Llvm {
        /// `@function/block/index`.
        position: String,
        /// The message.
        message: String,
    },
}

impl fmt::Display for LoweringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TypedIr(report) => {
                write!(f, "the Typed IR verifier refused the module: {report}")
            }
            Self::Unsupported {
                position,
                instruction,
                reason,
            } => write!(f, "cannot lower {instruction} at {position}: {reason}"),
            Self::Plan { position, message } => {
                write!(f, "{message} ({position})")
            }
            Self::Llvm { position, message } => {
                write!(f, "LLVM refused the IR built for {position}: {message}")
            }
        }
    }
}

impl std::error::Error for LoweringError {}

/// What a compilation of the slice produces.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileOptions {
    /// The pipeline to run.
    pub optimization: Optimization,
    /// Where the IR files and the object are written; created if missing.
    pub out_dir: PathBuf,
    /// The base name of the files, ASCII letters, digits, `_` and `-` only.
    pub stem: String,
    /// The LLVM target triple of the target of the object. The option
    /// exists for any triple; absent, the default, the target is the host.
    /// The triple and the data layout of the lowered module come from it,
    /// and a triple LLVM cannot serve is a [`CodegenError::Emit`] that
    /// names it. Which targets, or pairs of a target with a platform, are
    /// supported is not declared here.
    pub target_triple: Option<String>,
}

/// The artifacts of one compilation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledSlice {
    /// The textual IR before the pipeline, `<out_dir>/<stem>.before.ll`.
    pub ir_before_path: PathBuf,
    /// The textual IR after the pipeline, `<out_dir>/<stem>.after.ll`.
    pub ir_after_path: PathBuf,
    /// The object of the target, `<out_dir>/<stem>.o` (`.obj` on Windows).
    pub object_path: PathBuf,
    /// The IR before the pipeline.
    pub ir_before: String,
    /// The IR after the pipeline.
    pub ir_after: String,
    /// The LLVM version the backend links, `major.minor.patch`.
    pub llvm_version: String,
}

/// A failure of [`compile_slice`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodegenError {
    /// LLVM support is not compiled in: the `llvm23-1` cargo feature is off.
    LlvmNotCompiledIn,
    /// The lowering refused the module.
    Lowering(LoweringError),
    /// The LLVM verifier rejected the module at that stage.
    Verify {
        /// Which verification failed.
        stage: Stage,
        /// The verifier's message.
        message: String,
    },
    /// `run_passes` failed; the string is its message.
    Optimize(String),
    /// LLVM could not prepare its target or write an output file; the string
    /// is its message.
    Emit(String),
    /// The output directory path is not valid UTF-8, the stem is not a plain
    /// name, or the directory cannot be created.
    OutputDirectory(PathBuf),
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LlvmNotCompiledIn => write!(
                f,
                "LLVM support is not compiled in: \
                 rebuild azro-codegen with the cargo feature `llvm23-1`"
            ),
            Self::Lowering(error) => write!(f, "{error}"),
            Self::Verify { stage, message } => match stage {
                Stage::BeforeOptimization => {
                    write!(
                        f,
                        "the LLVM verifier rejected the lowered module: {message}"
                    )
                }
                Stage::AfterOptimization => write!(
                    f,
                    "the LLVM verifier rejected the module after the pipeline: {message}"
                ),
            },
            Self::Optimize(message) => write!(f, "the LLVM pipeline failed: {message}"),
            Self::Emit(message) => write!(f, "LLVM could not emit the module: {message}"),
            Self::OutputDirectory(path) => write!(
                f,
                "cannot write the compiled module into `{}`: \
                 the path must be valid UTF-8, the stem a plain name, the directory creatable",
                path.display()
            ),
        }
    }
}

impl std::error::Error for CodegenError {}

/// The subset this backend lowers, as a sentence for diagnostics.
#[must_use]
pub fn supported_subset() -> &'static str {
    abi::SLICE_SUBSET
}

/// Lowers the Typed IR `module` of the slice, verifies the LLVM IR, runs the
/// pipeline of `options`, verifies it again and writes the object and the
/// two textual IR files into `options.out_dir`.
///
/// The module comes alone: a function that holds a form of the explicit
/// memory domain is refused, since its releases need the tables of the
/// ownership analysis ([`compile_slice_with_releases`] lowers a module with
/// them).
///
/// With the `llvm23-1` feature off nothing is written and the result is
/// [`CodegenError::LlvmNotCompiledIn`].
pub fn compile_slice(
    module: &azro_ir::Module,
    options: &CompileOptions,
) -> Result<CompiledSlice, CodegenError> {
    compile_slice_with_releases(module, &Default::default(), options)
}

/// [`compile_slice`] with the publication of each `mem explicit` function of
/// `module` ([`azro_verify_pipeline::translate_module_with_ownership`]): the
/// side tables of the ownership analysis of its body and the correspondence
/// with the IR, from which the plan of its releases is built and lowered
/// (AZ-0145, slice 1). A function that holds a form of the domain and has no
/// publication is refused before LLVM builds anything.
pub fn compile_slice_with_releases(
    module: &azro_ir::Module,
    explicit: &std::collections::BTreeMap<String, ExplicitFunction>,
    options: &CompileOptions,
) -> Result<CompiledSlice, CodegenError> {
    #[cfg(feature = "llvm23-1")]
    {
        compile::compile_slice_observed(module, explicit, options, &mut |_, _| {})
    }
    #[cfg(not(feature = "llvm23-1"))]
    {
        let _ = (module, explicit, options);
        Err(CodegenError::LlvmNotCompiledIn)
    }
}

#[cfg(all(test, not(feature = "llvm23-1")))]
mod stub_tests {
    use super::{CodegenError, CompileOptions, Optimization, compile_slice, supported_subset};
    use std::path::PathBuf;

    #[test]
    fn the_stub_refuses_to_compile_without_llvm() {
        let module = azro_ir::Module {
            classes: Vec::new(),
            name: "stub".to_owned(),
            slots: Vec::new(),
            functions: Vec::new(),
        };
        let options = CompileOptions {
            optimization: Optimization::Default,
            out_dir: PathBuf::from("/nonexistent/azro-stub"),
            stem: "stub".to_owned(),
            target_triple: None,
        };
        let error = compile_slice(&module, &options).expect_err("the stub must not compile");
        assert_eq!(error, CodegenError::LlvmNotCompiledIn);
        assert!(
            error
                .to_string()
                .contains("LLVM support is not compiled in"),
            "{error}"
        );
        assert!(supported_subset().contains("int"));
    }
}

/// The error of [`compile_source`].
#[derive(Debug)]
pub enum SourceError {
    /// The lexer or the parser refuses the text: the message of the diagnostic.
    Parse(String),
    /// A construct outside the subset the native entry translates, one
    /// diagnostic per function that holds one.
    Translate(Vec<azro_verify_pipeline::TranslationDiagnostic>),
    /// The ownership analysis refused a `mem explicit` function of the file
    /// (AZ-0145, A3): the function and its diagnostics, each with its
    /// position. Nothing is compiled for the file.
    Ownership(azro_verify_pipeline::OwnershipRefusal),
    /// The lowering or LLVM refuses the module.
    Codegen(CodegenError),
}

impl std::fmt::Display for SourceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parse(message) => write!(f, "parse error: {message}"),
            Self::Translate(diagnostics) => {
                let first = &diagnostics[0];
                write!(
                    f,
                    "{}:{}: {}: {}",
                    first.line, first.column, first.function, first.message
                )
            }
            Self::Ownership(refusal) => {
                for (index, diagnostic) in refusal.diagnostics.iter().enumerate() {
                    if index > 0 {
                        writeln!(f)?;
                    }
                    write!(
                        f,
                        "{}:{}: {}: {} {}",
                        diagnostic.position.line,
                        diagnostic.position.column,
                        refusal.function,
                        diagnostic.kind,
                        diagnostic.message
                    )?;
                }
                Ok(())
            }
            Self::Codegen(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for SourceError {}

/// Compiles Azro source text to an object (the native entry, slice R1):
/// the text is parsed with [`azro_parser::parse`], translated into the Typed
/// IR with [`azro_verify_pipeline::translate_module_with_ownership`] and
/// lowered with [`compile_slice_with_releases`] under `options`; `name`
/// names the module. A parse error, a construct outside the subset or a
/// `mem explicit` function the ownership analysis refuses is reported before
/// LLVM is needed ([`SourceError::Ownership`] carries its diagnostics, each
/// with its position); only a module that reaches LLVM meets
/// [`CodegenError::LlvmNotCompiledIn`] when the feature `llvm23-1` is off.
pub fn compile_source(
    source: &str,
    name: &str,
    options: &CompileOptions,
) -> Result<CompiledSlice, SourceError> {
    let module =
        azro_parser::parse(source).map_err(|error| SourceError::Parse(error.to_string()))?;
    let translated = azro_verify_pipeline::translate_module_with_ownership(&module, name, source)
        .map_err(|error| match error {
        azro_verify_pipeline::TranslateError::Outside(diagnostics) => {
            SourceError::Translate(diagnostics)
        }
        azro_verify_pipeline::TranslateError::Ownership(refusal) => SourceError::Ownership(refusal),
    })?;
    compile_slice_with_releases(&translated.module, &translated.explicit, options)
        .map_err(SourceError::Codegen)
}
