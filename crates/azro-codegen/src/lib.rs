//! azro-codegen — LLVM backend boundary of the Azro compiler.
//!
//! LLVM 23.1 is reached through Inkwell 0.11.0 and is the optional cargo
//! feature `llvm23-1`, so the default build needs no LLVM installation.
//! Inkwell types stay inside this crate: callers use [`emit_smoke_module`],
//! [`SmokeModule`] and [`SmokeError`] in both configurations.

use std::fmt;
use std::path::{Path, PathBuf};

/// Name of the LLVM module the smoke path emits.
pub const SMOKE_MODULE_NAME: &str = "azro_smoke";
/// Name of the one function of the smoke module.
pub const SMOKE_FUNCTION_NAME: &str = "azro_smoke_answer";
/// The integer constant the smoke function returns.
pub const SMOKE_CONSTANT: i32 = 42;

/// File extension of the textual LLVM IR file.
#[cfg(feature = "llvm23-1")]
const IR_EXTENSION: &str = "ll";
/// File extension of the object file: `obj` on Windows, `o` elsewhere.
#[cfg(feature = "llvm23-1")]
const OBJECT_EXTENSION: &str = if cfg!(windows) { "obj" } else { "o" };

/// Files written by [`emit_smoke_module`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmokeModule {
    /// The textual LLVM IR file `<out_dir>/azro_smoke.ll`.
    pub ir_path: PathBuf,
    /// The native object file `<out_dir>/azro_smoke.o` (`.obj` on Windows).
    pub object_path: PathBuf,
}

/// Failure of [`emit_smoke_module`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmokeError {
    /// LLVM support is not compiled in: the `llvm23-1` cargo feature is off.
    LlvmNotCompiledIn,
    /// The output directory path is not valid UTF-8, or the directory
    /// cannot be created.
    OutputDirectory(PathBuf),
    /// The LLVM verifier rejected the smoke module; the string is its message.
    Verify(String),
    /// LLVM could not prepare its target or write an output file; the string
    /// is its message.
    Emit(String),
}

impl fmt::Display for SmokeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LlvmNotCompiledIn => write!(
                f,
                "LLVM support is not compiled in: \
                 rebuild azro-codegen with the cargo feature `llvm23-1`"
            ),
            Self::OutputDirectory(path) => write!(
                f,
                "cannot write the smoke module into `{}`: \
                 the path must be valid UTF-8 and the directory must be creatable",
                path.display()
            ),
            Self::Verify(message) => {
                write!(f, "the LLVM verifier rejected the smoke module: {message}")
            }
            Self::Emit(message) => write!(f, "LLVM could not emit the smoke module: {message}"),
        }
    }
}

impl std::error::Error for SmokeError {}

/// Builds the smoke module, runs the LLVM verifier on it and writes it into
/// `out_dir` (created if missing): the textual IR `<out_dir>/azro_smoke.ll`
/// and the object file `<out_dir>/azro_smoke.o` (`.obj` on Windows).
///
/// The module has one external function, `i32 @azro_smoke_answer()`, whose
/// only instruction returns [`SMOKE_CONSTANT`].
///
/// With the `llvm23-1` feature off nothing is written and the result is
/// [`SmokeError::LlvmNotCompiledIn`].
pub fn emit_smoke_module(out_dir: impl AsRef<Path>) -> Result<SmokeModule, SmokeError> {
    #[cfg(feature = "llvm23-1")]
    {
        emit_smoke_module_llvm(out_dir)
    }
    #[cfg(not(feature = "llvm23-1"))]
    {
        let _ = out_dir;
        Err(SmokeError::LlvmNotCompiledIn)
    }
}

/// LLVM implementation of [`emit_smoke_module`].
#[cfg(feature = "llvm23-1")]
fn emit_smoke_module_llvm(out_dir: impl AsRef<Path>) -> Result<SmokeModule, SmokeError> {
    use inkwell::OptimizationLevel;
    use inkwell::context::Context;
    use inkwell::targets::{
        CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
    };

    let out_dir = out_dir.as_ref();
    let ir_path = out_dir.join(format!("{SMOKE_MODULE_NAME}.{IR_EXTENSION}"));
    let object_path = out_dir.join(format!("{SMOKE_MODULE_NAME}.{OBJECT_EXTENSION}"));
    // LLVM opens output paths through UTF-8 C strings.
    if ir_path.to_str().is_none() || object_path.to_str().is_none() {
        return Err(SmokeError::OutputDirectory(out_dir.to_path_buf()));
    }
    std::fs::create_dir_all(out_dir)
        .map_err(|_| SmokeError::OutputDirectory(out_dir.to_path_buf()))?;

    let context = Context::create();
    let module = context.create_module(SMOKE_MODULE_NAME);
    let i32_type = context.i32_type();
    let function = module.add_function(SMOKE_FUNCTION_NAME, i32_type.fn_type(&[], false), None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(function, "entry"));
    let value = i32_type.const_int(SMOKE_CONSTANT as u64, false);
    builder
        .build_return(Some(&value))
        .map_err(|error| SmokeError::Emit(error.to_string()))?;
    // Structural verification of the module before anything is emitted.
    module
        .verify()
        .map_err(|message| SmokeError::Verify(message.to_string()))?;

    Target::initialize_native(&InitializationConfig::default()).map_err(SmokeError::Emit)?;
    let triple = TargetMachine::get_default_triple();
    let target =
        Target::from_triple(&triple).map_err(|message| SmokeError::Emit(message.to_string()))?;
    let target_machine = target
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::None,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| {
            SmokeError::Emit(format!(
                "no target machine for {}",
                triple.as_str().to_string_lossy()
            ))
        })?;
    module.set_triple(&triple);
    module.set_data_layout(&target_machine.get_target_data().get_data_layout());
    module
        .print_to_file(&ir_path)
        .map_err(|message| SmokeError::Emit(message.to_string()))?;
    target_machine
        .write_to_file(&module, FileType::Object, &object_path)
        .map_err(|message| SmokeError::Emit(message.to_string()))?;

    Ok(SmokeModule {
        ir_path,
        object_path,
    })
}

#[cfg(all(test, not(feature = "llvm23-1")))]
mod stub_tests {
    use super::{SmokeError, emit_smoke_module};

    #[test]
    fn stub_reports_that_llvm_is_not_compiled_in() {
        let out_dir =
            std::env::temp_dir().join(format!("azro-codegen-stub-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out_dir);

        let error = emit_smoke_module(&out_dir).expect_err("the stub must not emit a module");

        assert_eq!(error, SmokeError::LlvmNotCompiledIn);
        assert!(
            error
                .to_string()
                .contains("LLVM support is not compiled in"),
            "{error}"
        );
        assert!(
            !out_dir.exists(),
            "the stub must not create the output directory"
        );
    }
}

#[cfg(all(test, feature = "llvm23-1"))]
mod llvm_tests {
    use super::{SMOKE_CONSTANT, SMOKE_FUNCTION_NAME, emit_smoke_module};

    #[test]
    fn smoke_module_is_verified_and_written() {
        let (major, minor, patch) = inkwell::support::get_llvm_version();
        println!("LLVM {major}.{minor}.{patch}");
        assert_eq!(
            (major, minor),
            (23, 1),
            "the `llvm23-1` feature must link LLVM 23.1.x"
        );

        let out_dir =
            std::env::temp_dir().join(format!("azro-codegen-smoke-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out_dir);

        let smoke = emit_smoke_module(&out_dir).expect("the smoke module to be emitted");

        assert_eq!(smoke.ir_path, out_dir.join("azro_smoke.ll"));
        let object_name = if cfg!(windows) {
            "azro_smoke.obj"
        } else {
            "azro_smoke.o"
        };
        assert_eq!(smoke.object_path, out_dir.join(object_name));

        let ir = std::fs::read_to_string(&smoke.ir_path).expect("the textual IR file");
        assert!(
            ir.contains(&format!("@{SMOKE_FUNCTION_NAME}()")),
            "the function is defined: {ir}"
        );
        assert!(
            ir.contains(&format!("ret i32 {SMOKE_CONSTANT}")),
            "the function returns the constant: {ir}"
        );

        let object = std::fs::read(&smoke.object_path).expect("the object file");
        assert!(
            object
                .windows(SMOKE_FUNCTION_NAME.len())
                .any(|window| window == SMOKE_FUNCTION_NAME.as_bytes()),
            "the object file must contain the function symbol"
        );

        let _ = std::fs::remove_dir_all(&out_dir);
    }
}
