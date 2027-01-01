//! The pipeline of the first slice, behind the `llvm23-1` feature: lower,
//! verify, run the default LLVM pipeline, verify again, emit the object
//! (`docs/architecture/TARGET_ARCHITECTURE.md` section 13).
//!
//! The general pipeline driver, the phase graph and the evidence record
//! belong to AZ-0061; this is the small lowering and emission entry it can
//! call.

use std::path::Path;

use inkwell::OptimizationLevel;
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};

use crate::lower;
use crate::{
    CodegenError, CompileOptions, CompiledSlice, IR_EXTENSION, OBJECT_EXTENSION, Optimization,
    Stage,
};

/// The pass string of the default pipeline: `opt`'s standard `O2` pipeline of
/// the new pass manager.
pub const DEFAULT_PIPELINE: &str = "default<O2>";

/// Prepares the target of `target_triple`: the native target when it is
/// absent, else the target the triple names, every target of LLVM being
/// initialised then (the native one alone may not be the target asked for).
/// Returns a portable target machine of the requested code-generation level,
/// and sets on the module the triple and the data layout. A triple LLVM
/// cannot serve is a [`CodegenError::Emit`] that names the triple.
pub(crate) fn target_machine(
    module: &inkwell::module::Module<'_>,
    level: OptimizationLevel,
    target_triple: Option<&str>,
) -> Result<TargetMachine, CodegenError> {
    let triple = match target_triple {
        Some(triple) => {
            Target::initialize_all(&InitializationConfig::default());
            inkwell::targets::TargetTriple::create(triple)
        }
        None => {
            Target::initialize_native(&InitializationConfig::default()).map_err(|message| {
                CodegenError::Emit(format!("initialising the native target: {message}"))
            })?;
            TargetMachine::get_default_triple()
        }
    };
    let target = Target::from_triple(&triple).map_err(|message| {
        CodegenError::Emit(format!("the triple {triple}: {}", message.to_string()))
    })?;
    let machine = target
        .create_target_machine(
            &triple,
            "generic",
            "",
            level,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| CodegenError::Emit(format!("no target machine for {triple}")))?;
    module.set_triple(&triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    Ok(machine)
}

fn verify(module: &inkwell::module::Module<'_>, stage: Stage) -> Result<(), CodegenError> {
    module.verify().map_err(|message| CodegenError::Verify {
        stage,
        message: message.to_string(),
    })
}

/// The target of `target_triple`: its triple and its data layout, the
/// native target when it is absent, read from a probe module the target
/// machine of [`target_machine`] prepared.
pub(crate) fn native_target(target_triple: Option<&str>) -> Result<(String, String), CodegenError> {
    let context = inkwell::context::Context::create();
    let probe = context.create_module("azro_target_probe");
    let machine = target_machine(&probe, OptimizationLevel::None, target_triple)?;
    drop(machine);
    let text = probe.print_to_string().to_string();
    let member = |name: &str| -> Option<String> {
        text.lines()
            .find(|line| line.starts_with(name))
            .map(|line| line[name.len()..].trim().trim_matches('"').to_owned())
    };
    let triple = member("target triple = ")
        .ok_or_else(|| CodegenError::Emit("the target prints no triple".to_owned()))?;
    let data_layout = member("target datalayout = ")
        .ok_or_else(|| CodegenError::Emit("the target prints no data layout".to_owned()))?;
    Ok((triple, data_layout))
}

/// [`compile_slice`] with an observer: the driver receives the LLVM IR of
/// the module as lowered (`lowered`), as verified before the pipeline
/// (`verified-before`), as optimised and verified again (`optimized`), and
/// the path of the object (`object`). `explicit` is the publication of each
/// `mem explicit` function of the module (AZ-0145), from which the releases
/// are lowered.
///
/// The module is lowered as the entry unit of a program
/// ([`lower::UnitRole::entry`]): [`compile_unit_observed`] lowers it with
/// the role of another unit.
pub fn compile_slice_observed(
    ir: &azro_ir::Module,
    explicit: &std::collections::BTreeMap<String, crate::ExplicitFunction>,
    options: &CompileOptions,
    observer: &mut dyn FnMut(&str, &str),
) -> Result<CompiledSlice, CodegenError> {
    compile_unit_observed(ir, explicit, &lower::UnitRole::entry(), options, observer)
}

/// [`compile_slice_observed`] with `role`, the role of the module in the
/// program its unit belongs to: the linkage of every function of the LLVM
/// module follows it ([`lower::UnitRole`]), and nothing else changes. The
/// compilation of a program lowers each of its units through here
/// ([`crate::program::compile_program`]).
pub fn compile_unit_observed(
    ir: &azro_ir::Module,
    explicit: &std::collections::BTreeMap<String, crate::ExplicitFunction>,
    role: &lower::UnitRole,
    options: &CompileOptions,
    observer: &mut dyn FnMut(&str, &str),
) -> Result<CompiledSlice, CodegenError> {
    let out_dir: &Path = &options.out_dir;
    if out_dir.to_str().is_none()
        || options.stem.is_empty()
        || !options
            .stem
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
    {
        return Err(CodegenError::OutputDirectory(out_dir.to_path_buf()));
    }
    let ir_before_path = out_dir.join(format!("{}.before.{IR_EXTENSION}", options.stem));
    let ir_after_path = out_dir.join(format!("{}.after.{IR_EXTENSION}", options.stem));
    let object_path = out_dir.join(format!("{}.{OBJECT_EXTENSION}", options.stem));

    let context = inkwell::context::Context::create();
    let module = lower::lower_module_with_role(&context, ir, explicit, role)
        .map_err(CodegenError::Lowering)?;
    let level = match options.optimization {
        Optimization::Default => OptimizationLevel::Default,
        Optimization::None => OptimizationLevel::None,
    };
    let machine = target_machine(&module, level, options.target_triple.as_deref())?;
    observer("lowered", &module.print_to_string().to_string());
    // Structural verification before anything is optimised or emitted.
    verify(&module, Stage::BeforeOptimization)?;
    observer("verified-before", &module.print_to_string().to_string());
    // The output directory appears with the first file written: a module the
    // lowering or the LLVM verifier refuses leaves nothing behind.
    std::fs::create_dir_all(out_dir)
        .map_err(|_| CodegenError::OutputDirectory(out_dir.to_path_buf()))?;
    let ir_before = module.print_to_string().to_string();
    module.print_to_file(&ir_before_path).map_err(|message| {
        CodegenError::Emit(format!(
            "{}: {}",
            ir_before_path.display(),
            message.to_string()
        ))
    })?;
    // The default LLVM pipeline, then verification again.
    if options.optimization == Optimization::Default {
        module
            .run_passes(DEFAULT_PIPELINE, &machine, PassBuilderOptions::create())
            .map_err(|message| CodegenError::Optimize(message.to_string()))?;
        verify(&module, Stage::AfterOptimization)?;
    }
    let ir_after = module.print_to_string().to_string();
    observer("optimized", &ir_after);
    module.print_to_file(&ir_after_path).map_err(|message| {
        CodegenError::Emit(format!(
            "{}: {}",
            ir_after_path.display(),
            message.to_string()
        ))
    })?;
    machine
        .write_to_file(&module, FileType::Object, &object_path)
        .map_err(|message| {
            CodegenError::Emit(format!(
                "{}: {}",
                object_path.display(),
                message.to_string()
            ))
        })?;
    observer("object", &object_path.display().to_string());
    let (major, minor, patch) = inkwell::support::get_llvm_version();
    Ok(CompiledSlice {
        ir_before_path,
        ir_after_path,
        object_path,
        ir_before,
        ir_after,
        llvm_version: format!("{major}.{minor}.{patch}"),
    })
}
