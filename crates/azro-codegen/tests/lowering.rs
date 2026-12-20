//! The lowering with LLVM 23.1 (`llvm23-1`): every fixture lowers, the
//! LLVM verifier accepts the module before and after the default pipeline,
//! the IR has the constructs of the mapping, and the rest of the Typed IR is
//! refused with a diagnostic that names the instruction.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::PathBuf;
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::lower::lower_module;
use azro_codegen::{CodegenError, CompileOptions, LoweringError, Optimization, compile_slice};
use azro_ir::{BinaryOp, ErrorCode, SlotDecl, Type};
use common::{FnBuilder, fixtures, module};
use inkwell::context::Context;

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn options(tag: &str, optimization: Optimization) -> CompileOptions {
    CompileOptions {
        optimization,
        out_dir: std::env::temp_dir().join(format!("azro-codegen-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
    }
}

fn fixture(name: &str) -> azro_ir::Module {
    fixtures()
        .into_iter()
        .find(|(fixture, _)| *fixture == name)
        .expect("a fixture")
        .1
}

fn text_of(fixture: &azro_ir::Module) -> String {
    let context = Context::create();
    lower_module(&context, fixture)
        .unwrap_or_else(|error| panic!("{}: {error}", fixture.name))
        .print_to_string()
        .to_string()
}

fn compile(fixture: &azro_ir::Module, optimization: Optimization) -> azro_codegen::CompiledSlice {
    let options = options(&fixture.name, optimization);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let compiled = compile_slice(fixture, &options).unwrap_or_else(|error| {
        panic!(
            "fixture {} does not compile: {error} ({error:?})",
            fixture.name
        )
    });
    for path in [
        &compiled.ir_before_path,
        &compiled.ir_after_path,
        &compiled.object_path,
    ] {
        assert!(path.is_file(), "{} is missing", path.display());
    }
    let object = std::fs::read(&compiled.object_path).expect("the object file");
    assert!(
        object
            .windows(abi::PROGRAM_ENTRY.len())
            .any(|window| window == abi::PROGRAM_ENTRY.as_bytes()),
        "the object exports {}",
        abi::PROGRAM_ENTRY
    );
    compiled
}

fn cleanup(compiled: &azro_codegen::CompiledSlice) {
    let _ = std::fs::remove_dir_all(
        compiled
            .ir_before_path
            .parent()
            .unwrap_or(&PathBuf::from(".")),
    );
}

#[test]
fn every_fixture_lowers_verifies_and_compiles_with_the_default_pipeline() {
    let _guard = lock();
    let (major, minor, _patch) = inkwell::support::get_llvm_version();
    assert_eq!(
        (major, minor),
        (23, 1),
        "the `llvm23-1` feature must link LLVM 23.1.x"
    );
    for (name, fixture) in fixtures() {
        let context = Context::create();
        let lowered = lower_module(&context, &fixture)
            .unwrap_or_else(|error| panic!("fixture {name}: {error}"));
        lowered.verify().unwrap_or_else(|message| {
            panic!(
                "fixture {name}: the LLVM verifier rejected the lowered module: {}",
                message.to_string()
            )
        });
        let text = lowered.print_to_string().to_string();
        assert!(
            text.contains("define void @azro_program_main(ptr"),
            "fixture {name}: no program entry:\n{text}"
        );
        assert!(
            !text.contains(" nsw ") && !text.contains(" nuw "),
            "fixture {name}: a wrapping operation carries a flag:\n{text}"
        );
        assert!(
            !text.contains(" undef") && !text.contains(" poison"),
            "fixture {name}: undef or poison:\n{text}"
        );
        assert!(
            text.contains("%azro.value = type { i64, i64 }"),
            "fixture {name}: the box type:\n{text}"
        );
        assert!(
            text.contains("declare i32 @azro_io_print_value(ptr, ptr)"),
            "fixture {name}: R3:\n{text}"
        );
        drop(lowered);
        let compiled = compile(&fixture, Optimization::Default);
        println!(
            "fixture {name}: LLVM {}, object {} bytes, IR {} -> {} bytes, {}",
            compiled.llvm_version,
            std::fs::metadata(&compiled.object_path).map_or(0, |meta| meta.len()),
            compiled.ir_before.len(),
            compiled.ir_after.len(),
            compiled.object_path.display()
        );
        cleanup(&compiled);
    }
}

#[test]
fn the_ir_has_the_constructs_of_the_mapping() {
    let _guard = lock();

    let wrap = text_of(&fixture("int_wrap_add"));
    assert!(wrap.contains(" = add i64 "), "wrapping add: {wrap}");
    assert!(
        wrap.contains(" = sub i64 "),
        "the smallest int is a subtraction: {wrap}"
    );

    let division = text_of(&fixture("int_floor_division"));
    assert!(
        division.contains("call i32 @azro_num_floor_div_i64(ptr, i64, i64, ptr)"),
        "{division}"
    );
    assert!(
        division.contains("icmp ne i32"),
        "the status is tested: {division}"
    );
    assert!(
        !division.contains(" sdiv "),
        "R5 is the reference implementation: {division}"
    );
    let remainder = text_of(&fixture("int_modulo"));
    assert!(
        remainder.contains("call i32 @azro_num_rem_i64(ptr, i64, i64, ptr)"),
        "{remainder}"
    );

    let recursion = text_of(&fixture("fn_recursion_factorial"));
    let recursion_name = abi::mangle_function("fn_recursion_factorial", "factorial");
    assert!(
        recursion.contains(&format!("define i64 @{recursion_name}(ptr, i64)")),
        "the static form of 4.1: {recursion}"
    );
    assert!(
        recursion.contains("phi i64 "),
        "the block parameter lowers to a phi: {recursion}"
    );
    assert!(
        recursion.contains(&format!("call i64 @{recursion_name}(")),
        "{recursion}"
    );
    assert!(
        recursion.contains("call i32 @azro_err_raise(ptr, i32 5)"),
        "the depth bracket raises code 5: {recursion}"
    );
    assert!(
        recursion.contains("icmp ugt i64"),
        "depth + 1 > max: {recursion}"
    );
    assert!(
        recursion.contains("getelementptr %azro.thread, ptr"),
        "the thread state fields: {recursion}"
    );
    assert!(
        recursion.contains("ret i64 0"),
        "the error return is the zero value: {recursion}"
    );
    assert!(
        !recursion.contains("define internal i64 @azro_program_main"),
        "the program entry is external"
    );

    let booleans = text_of(&fixture("fn_recursion_depth_200"));
    let even_name = abi::mangle_function("fn_recursion_depth_200", "is_even");
    assert!(
        booleans.contains(&format!("define internal i8 @{even_name}(ptr, i64)")),
        "a bool result is one byte: {booleans}"
    );
    assert!(
        booleans.contains("zext i1 to i8"),
        "a bool return: {booleans}"
    );
    assert!(
        booleans.contains("icmp ne i8"),
        "a bool parameter: {booleans}"
    );

    let joins = text_of(&fixture("logic_short_circuit"));
    assert!(
        joins.contains("phi %azro.value"),
        "a box passed as a block parameter: {joins}"
    );
    assert!(
        joins.contains("insertvalue %azro.value"),
        "the box is built from the zero box: {joins}"
    );

    let comparisons = text_of(&fixture("int_comparisons"));
    assert!(
        comparisons.contains("icmp slt i64") && comparisons.contains("icmp sge i64"),
        "{comparisons}"
    );

    let printed = text_of(&fixture("int_literals"));
    assert!(
        printed.contains("alloca %azro.value"),
        "a print slot in the entry block: {printed}"
    );
    assert!(
        printed.contains("call i32 @azro_io_print_value(ptr, ptr)"),
        "{printed}"
    );

    let looped = text_of(&fixture("while_break_continue"));
    assert!(
        looped.contains("phi i64 "),
        "the loop head's parameter: {looped}"
    );

    let body_only = text_of(&fixture("int_literals"));
    assert!(
        body_only.contains("br label %body"),
        "the module body has a prologue without a bracket: {body_only}"
    );
    assert!(
        !body_only.contains("old_depth"),
        "no depth bracket in the module body: {body_only}"
    );
}

#[test]
fn the_default_pipeline_runs_and_keeps_the_module_verified() {
    let _guard = lock();
    let compiled = compile(&fixture("while_loop"), Optimization::Default);
    assert_ne!(
        compiled.ir_before, compiled.ir_after,
        "the pipeline transforms the module"
    );
    assert_eq!(
        std::fs::read_to_string(&compiled.ir_before_path).expect("the IR file"),
        compiled.ir_before
    );
    assert_eq!(
        std::fs::read_to_string(&compiled.ir_after_path).expect("the IR file"),
        compiled.ir_after
    );
    let unoptimised = compile(&fixture("while_loop"), Optimization::None);
    assert_eq!(unoptimised.ir_before, unoptimised.ir_after, "no pass runs");
    cleanup(&compiled);
    cleanup(&unoptimised);
}

/// What a refusal must say: the variant, the position and the instruction.
fn assert_refused(error: CodegenError, instruction: &str, position: &str) {
    let CodegenError::Lowering(LoweringError::Unsupported {
        position: found,
        instruction: found_instruction,
        reason,
    }) = error
    else {
        panic!("the lowering must refuse {instruction}, got {error:?}");
    };
    assert_eq!(
        found, position,
        "the refusal names the position of {instruction}"
    );
    assert!(
        found_instruction.contains(instruction),
        "{found_instruction}"
    );
    assert!(!reason.is_empty());
}

#[test]
fn an_instruction_outside_the_slice_is_refused_with_its_position() {
    let _guard = lock();

    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.cfloat(2.5);
    f.print(&one);
    let options = options("refused", Optimization::None);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let error = compile_slice(&module("m", vec![f.finish()]), &options)
        .expect_err("const.float is outside the slice");
    assert_refused(error, "const.float", "@module/entry/1");
    assert!(!options.out_dir.exists(), "a refused module writes nothing");

    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let two = f.cint(2);
    f.binary(BinaryOp::IPow, &one, &two);
    let error = compile_slice(&module("m", vec![f.finish()]), &options)
        .expect_err("ipow is outside the slice");
    assert_refused(error, "ipow", "@module/entry/2");

    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.print(&one);
    let error =
        compile_slice(&module("m", vec![f.finish()]), &options).expect_err("print takes a box");
    assert_refused(error, "print", "@module/entry/1");

    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let two = f.cint(2);
    f.binary(BinaryOp::IShl, &one, &two);
    let error = compile_slice(&module("m", vec![f.finish()]), &options)
        .expect_err("the shift error needs R12");
    assert_refused(error, "ishl", "@module/entry/2");

    let mut g = FnBuilder::new("f", &[("a", Type::Float)], Type::None);
    g.ret(None);
    let error = compile_slice(&module("m", vec![g.finish()]), &options)
        .expect_err("a float parameter is outside the slice");
    assert_refused(error, "parameter a of type float", "@f");

    let slotted = azro_ir::Module {
        name: "m".to_owned(),
        slots: vec![SlotDecl {
            name: azro_ir::SlotId::new("x".to_owned()),
            comment: None,
        }],
        functions: Vec::new(),
    };
    let error =
        compile_slice(&slotted, &options).expect_err("a module-level slot is outside the slice");
    assert_refused(error, "module-level slot", "@$x");
}

/// The structural verifier runs first: an invalid module never reaches LLVM.
#[test]
fn a_module_the_typed_ir_verifier_refuses_never_reaches_llvm() {
    let options = options("unverified", Optimization::Default);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.ret(Some(&one));
    let error = compile_slice(&module("m", vec![f.finish()]), &options)
        .expect_err("a value returned from a none function fails V7");
    let CodegenError::Lowering(LoweringError::TypedIr(report)) = error else {
        panic!("{error:?}")
    };
    assert!(
        report.contains("V7") && report.contains("@module/entry/0"),
        "{report}"
    );
    assert!(!options.out_dir.exists());

    let context = Context::create();
    let mut g = FnBuilder::new("g", &[], Type::Int);
    let one = g.cint(1);
    g.jump("nowhere", &[&one]);
    let error = lower_module(&context, &module("m", vec![g.finish()]))
        .expect_err("a jump to a missing block fails V5");
    assert!(matches!(error, LoweringError::TypedIr(_)), "{error}");
}

/// The codes and the version the backend emits are the runtime's.
#[test]
fn the_backend_and_the_runtime_agree_on_the_abi_numbers() {
    for code in [
        ErrorCode::DivByZero,
        ErrorCode::IntDivOverflow,
        ErrorCode::ModByZero,
        ErrorCode::IntModOverflow,
        ErrorCode::StackOverflow,
        ErrorCode::Output,
        ErrorCode::Internal,
    ] {
        let runtime = match code {
            ErrorCode::DivByZero => azro_runtime::err::DIV_BY_ZERO,
            ErrorCode::IntDivOverflow => azro_runtime::err::INT_DIV_OVERFLOW,
            ErrorCode::ModByZero => azro_runtime::err::MOD_BY_ZERO,
            ErrorCode::IntModOverflow => azro_runtime::err::INT_MOD_OVERFLOW,
            ErrorCode::StackOverflow => azro_runtime::err::STACK_OVERFLOW,
            ErrorCode::Output => azro_runtime::err::OUTPUT,
            ErrorCode::Internal => azro_runtime::err::INTERNAL,
            _ => unreachable!(),
        };
        assert_eq!(abi::error_code(code), runtime, "{code}");
    }
    assert_eq!(abi::ABI_VERSION_1, azro_runtime::ABI_VERSION_1);
    assert_eq!(
        abi::kind_code(azro_ir::Kind::Int),
        u64::from(azro_runtime::kind::INT)
    );
    assert_eq!(
        abi::kind_code(azro_ir::Kind::Bool),
        u64::from(azro_runtime::kind::BOOL)
    );
    assert_eq!(azro_runtime::err::OK, abi::AZ_OK);
    assert_eq!(azro_runtime::ABI_VERSION_1, 65_536);
}
