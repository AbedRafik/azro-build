//! The lowering of a declaration (AZ-0303, `llvm23-1`): a function without
//! blocks names a function of another unit of the program by its mangled
//! symbol. The lowering emits it as an external declaration under that name,
//! with the signature a definition has and no body; a definition is lowered
//! as it was, and a module without a declaration lowers as it did.

#![cfg(feature = "llvm23-1")]
mod common;

use std::path::PathBuf;
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::lower::lower_module;
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use azro_ir::verify::verify_module;
use azro_ir::{FnName, Function, Param, SlotDecl, SlotId, Type, ValueId};
use common::{FnBuilder, module};
use inkwell::context::Context;

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The symbol of the function `f` of the unit `b`: the name of its
/// declaration in a unit that imports it.
fn symbol() -> String {
    abi::mangle_function("b", "f")
}

/// The declaration of `f` in the unit `a`: two parameters, a result, no
/// location, no slot and no block.
fn declaration() -> Function {
    Function {
        name: FnName::from(symbol()),
        params: vec![
            Param {
                name: ValueId::new("a".to_owned()),
                ty: Type::Int,
            },
            Param {
                name: ValueId::new("b".to_owned()),
                ty: Type::Int,
            },
        ],
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: Vec::new(),
    }
}

/// The module body of the unit `a`: it calls `@callee` with two ints and
/// prints the result.
fn body(callee: &str) -> Function {
    let mut body = FnBuilder::new("module", &[], Type::None);
    let x = body.cint(2);
    let y = body.cint(3);
    let r = body.call(callee, &[&x, &y], Type::Int);
    let boxed = body.boxed(&r, Type::Dynamic);
    body.print(&boxed);
    body.ret(None);
    body.finish()
}

/// The definition of `g` in the unit `a`: the sum of its two parameters.
fn definition() -> Function {
    let mut g = FnBuilder::new("g", &[("a", Type::Int), ("b", Type::Int)], Type::Int);
    let a = ValueId::new("a".to_owned());
    let b = ValueId::new("b".to_owned());
    let s = g.iadd(&a, &b);
    g.ret(Some(&s));
    g.finish()
}

/// The unit `a` with `functions`.
fn unit(functions: Vec<Function>) -> azro_ir::Module {
    let ir = module("a", functions);
    verify_module(&ir).expect("the unit verifies");
    ir
}

/// The text of the LLVM module `ir` lowers to, which the LLVM verifier accepts.
fn lowered(ir: &azro_ir::Module) -> String {
    let context = Context::create();
    let lowered = lower_module(&context, ir).unwrap_or_else(|error| panic!("{error}"));
    lowered.verify().unwrap_or_else(|message| {
        panic!(
            "the LLVM verifier rejected the lowered module: {}",
            message.to_string()
        )
    });
    lowered.print_to_string().to_string()
}

fn options(tag: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!(
            "azro-codegen-declarations-{tag}-{}",
            std::process::id()
        )),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

#[test]
fn a_declaration_lowers_to_an_external_declaration_and_no_definition() {
    let _guard = lock();
    let text = lowered(&unit(vec![declaration(), body(&symbol())]));
    assert!(
        text.contains(&format!("declare i64 @{}(ptr, i64, i64)\n", symbol())),
        "the declaration is external, with the signature of its parameters and its result:\n{text}"
    );
    let defines = text
        .lines()
        .filter(|line| line.starts_with("define") && line.contains(&format!("@{}(", symbol())))
        .count();
    assert_eq!(defines, 0, "no definition of the declaration:\n{text}");
    assert!(
        text.contains("define void @azro_program_main(ptr"),
        "the module body is defined:\n{text}"
    );
    assert!(
        text.contains(&format!("call i64 @{}(ptr", symbol())),
        "the call of the declaration names its symbol:\n{text}"
    );
    // The declaration is not mangled a second time, with the name of the
    // unit that holds it.
    assert!(
        !text.contains(&abi::mangle_function("a", &symbol())),
        "{text}"
    );
}

#[test]
fn a_definition_beside_a_declaration_lowers_as_it_did() {
    let _guard = lock();
    let text = lowered(&unit(vec![declaration(), definition(), body("g")]));
    assert!(
        text.contains("define internal i64 @azro_fn_1_a_1_g(ptr %0, i64 %1, i64 %2) {"),
        "a definition keeps its mangled name, its parameters and its internal linkage:\n{text}"
    );
    assert!(text.contains("call i64 @azro_fn_1_a_1_g(ptr"), "{text}");
    assert!(
        text.contains(&format!("declare i64 @{}(ptr, i64, i64)", symbol())),
        "{text}"
    );
}

#[test]
fn a_module_without_a_declaration_lowers_as_it_did() {
    let _guard = lock();
    let text = lowered(&unit(vec![definition(), body("g")]));
    assert!(
        !text
            .lines()
            .any(|line| line.starts_with("declare i64 @azro_fn_")),
        "no function of the module is declared:\n{text}"
    );
    assert_eq!(
        text.lines()
            .filter(|line| line.starts_with("define "))
            .count(),
        2,
        "the module body and the definition:\n{text}"
    );
}

#[test]
fn the_lowering_refuses_what_the_verifier_refuses() {
    let _guard = lock();
    let mut declaration = declaration();
    declaration.slots.push(SlotDecl {
        name: SlotId::from("t"),
        comment: None,
    });
    let error = lower_module(&Context::create(), &module("a", vec![declaration]))
        .expect_err("a declaration with a slot is refused");
    assert_eq!(
        error,
        azro_codegen::LoweringError::TypedIr(
            "typed-ir error V17 (declarations) at @azro_fn_1_b_1_f: the declaration @azro_fn_1_b_1_f carries a slot".to_owned()
        )
    );
}

#[test]
fn a_unit_with_a_declaration_compiles_to_an_object() {
    let _guard = lock();
    let options = options("object");
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let compiled = compile_slice(&unit(vec![declaration(), body(&symbol())]), &options)
        .unwrap_or_else(|error| panic!("the unit does not compile: {error}"));
    assert!(
        compiled
            .ir_before
            .contains(&format!("declare i64 @{}(ptr, i64, i64)", symbol())),
        "{}",
        compiled.ir_before
    );
    assert!(
        compiled.object_path.is_file(),
        "{} is missing",
        compiled.object_path.display()
    );
    let object = std::fs::read(&compiled.object_path).expect("the object file");
    assert!(
        object
            .windows(symbol().len())
            .any(|window| window == symbol().as_bytes()),
        "the object names the symbol of the declaration"
    );
    let _: PathBuf = options.out_dir;
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
