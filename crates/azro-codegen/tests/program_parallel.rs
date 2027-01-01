//! A unit the lowering refuses is named with several jobs as with one
//! (AZ-0122; the mechanism of AZ-0324): a test of the lowering alone
//! refuses through the library, not the commands. The program of three
//! files is translated by [`translate_program`], then the Typed IR of a unit
//! that is not the entry is replaced by a module built by hand
//! ([`refusing`]) that the lowering refuses: a `dyn.binop AZOP_ADD` whose
//! right operand is the result of a `list.get`, a box the string plan does
//! not prove a string box on every edge (`lower.rs`, `NOT_A_CONCATENATION`).
//! The translation of an ordinary file no longer writes that shape
//! (AZ-0324), so the module is built at the level of the Typed IR, with the
//! fixture builder of `azro-ir`'s structures. [`compile_program_with_jobs`]
//! with three jobs names the unit and returns the refusal of the lowest
//! index; no executable is written, since nothing is linked once a unit is
//! refused, whatever the objects of the units lowered at the same time.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::{Path, PathBuf};

use azro_codegen::program::{
    ProgramCodegenError, TranslatedProgram, compile_program_with_jobs, translate_program,
};
use azro_codegen::{CodegenError, CompileOptions, LoweringError};
use azro_ir::{Type, verify::verify_module};
use common::FnBuilder;

use azro_verify_pipeline::MODULE_BODY;

/// `mathx.az`: `add`, which the unit exports.
const MATHX: &str = "fn add(a: int, b: int) -> int:\n    a + b\n\nexport add\n";

/// `util.az`: it imports `mathx` for `add`, which `greet` calls, and exports
/// `greet`.
const UTIL: &str = "import mathx\n\nfn greet(name: str) -> str:\n    let n = mathx.add(2, 3)\n    \
                    $\"Hello, $name! ${n}\"\n\nexport greet\n";

/// `main.az`: it imports `util` and calls `util.greet("world")`.
const MAIN: &str = "import util\n\n? util.greet(\"world\")\n";

/// The program of three files under a fresh folder of the temporary files:
/// `mathx.az`, `util.az` and the entry `main.az`, which it returns.
fn three_files(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "azro-codegen-parallel-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the folder of the program");
    std::fs::write(dir.join("mathx.az"), MATHX).expect("the unit is written");
    std::fs::write(dir.join("util.az"), UTIL).expect("the unit is written");
    let entry = dir.join("main.az");
    std::fs::write(&entry, MAIN).expect("the entry is written");
    entry
}

/// The module of a unit the lowering refuses: `joined` concatenates the box
/// of a string literal with an element read from a list, the shape of
/// `"x" + xs[0]`, in the Typed IR the translation wrote before AZ-0324. The
/// element is the result of a `list.get`, which the string plan never proves
/// a string box, so the lowering refuses the addition. The shape passes the
/// structural verifier of the Typed IR.
fn refusing() -> azro_ir::Module {
    let mut f = FnBuilder::new("joined", &[], Type::Int);
    let a = f.cstr("a");
    let element = f.boxed(&a, Type::Dynamic);
    let list = f.list_new(&[&element]);
    let zero = f.cint(0);
    let read = f.list_get(&list, &zero);
    let x = f.cstr("x");
    let literal = f.boxed(&x, Type::Dynamic);
    let _joined = f.str_add(&literal, &read);
    let one = f.cint(1);
    f.ret(Some(&one));
    let module = common::module("util", vec![f.finish()]);
    verify_module(&module).expect("the refusing unit is valid Typed IR");
    module
}

/// The module of an entry the lowering refuses: its body holds the same
/// addition, under the name of the module body.
fn refusing_entry() -> azro_ir::Module {
    let mut f = FnBuilder::new(MODULE_BODY, &[], Type::None);
    let a = f.cstr("a");
    let element = f.boxed(&a, Type::Dynamic);
    let list = f.list_new(&[&element]);
    let zero = f.cint(0);
    let read = f.list_get(&list, &zero);
    let x = f.cstr("x");
    let literal = f.boxed(&x, Type::Dynamic);
    let _joined = f.str_add(&literal, &read);
    f.ret(None);
    common::module("main", vec![f.finish()])
}

/// Replaces the Typed IR of the unit whose module name is `name` by
/// `module`, and its exports by the functions that module defines.
fn replace(program: &mut TranslatedProgram, name: &str, module: azro_ir::Module) {
    let unit = program
        .units
        .iter_mut()
        .find(|unit| unit.module_name == name)
        .unwrap_or_else(|| panic!("no unit `{name}`"));
    unit.translated.exports = module
        .functions
        .iter()
        .map(|function| function.name.as_str().to_owned())
        .filter(|function| function != MODULE_BODY)
        .collect();
    unit.translated.module = module;
}

/// The options of the compilation: the work folder under `dir`, the stem the
/// driver ignores for the units.
fn options(dir: &Path) -> CompileOptions {
    CompileOptions {
        optimization: Default::default(),
        out_dir: dir.join("work"),
        stem: String::from("program"),
        target_triple: None,
    }
}

/// The runtime static library the native entry links.
fn runtime() -> PathBuf {
    azro_codegen::link::locate_runtime_staticlib().expect("the runtime static library is found")
}

/// A unit the lowering refuses is named with several jobs as with one: the
/// program of three files whose second unit, `util.az`, holds the addition
/// the lowering refuses, compiled with three jobs, answers the refusal of
/// that unit, which names the operation and the operand not proved. No
/// executable is written: nothing is linked once a unit is refused.
#[test]
fn a_unit_the_lowering_refuses_is_named_with_several_jobs() {
    let entry = three_files("refused");
    let dir = entry
        .parent()
        .expect("the folder of the program")
        .to_path_buf();
    let mut translated = translate_program(&entry).expect("the program is translated");
    replace(&mut translated, "util", refusing());
    let output = dir.join("program");
    let error = compile_program_with_jobs(&translated, &options(&dir), runtime(), &output, 3)
        .expect_err("the lowering refuses the unit");
    let ProgramCodegenError::Codegen { unit, error } = error else {
        panic!("a unit is refused, got {error:?}");
    };
    assert_eq!(unit, Path::new("util.az"), "the unit is named");
    let CodegenError::Lowering(LoweringError::Unsupported { instruction, .. }) = error else {
        panic!("the lowering refuses the concatenation, got {error:?}");
    };
    assert!(
        instruction.starts_with("dyn.binop AZOP_ADD on ")
            && instruction.ends_with(" is not proved a string box on every edge"),
        "{instruction}"
    );
    assert!(!output.exists(), "no executable is written");
    let _ = std::fs::remove_dir_all(&dir);
}

/// With several jobs the refusal of the lowest index is returned: the second
/// unit and the entry are both refused by the lowering, and three jobs name
/// the second unit, `util.az`, as one job does. No executable is written on
/// either path.
#[test]
fn with_several_jobs_the_refusal_of_the_lowest_index_is_returned() {
    for jobs in [1, 3] {
        let entry = three_files("lowest");
        let dir = entry
            .parent()
            .expect("the folder of the program")
            .to_path_buf();
        let mut translated = translate_program(&entry).expect("the program is translated");
        replace(&mut translated, "util", refusing());
        replace(&mut translated, "main", refusing_entry());
        let output = dir.join("program");
        let error =
            compile_program_with_jobs(&translated, &options(&dir), runtime(), &output, jobs)
                .expect_err("the lowering refuses two units");
        let ProgramCodegenError::Codegen { unit, error } = error else {
            panic!("{jobs} jobs: a unit is refused, got {error:?}");
        };
        assert_eq!(
            unit,
            Path::new("util.az"),
            "{jobs} jobs: the unit of the lowest index"
        );
        let CodegenError::Lowering(LoweringError::Unsupported { instruction, .. }) = error else {
            panic!("{jobs} jobs: the lowering refuses the concatenation, got {error:?}");
        };
        assert!(
            instruction.starts_with("dyn.binop AZOP_ADD on ")
                && instruction.ends_with(" is not proved a string box on every edge"),
            "{jobs} jobs: {instruction}"
        );
        assert!(!output.exists(), "{jobs} jobs: no executable is written");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
