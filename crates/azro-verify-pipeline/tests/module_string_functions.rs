//! A string bound at the top level is read by functions as a string box
//! (AZ-0203, the decision (562)): rule 9 of the string plan of the Typed IR
//! proves the box a module-level slot holds from the stores of the module, so
//! inside a function the string concatenates, compares, is given to a `str`
//! parameter and is returned from a `-> str` function.

use azro_ir::strings::ModuleStrings;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Instruction, Module, Op};
use azro_verify_pipeline::TranslationDiagnostic;

/// The string bound at the top level.
const LITERAL: &str = "s = \"abc\"\n";

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    azro_verify_pipeline::translate_module(&ast, "module_string_functions", source)
}

/// The module `source` translates to; the verifier admits it.
fn accepted(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("{source:?}: {diagnostics:?}"));
    verify_module(&module).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

fn instructions<'m>(module: &'m Module, name: &str) -> Vec<&'m Instruction> {
    function(module, name)
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

#[test]
fn a_module_level_string_compares_in_a_function() {
    for source in [
        format!("{LITERAL}fn f()\n    ? s == \"abc\"\nf()\n"),
        format!("{LITERAL}fn f()\n    ? \"abc\" == s\nf()\n"),
    ] {
        accepted(&source);
    }
}

#[test]
fn a_module_level_string_is_given_to_a_str_parameter_in_a_function() {
    accepted(&format!(
        "{LITERAL}fn h(p: str)\n    ? len(p)\nfn f()\n    ? h(s)\nf()\n"
    ));
}

#[test]
fn a_module_level_string_concatenates_in_a_function() {
    let module = accepted(&format!("{LITERAL}fn f()\n    ? s + \"d\"\nf()\n"));
    let plans = ModuleStrings::new(&module);
    let plan = plans.plan(function(&module, "f"));
    let mut concatenations = 0;
    for instruction in instructions(&module, "f") {
        if let Op::DynBinop { lhs, rhs, .. } = &instruction.op {
            assert!(
                plan.is_string_box(lhs) && plan.is_string_box(rhs),
                "{lhs} {rhs}"
            );
            concatenations += 1;
        }
    }
    assert_eq!(concatenations, 1);
}

#[test]
fn a_module_level_string_is_returned_by_a_str_function() {
    let module = accepted(&format!("{LITERAL}fn r() -> str\n    return s\n"));
    let reader = function(&module, "r");
    assert_eq!(reader.result, azro_ir::Type::Str);
    let loads: Vec<&Instruction> = instructions(&module, "r")
        .into_iter()
        .filter(|instruction| matches!(instruction.op, Op::LoadGlobal { .. }))
        .collect();
    assert_eq!(loads.len(), 1);
    let plans = ModuleStrings::new(&module);
    let plan = plans.plan(reader);
    let loaded = loads[0].result.as_ref().expect("the read has a result");
    assert!(plan.is_string_box(loaded) && plan.built.contains(loaded.as_str()));
    assert!(!plan.managed.contains(loaded.as_str()));
}

#[test]
fn the_four_constructs_of_a_function_are_admitted_together() {
    accepted(
        "s = \"abc\"\nfn show(x: str)\n    ? x\nfn read() -> str\n    return s\nfn concat()\n    \
         ? s + \"d\"\nfn same()\n    ? s == \"abc\"\nfn given()\n    ? show(s)\nconcat()\nsame()\n\
         given()\n? read()\n",
    );
}
