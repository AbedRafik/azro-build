//! A store inside the body of a `try` to a name that is a module-level
//! binding follows the rule of a store in a plain function (AZ-0157): a
//! local of the function — here the lifted one —, which the enclosing
//! function never sees and the module-level slot never takes. The same
//! statements through a plain function and through a lifted body build the
//! same forms, and the store that would diverge from the rule, to a local
//! of the enclosing function, is refused by name.

use azro_ir::printer::print_function;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn module(source: &str) -> Module {
    let module = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function<'m>(module: &'m Module, prefix: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str().starts_with(prefix))
        .unwrap_or_else(|| panic!("no function `{prefix}`"))
}

/// The forms a function builds: each instruction as its result and its
/// operation, without its position.
fn forms(function: &Function) -> Vec<String> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| match &instruction.result {
            Some(result) => format!("{result} = {:?}", instruction.op),
            None => format!("- = {:?}", instruction.op),
        })
        .collect()
}

/// The functions of `module` that hold a `store.box`, a write of a
/// module-level slot.
fn functions_storing(module: &Module) -> Vec<&str> {
    module
        .functions
        .iter()
        .filter(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| block.instrs.iter())
                .any(|instruction| matches!(instruction.op, Op::StoreBox { .. }))
        })
        .map(|function| function.name.as_str())
        .collect()
}

#[test]
fn a_store_to_a_module_level_binding_builds_the_same_forms_in_a_plain_function_and_in_a_lifted_body()
 {
    let plain = module("g = 1\nfn f()\n    g = 2\n    ? g\nf()\n? g\n");
    let lifted = module(
        "g = 1\nfn f()\n    try\n        g = 2\n        ? g\n    catch e\n        ? e\n    ? g\nf()\n? \
         g\n",
    );
    // The lifted body builds what the plain function builds: a constant and
    // a print, no load and no store of the module-level slot.
    let plain_forms = forms(function(&plain, "f"));
    assert_eq!(plain_forms, forms(function(&lifted, "<try")));
    assert!(
        plain_forms
            .iter()
            .all(|form| !form.contains("Global") && !form.contains("StoreBox")),
        "a module-level form in the store: {plain_forms:?}"
    );
    // A module-level slot is written by the module body alone, when a
    // function reads the binding: neither the plain function nor the lifted
    // body stores into it.
    for module in [&plain, &lifted] {
        assert!(
            functions_storing(module)
                .iter()
                .all(|name| *name == "module"),
            "a function stores a module-level slot: {:?}",
            functions_storing(module)
        );
    }
    // The read after the `try` loads the module-level binding, as a read of
    // a plain function does before it stores.
    assert!(print_function(function(&lifted, "f")).contains("load.global"));
}

#[test]
fn a_store_in_the_body_to_a_local_of_the_enclosing_function_is_refused_by_name() {
    let source = "fn f()\n    let g = 1\n    try\n        g = 2\n    catch e\n        ? e\n    ? \
                  g\nf()\n";
    let diagnostic = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0);
    assert!(
        diagnostic.message.contains(
            "an assignment to `g` inside the body of a `try`, where `g` is a local of \
                       the enclosing function"
        ),
        "{}",
        diagnostic.message
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (4, 9),
        "{}",
        diagnostic.message
    );
    let _: TranslationDiagnostic = diagnostic;
}
