//! The state a nested function shares with its enclosing function lives in
//! a list or a dict that the nested function mutates (AZ-0186; the decision
//! (546)). A nested function reads a captured name by value where it is
//! defined, and a store of a plain name in a nested function binds a local
//! of its own call, as in the retired interpreter: the native path refuses
//! by name a body that reads the name before its assignment. The counter of
//! the language reference is the corpus case `fn_closure_counter`.

use azro_ir::verify::verify_module;
use azro_ir::{Op, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The first diagnostic of the refusal of `source`, which must be refused.
fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The function `name` of the module.
fn function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// The instructions of `function`, in order.
fn instructions(function: &azro_ir::Function) -> Vec<&azro_ir::Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

/// Among the operations of `function`: each `ClosureGet` as its index and
/// its result, and the list of each `ListSet` and of each `ListGet`.
fn accesses(function: &azro_ir::Function) -> (Vec<(u32, ValueId)>, Vec<ValueId>, Vec<ValueId>) {
    let mut captured = Vec::new();
    let mut stores = Vec::new();
    let mut gets = Vec::new();
    for instruction in instructions(function) {
        match &instruction.op {
            Op::ClosureGet { index, .. } => captured.push((
                *index,
                instruction
                    .result
                    .clone()
                    .expect("a closure read has a result"),
            )),
            Op::ListSet { list, .. } => stores.push(list.clone()),
            Op::ListGet { list, .. } => gets.push(list.clone()),
            _ => {}
        }
    }
    (captured, stores, gets)
}

/// The counter of the language reference: the list is made once, where the
/// counter is made, and captured by the nested function; the store of the
/// nested function goes through that list, as its two reads do. Nothing
/// rebinds a captured name.
#[test]
fn a_store_through_the_index_of_a_captured_list_reaches_the_list_of_the_enclosing_function() {
    let source = include_str!("../../azro-cli/tests/compat/L1/fn_closure_counter.az");
    let module = translated(source);
    let counter = function(&module, "make_counter");
    let mut lists = Vec::new();
    let mut closures = Vec::new();
    for instruction in instructions(counter) {
        match &instruction.op {
            Op::ListNew { .. } => {
                lists.push(instruction.result.clone().expect("`list.new` has a result"));
            }
            Op::FnClosure { captured, .. } => closures.push(captured.clone()),
            _ => {}
        }
    }
    assert_eq!(lists.len(), 1, "one list: the state of the counter");
    assert_eq!(closures.len(), 1, "one nested function");
    assert_eq!(closures[0], lists, "the nested function captures the list");
    let (captured, stores, gets) = accesses(function(&module, "<fn increment 6:5>"));
    // The nested function reads the one capture of its environment once; the
    // store and the two reads of its body go through the list that read gave.
    assert_eq!(captured.len(), 1, "one capture, read once");
    assert_eq!(captured[0].0, 0, "the first capture of the environment");
    let list = captured[0].1.clone();
    assert_eq!(stores.len(), 1, "one store: {stores:?}");
    assert_eq!(stores[0], list, "the store goes through the captured list");
    assert_eq!(gets.len(), 2, "two reads: {gets:?}");
    assert!(
        gets.iter().all(|read| *read == list),
        "the reads go through the captured list"
    );
}

/// The old form of the example, `let count = 0` and `count = count + 1`
/// written in the nested function: the store binds a local of the call of
/// the nested function, and the read of the name before its assignment is
/// refused by name where it stands (the interpreter printed `1` at each
/// call of the counter).
#[test]
fn a_store_of_a_captured_name_in_a_nested_function_binds_a_local_of_its_call() {
    let diagnostic = refused(
        "fn make_counter()\n    let count = 0\n    fn increment()\n        count = count + 1\n        \
         count\n    increment\n\n? make_counter()()\n",
    );
    assert_eq!(diagnostic.function, "make_counter");
    assert_eq!((diagnostic.line, diagnostic.column), (4, 17));
    assert_eq!(
        diagnostic.message,
        "`count`, which is neither a parameter nor a local of the function"
    );
}
