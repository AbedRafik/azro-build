//! The signals that leave the blocks of a `try` are refused by name at the
//! position of the construct (AZ-0157): a `return`, a `break` or a
//! `continue` in the lifted body or in the `catch` clause, and a `raise`, a
//! `return`, a `break` or a `continue` in the body of a `finally`. The
//! translation admits none of the latter, which ended before in the refusal
//! V5 of the verifier (the merge of the two dead paths of the `try`). A
//! `raise` the `try` handles and a `break` in a loop of the `finally`
//! translate to a module the verifier accepts.
//!
//! A `try` written in a `finally` is translated on both paths of the `try` of
//! the `finally` and lifted once: the two paths call the one function the
//! first lifted, each with the locals it binds then (AZ-0175; the decision
//! (524)); lifted twice under one name, the module was refused by the verifier
//! (V4). When the two paths do not give the body the same names of the same
//! types, the `try` is refused by name at its position.

use std::collections::HashMap;

use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The reproducer of LANG-48 (F2): the body of the nested `try` was lifted
/// under one name on each path of the `try` of the `finally`.
const NESTED: &str = "try\n    ? 1 // 0\nfinally\n    try\n        raise \"inner\"\n    catch e\n        ? \
                     e\n";

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

fn refused(source: &str) -> TranslationDiagnostic {
    translated(source)
        .expect_err("the program is refused")
        .remove(0)
}

fn module(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// How many times the module declares the function `name`.
fn declarations(module: &Module, name: &str) -> usize {
    module
        .functions
        .iter()
        .filter(|function| function.name.as_str() == name)
        .count()
}

/// The instructions of `function`, each as its result and its operation,
/// without its position.
fn forms(function: &Function) -> Vec<(Option<ValueId>, &Op)> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| (instruction.result.clone(), &instruction.op))
        .collect()
}

/// How many times the function `caller` calls `callee` through a guarded
/// call.
fn calls(module: &Module, caller: &str, callee: &str) -> usize {
    forms(function(module, caller))
        .iter()
        .filter(|(_, op)| matches!(op, Op::Call { callee: at, .. } if at.as_str() == callee))
        .count()
}

/// The environments the function `function` builds for the lifted body
/// `callee`, in the order of the walk: the single value each `fn.closure`
/// captures, when that value is the box of an `int` constant.
fn captured_constants(function: &Function, callee: &str) -> Vec<Option<i64>> {
    let forms = forms(function);
    let defined: HashMap<&ValueId, &Op> = forms
        .iter()
        .filter_map(|(result, op)| result.as_ref().map(|result| (result, *op)))
        .collect();
    let constant = |value: &ValueId| match defined.get(value) {
        Some(Op::Box { operand }) => match defined.get(operand) {
            Some(Op::ConstInt(k)) => Some(*k),
            _ => None,
        },
        _ => None,
    };
    forms
        .iter()
        .filter_map(|(_, op)| match op {
            Op::FnClosure {
                callee: at,
                captured,
            } if at.as_str() == callee => Some(captured.first().and_then(constant)),
            _ => None,
        })
        .collect()
}

#[test]
fn a_signal_in_the_body_of_a_finally_is_refused_by_name_at_its_position() {
    for (source, construct, line, column) in [
        (
            "? \"a\"\ntry\n    ? 1 // 0\ncatch e\n    ? \"caught\"\nfinally\n    raise \"in \
             finally\"\n",
            "a `raise` inside the body of a `finally`",
            7,
            5,
        ),
        (
            "fn f()\n    try\n        ? 1 // 0\n    finally\n        return 7\nf()\n",
            "a `return` inside the body of a `finally`",
            5,
            9,
        ),
        (
            "while 1\n    try\n        ? \"a\"\n    finally\n        break\n",
            "a `break` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
        (
            "while 1\n    try\n        ? \"a\"\n    finally\n        continue\n",
            "a `continue` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
        (
            "try\n    ? 1 // 0\nfinally\n    if 1\n        raise \"under an if\"\n",
            "a `raise` inside the body of a `finally`",
            5,
            9,
        ),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (line, column),
            "{source:?}: {}:{}: {}",
            diagnostic.line,
            diagnostic.column,
            diagnostic.message
        );
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
    }
}

#[test]
fn a_signal_in_the_body_or_the_clause_is_refused_by_name() {
    for (source, construct) in [
        (
            "fn f()\n    try\n        return 1\n    catch e\n        ? e\nf()\n",
            "a `return` inside the body of a `try`",
        ),
        (
            "fn f()\n    try\n        ? 1 // 0\n    catch e\n        return 1\nf()\n",
            "a `return` inside the body of a `catch`: the clause stands on the caught path of its \
             `try`",
        ),
        (
            "while 1\n    try\n        continue\n    catch e\n        ? e\n",
            "a `continue` inside the body of a `try`, outside a loop of the block",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
    }
}

#[test]
fn a_raise_the_try_handles_and_a_break_in_a_loop_of_the_finally_verify() {
    // A `raise` of the body reaches the clause.
    module("try\n    raise \"caught\"\ncatch e\n    ? e\n");
    // A `raise` of the clause ends the caught path alone.
    module("try\n    raise \"a\"\ncatch e\n    raise \"in catch\"\n");
    // The loop of the `finally` takes the `break` of its own body.
    module("try\n    ? 1\nfinally\n    while 1\n        break\n");
}

#[test]
fn a_try_in_a_finally_is_lifted_once_and_called_on_both_paths() {
    let module = module(NESTED);
    // The nested body is one function of the module, and the verifier accepts
    // the module: no function is declared twice (V4).
    assert_eq!(declarations(&module, "<try 4:5>"), 1);
    // The normal path and the caught path of the `try` of the `finally` each
    // call that function once.
    assert_eq!(calls(&module, "module", "<try 4:5>"), 2);
    assert_eq!(calls(&module, "module", "<try 1:1>"), 1);
}

#[test]
fn a_try_in_a_finally_is_called_on_both_paths_with_the_local_each_path_binds() {
    // The clause assigns the local the nested body reads, to a value of the
    // same type: the lifted body is one function, and each path builds its
    // environment from the value the name holds there.
    let source = "fn f()\n    let x = 1\n    try\n        ? 1 // 0\n    catch e\n        x = 2\n    \
                  finally\n        try\n            ? x\n        catch e\n            ? e\n    ? x\nf()\n";
    let module = module(source);
    assert_eq!(declarations(&module, "<try 8:9>"), 1);
    assert_eq!(calls(&module, "f", "<try 8:9>"), 2);
    // The lifted function receives the environment its call builds.
    assert_eq!(function(&module, "<try 8:9>").params.len(), 1);
    assert_eq!(
        captured_constants(function(&module, "f"), "<try 8:9>"),
        vec![Some(1), Some(2)]
    );
}

#[test]
fn a_try_in_a_finally_whose_two_paths_do_not_give_its_body_the_same_names_is_refused_by_name() {
    for (source, what) in [
        // The clause binds the local the nested body reads to a value of
        // another type.
        (
            "fn f()\n    let x = 1\n    try\n        ? 1 // 0\n    catch e\n        x = \"s\"\n    \
             finally\n        try\n            ? x\n        catch e\n            ? e\n    ? x\nf()\n",
            "`x` is an `int` on one path of the `try` and a `str` on the other",
        ),
        // The clause binds a local of that name alone: the normal path reads
        // the module-level binding of the name.
        (
            "y = 5\nfn f()\n    try\n        ? 1 // 0\n    catch e\n        let y = 7\n    finally\n        \
             try\n            ? y\n        catch e\n            ? e\n    ? y\nf()\n",
            "`y` is no local of the enclosing function on one path of the `try` and an `int` on the \
             other",
        ),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (8, 9),
            "{source:?}: {}:{}: {}",
            diagnostic.line,
            diagnostic.column,
            diagnostic.message
        );
        let construct = "a `try` inside the body of a `finally`";
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
        assert!(
            diagnostic.message.contains(what),
            "{source:?}: {} does not state {what:?}",
            diagnostic.message
        );
        let _: TranslationDiagnostic = diagnostic;
    }
}

#[test]
fn a_try_nested_in_two_finallys_is_lifted_once_and_called_on_its_four_paths() {
    // The deepest `try` is translated four times: the two paths of the `try`
    // of the `finally` it stands in, on the two paths of the outer `try`.
    let same = "let x = 1\ntry\n    ? 1 // 0\ncatch e\n    x = 5\nfinally\n    try\n        ? 2 \
               // 0\n    finally\n        try\n            ? x\n        catch f\n            ? f\n";
    let module = module(same);
    assert_eq!(declarations(&module, "<try 7:5>"), 1);
    assert_eq!(declarations(&module, "<try 10:9>"), 1);
    assert_eq!(calls(&module, "module", "<try 10:9>"), 4);
    assert_eq!(
        captured_constants(function(&module, "module"), "<try 10:9>"),
        vec![Some(1), Some(1), Some(5), Some(5)]
    );
    // The local the nested body reads is bound to another type by the clause
    // of the outer `try`: the refusal names the deepest `try`, where the
    // paths part, not the clause.
    let other = same.replace("x = 5", "x = \"s\"");
    let diagnostic = refused(&other);
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (10, 9),
        "{}",
        diagnostic.message
    );
    assert!(
        diagnostic.message.contains(
            "`x` is an `int` on one path of the `try` and a `str` on the \
                                    other"
        ),
        "{}",
        diagnostic.message
    );
}
