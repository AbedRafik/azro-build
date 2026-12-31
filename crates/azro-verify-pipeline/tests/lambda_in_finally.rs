//! A lambda written in a `finally` is translated on both paths of the `try` of
//! the `finally` and lifted once (AZ-0182; the decision (531)): the two paths
//! take the value of the one function the first path lifted, each through the
//! closure it builds from the locals it binds then, as a `try` in a `finally`
//! calls the function of its body (AZ-0175). Lifted twice under one name, the
//! module was refused by the verifier (V4). When the two paths do not give its
//! captures the same names of the same types, the lambda is refused by name at
//! its position, in the form of the refusals of a `finally`.

use std::collections::HashMap;

use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The reproducer of AZ-0182: the lambda of the `finally` was lifted under
/// one name on each path of the `try` of the `finally`.
const NESTED: &str = "try\n    ? 1 // 0\nfinally\n    ? [1, 2].map(x => x * 2)\n";

/// The clause binds the local the lambda captures to a value of the same
/// type: `2` in place of `1`.
const SAME_TYPE: &str = "fn f()\n    let x = 1\n    try\n        ? 1 // 0\n    catch e\n        x = 2\n    \
                        finally\n        ? [3].map(y => y + x)\n    ? x\nf()\n";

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

/// How many times the module declares the function `name`.
fn declarations(module: &Module, name: &str) -> usize {
    module
        .functions
        .iter()
        .filter(|function| function.name.as_str() == name)
        .count()
}

/// The values `function` takes of the lifted lambda `callee`, in the order
/// of the walk: `ref` when the lambda captures nothing, `closure(k)` when its
/// single capture is the box of the `int` constant `k`, `closure(?)` when it
/// is anything else.
fn takes(function: &Function, callee: &str) -> Vec<String> {
    let forms = forms(function);
    let defined: HashMap<&ValueId, &Op> = forms
        .iter()
        .filter_map(|(result, op)| result.as_ref().map(|result| (result, *op)))
        .collect();
    let constant = |value: &ValueId| match defined.get(value) {
        Some(Op::Box { operand }) => match defined.get(operand) {
            Some(Op::ConstInt(k)) => k.to_string(),
            _ => "?".to_owned(),
        },
        _ => "?".to_owned(),
    };
    forms
        .iter()
        .filter_map(|(_, op)| match op {
            Op::FnRef { callee: at } if at.as_str() == callee => Some("ref".to_owned()),
            Op::FnClosure {
                callee: at,
                captured,
            } if at.as_str() == callee => Some(format!(
                "closure({})",
                constant(captured.first().expect("a capture"))
            )),
            _ => None,
        })
        .collect()
}

#[test]
fn a_lambda_in_a_finally_is_lifted_once_and_taken_on_both_paths() {
    let module = module(NESTED);
    // The lambda is one function of the module, and the verifier accepts the
    // module: no function is declared twice (V4).
    assert_eq!(declarations(&module, "<lambda 4:18>"), 1);
    // The normal path and the caught path of the `try` of the `finally` each
    // take the value of that function once.
    assert_eq!(
        takes(function(&module, "module"), "<lambda 4:18>"),
        vec!["ref", "ref"]
    );
}

#[test]
fn a_lambda_in_a_finally_is_closed_over_on_both_paths_with_the_local_each_path_binds() {
    let module = module(SAME_TYPE);
    assert_eq!(declarations(&module, "<lambda 8:19>"), 1);
    // The normal path builds its closure from the box of `1`, the caught
    // path from the box the clause gave the name.
    assert_eq!(
        takes(function(&module, "f"), "<lambda 8:19>"),
        vec!["closure(1)", "closure(2)"]
    );
    // The lifted lambda receives the environment each closure builds, then
    // its own parameter.
    assert_eq!(function(&module, "<lambda 8:19>").params.len(), 2);
}

#[test]
fn a_lambda_in_the_clause_of_a_try_in_a_finally_is_lifted_once() {
    // The clause of the nested `try` is translated on each path of the outer
    // `try`: the lambda of the clause is lifted once too.
    let module = module(
        "try\n    ? 1 // 0\nfinally\n    try\n        ? 2 // 0\n    catch e\n        ? [1].map(k => \
         k + 1)\n",
    );
    assert_eq!(declarations(&module, "<lambda 7:19>"), 1);
    assert_eq!(
        takes(function(&module, "module"), "<lambda 7:19>"),
        vec!["ref", "ref"]
    );
}

#[test]
fn a_lambda_in_a_finally_whose_two_paths_give_its_captures_unalike_is_refused_by_name() {
    for (source, what) in [
        // The clause binds the local the lambda captures to a value of
        // another type.
        (
            "fn f()\n    let x = 1\n    try\n        ? 1 // 0\n    catch e\n        x = \"s\"\n    \
             finally\n        ? [3].map(y => y + x)\n    ? x\nf()\n",
            "`x` is an `int` on one path of the `try` and a `str` on the other",
        ),
        // The clause binds a local of that name alone: the normal path reads
        // the module-level binding of the name.
        (
            "y = 5\nfn f()\n    try\n        ? 1 // 0\n    catch e\n        let y = 7\n    finally\n        \
             ? [3].map(k => k + y)\n    ? y\nf()\n",
            "`y` is no local of the enclosing function on one path of the `try` and an `int` on the \
             other",
        ),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (8, 19),
            "{source:?}: {}:{}: {}",
            diagnostic.line,
            diagnostic.column,
            diagnostic.message
        );
        let construct = "a lambda inside the body of a `finally`, whose body reads";
        assert!(
            diagnostic.message.starts_with(construct),
            "{source:?}: {} does not name {construct:?}",
            diagnostic.message
        );
        assert!(
            diagnostic.message.contains(
                "the lambda is lifted into one function, and each path \
                                          builds its own closure of it"
            ),
            "{source:?}: {} does not state the lift once",
            diagnostic.message
        );
        assert!(
            diagnostic.message.contains(what),
            "{source:?}: {} does not state {what:?}",
            diagnostic.message
        );
        assert!(
            diagnostic.message.ends_with(
                "a lambda in a `finally` that reads a local the two paths do not give alike is \
                 outside this slice"
            ),
            "{source:?}: {}",
            diagnostic.message
        );
        let _: TranslationDiagnostic = diagnostic;
    }
}

#[test]
fn a_lambda_nested_in_two_finallys_is_lifted_once_and_taken_on_its_four_paths() {
    // The lambda of the deepest `finally` is translated four times: the two
    // paths of its `try`, on the two paths of the outer `try`. The clause of
    // the outer `try` gives the captured local the same type.
    let same = "fn f()\n    let x = 1\n    try\n        ? 1 // 0\n    catch e\n        x = 5\n    \
                finally\n        try\n            ? 2 // 0\n        finally\n            ? \
                [3].map(k => k + x)\nf()\n";
    let module = module(same);
    assert_eq!(declarations(&module, "<lambda 11:23>"), 1);
    assert_eq!(declarations(&module, "<try 8:9>"), 1);
    assert_eq!(
        takes(function(&module, "f"), "<lambda 11:23>"),
        vec!["closure(1)", "closure(1)", "closure(5)", "closure(5)"]
    );
    // With a value of another type in the clause, the refusal names the
    // lambda, where the paths part, and not the clause.
    let other = same.replace("x = 5", "x = \"s\"");
    let diagnostic = refused(&other);
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (11, 23),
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
