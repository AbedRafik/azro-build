//! A function value captured in an environment is read back as `function` in
//! the lifted function (AZ-0185; the decision (540)): a nested function calls
//! a sibling nested function, a lambda calls the function value it captures,
//! and both translate and verify. Before, the read of a capture was typed
//! `dynamic` whatever its capture, and a call of that binding was refused by
//! name ("a call of `a`, which is a local of the function"). The call is a
//! `dyn.call` of the read, as the call of a function value held by a local is;
//! a call of a captured value that is not a function value stays refused by
//! name.

use azro_ir::printer::print_function;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The sibling call of LANG-53 (F-L53-1): `b` calls `a`, a nested function
/// defined before it, and both are nested in `outer`.
const SIBLING: &str = "fn outer(n)\n    fn a(x)\n        return x + n\n    fn b(x)\n        return \
                       a(x) * 2\n    return b(1)\n? outer(1)\n";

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

fn verified(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The one function of `module` whose name starts with `prefix`.
fn function<'m>(module: &'m Module, prefix: &str) -> &'m Function {
    let found: Vec<&Function> = module
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with(prefix))
        .collect();
    assert_eq!(found.len(), 1, "one function starts with `{prefix}`");
    found[0]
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

/// The callees of the `dyn.call` instructions of `function`, in the order of
/// the walk.
fn dynamic_callees(function: &Function) -> Vec<ValueId> {
    forms(function)
        .iter()
        .filter_map(|(_, op)| match op {
            Op::DynCall { callee, .. } => Some(callee.clone()),
            _ => None,
        })
        .collect()
}

/// The value the only `closure.get` of `function` defines: the read of the
/// capture of the lifted function.
fn captured_read(function: &Function) -> ValueId {
    let reads = forms(function)
        .iter()
        .filter(|(_, op)| matches!(op, Op::ClosureGet { .. }))
        .map(|(result, _)| result.clone().expect("the read defines a value"))
        .collect::<Vec<_>>();
    assert_eq!(reads.len(), 1, "the reads of the captures: {reads:?}");
    reads[0].clone()
}

#[test]
fn a_nested_function_calls_a_sibling_nested_function_through_its_capture() {
    let module = verified(SIBLING);
    let b = function(&module, "<fn b 4:5>");
    // The capture of `a` is read back as a function value, and the call of
    // `a` is one `dyn.call` of that read.
    assert!(
        print_function(b).contains(" = closure.get %<fn b 4:5>.env, 0 -> function @4:5"),
        "{}",
        print_function(b)
    );
    assert_eq!(dynamic_callees(b), vec![captured_read(b)]);
}

#[test]
fn a_lambda_calls_the_function_value_it_captures() {
    let module = verified(
        "fn f()\n    let add = x => x + 1\n    let twice = y => add(y) + add(y)\n    return \
         twice(1)\n? f()\n",
    );
    let twice = function(&module, "<lambda 3:");
    assert_eq!(dynamic_callees(twice), vec![captured_read(twice); 2]);
    // The pipeline `y |> add` is the same call.
    let module = verified(
        "fn f()\n    let add = x => x + 1\n    let twice = y => y |> add\n    return twice(1)\n? \
         f()\n",
    );
    let twice = function(&module, "<lambda 3:");
    assert_eq!(dynamic_callees(twice), vec![captured_read(twice)]);
}

#[test]
fn a_lambda_calls_a_function_parameter_it_captures() {
    let module = verified(
        "fn f(g)\n    let twice = y => g(y) + g(y)\n    return twice(1)\nfn inc(x)\n    return x + \
         1\n? f(inc)\n",
    );
    let twice = function(&module, "<lambda 2:");
    assert_eq!(dynamic_callees(twice), vec![captured_read(twice); 2]);
}

#[test]
fn a_captured_function_value_is_the_callback_of_list_map() {
    let module = verified(
        "fn f()\n    let double = x => x * 2\n    let apply = (xs: list) => xs.map(double)\n    ? \
         apply([1, 2])\nf()\n",
    );
    let apply = function(&module, "<lambda 3:");
    let printed = print_function(apply);
    assert!(
        printed.contains("list.map %xs.p, %n1 -> dynamic"),
        "the callback is the read of the capture: {printed}"
    );
}

#[test]
fn a_captured_function_value_goes_where_a_function_is_expected() {
    // `use` calls its parameter, so the parameter is typed `function`: the
    // capture of `g` passes to it as the function value it is.
    verified(
        "fn use(g)\n    return g(2)\nfn f()\n    let g = y => y + 1\n    let h = x => use(g)\n    \
         return h(1)\n? f()\n",
    );
}

#[test]
fn a_captured_function_value_beside_an_arithmetic_operator_is_refused_by_name() {
    // The rule a local that holds a function value meets: the read typed
    // `function` is refused by name, where the read typed `dynamic` built an
    // operation the run time refused.
    let diagnostic =
        refused("fn f()\n    let g = y => y + 1\n    let h = x => g + 1\n    return h(1)\n? f()\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (3, 18),
        "{}",
        diagnostic.message
    );
    assert_eq!(diagnostic.message, "the operator `+` on a function");
}

#[test]
fn the_calls_of_captured_values_that_hold_no_function_stay_refused_by_name() {
    for (source, name) in [
        (
            "fn f()\n    let k = 3\n    let g = y => k(y)\n    return g(1)\n? f()\n",
            "k",
        ),
        (
            "fn f()\n    let xs = [1, 2]\n    let g = y => xs(y)\n    return g(1)\n? f()\n",
            "xs",
        ),
        (
            "fn f()\n    let s = \"ab\"\n    let g = y => s(y)\n    return g(1)\n? f()\n",
            "s",
        ),
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (3, 18),
            "{source:?}: {}:{}: {}",
            diagnostic.line,
            diagnostic.column,
            diagnostic.message
        );
        assert_eq!(
            diagnostic.message,
            format!("a call of `{name}`, which is a local of the function"),
            "{source:?}"
        );
    }
}
