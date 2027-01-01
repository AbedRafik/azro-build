//! AZ-0193: the limit of a default value through a callee the translation
//! cannot name (the decision (549)). A default is bound by the compiler at a
//! call of a function it can name — a function of the file, a function value
//! whose function it knows, a method called on an instance whose class it
//! knows — and never at run time. A call that relies on a default through a
//! parameter, a local holding a function or `self` gives its arguments as
//! written to R13, which answers `wrong number of arguments: expected <p>,
//! got <n>` when one is missing; a keyword argument on such a callee is
//! refused by name. These tests PIN the behaviour as it stands: each was
//! green when it was written and no line of the compiler moved with them.

use azro_ir::Op;
use azro_ir::verify::verify_module;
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

/// The operations of `function`, in order.
fn ops(function: &azro_ir::Function) -> Vec<&Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect()
}

/// The calls through a value of `function`, in order: the number of their
/// positional arguments and of their keyword arguments.
fn dyn_calls(function: &azro_ir::Function) -> Vec<(usize, usize)> {
    ops(function)
        .iter()
        .filter_map(|op| match op {
            Op::DynCall { args, kwargs, .. } => Some((args.len(), kwargs.len())),
            _ => None,
        })
        .collect()
}

/// The names of the functions of the module that a `call` of any of its
/// functions reaches, once each and in the order of the names.
fn called_functions(module: &azro_ir::Module) -> Vec<String> {
    let mut names: Vec<String> = module
        .functions
        .iter()
        .flat_map(|function| ops(function))
        .filter_map(|op| match op {
            Op::Call { callee, .. } => Some(callee.as_str().to_owned()),
            _ => None,
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

/// `fn g(a, b = 2)` reached through a parameter: the callee is a value the
/// translation cannot name, so the call gives its argument as written to
/// R13, which refuses the missing one at run time (the error 12). The helper
/// of the default exists, as the definition of `g` lifts it, and no call
/// reaches it.
#[test]
fn a_call_relying_on_a_default_through_a_parameter_is_admitted_with_its_argument_alone() {
    let module = translated(
        "fn g(a, b = 2)\n    return a + b\nfn apply(f, x)\n    return f(x)\n? apply(g, 1)\n",
    );
    assert!(
        function(&module, "<default of b in g>").params.is_empty(),
        "the definition lifts the helper of the default"
    );
    assert_eq!(dyn_calls(function(&module, "apply")), [(1, 0)]);
    assert!(
        !called_functions(&module)
            .iter()
            .any(|callee| callee.starts_with("<default of")),
        "{:?}",
        called_functions(&module)
    );
}

/// A keyword argument on a callee the translation cannot name is refused by
/// name, at the call's position.
#[test]
fn a_keyword_argument_through_a_parameter_is_refused_by_name() {
    let diagnostic = refused(
        "fn g(a, b = 2)\n    return a + b\nfn apply(f, x)\n    return f(x, b = 5)\n? apply(g, 1)\n",
    );
    assert_eq!(diagnostic.message, "a call with keyword arguments");
    assert_eq!(diagnostic.function, "apply");
    assert_eq!((diagnostic.line, diagnostic.column), (4, 12));
}

/// On an instance whose class the translation knows, the method the class
/// names binds the default; through `self`, whose class may be a subclass
/// with an override, the call gives its argument as written.
#[test]
fn a_method_on_a_known_instance_binds_its_default_and_self_waits_for_the_run_time() {
    let module = translated(
        "class P\n    fn m(self, a, b = 2)\n        return a + b\n    fn run(self)\n        \
         return self.m(1)\nlet p = P()\n? p.m(1)\n? p.run()\n",
    );
    let on_instance: Vec<usize> = ops(function(&module, "module"))
        .iter()
        .filter_map(|op| match op {
            Op::InstanceCall { name, args, .. } if name == "m" => Some(args.len()),
            _ => None,
        })
        .collect();
    assert_eq!(on_instance, [2], "`p.m(1)` receives the default bound");
    assert_eq!(
        called_functions(&module),
        ["<default of b in <class P>.m>".to_owned()],
        "the helper of the default is called once, for `p.m(1)`"
    );
    let run = function(&module, "<class P>.run");
    assert!(
        ops(run).iter().any(|op| matches!(
            op,
            Op::InstanceCall { name, args, .. } if name == "m" && args.len() == 1
        )),
        "`self.m(1)` gives its argument as written: {:?}",
        ops(run)
    );
}

const CASE: &str = include_str!("../../azro-cli/tests/compat/L1/default_value_unnamed_callee.az");

/// The corpus case translates and verifies: the line printed before the
/// error comes from the call by name, which binds the default; the call
/// through the parameter gives one argument and reaches no helper.
#[test]
fn the_corpus_case_translates_with_one_call_through_the_parameter_and_no_helper() {
    let module = translated(CASE);
    assert_eq!(
        called_functions(&module),
        [
            "<default of b in g>".to_owned(),
            "apply".to_owned(),
            "g".to_owned(),
        ],
        "by name: the default is bound; through the parameter: no helper"
    );
    assert_eq!(dyn_calls(function(&module, "apply")), [(1, 0)]);
    // Two parameters in the Typed IR: R13 counts them and knows no default.
    assert_eq!(function(&module, "g").params.len(), 2);
}
