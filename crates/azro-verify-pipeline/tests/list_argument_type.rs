//! A scalar passed to a parameter annotated `list`, and a scalar returned
//! by a function whose result is annotated `list`, are type errors refused
//! by name before the lowering (AZ-0145; VERIFY-49, F2). Before, both were
//! admitted: the lowering boxed the scalar (RTMEM-29, the safety net that
//! stays in the lowering) and the list service refused the box at run time
//! with an internal error (`azro_list_append received an invalid box of
//! kind 1`). The argument is refused by the verifier of the Typed IR, which
//! reads the type of the parameter of the callee; the `ret` by the
//! translation, which reads the annotation of the result. A function whose
//! result is inferred keeps the boxing of its scalar `ret`.

use azro_ir::verify::verify_module;
use azro_ir::{Module, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// q7b of the review, `push(5)` for `fn push(xs: list)`: the verifier
/// refuses the bare scalar for the box parameter with the type error.
#[test]
fn a_scalar_passed_to_a_parameter_annotated_list_is_refused_with_a_type_error() {
    let module = translated("fn push(xs: list):\n    xs.append(4)\n\npush(5)\n? 1\n")
        .expect("the translation admits the module");
    let report = verify_module(&module).expect_err("a scalar is no list argument");
    assert_eq!(report.id, "V2", "{report}");
    assert!(
        report.message.contains("argument 1 of @push")
            && report.message.contains("expected list or dict, got int"),
        "{report}"
    );
}

/// A list passed to the parameter annotated `list` is admitted.
#[test]
fn a_list_passed_to_a_parameter_annotated_list_is_admitted() {
    let module = translated("fn push(xs: list):\n    xs.append(4)\n\nys = [1]\npush(ys)\n? 1\n")
        .expect("the translation admits the module");
    verify_module(&module).unwrap_or_else(|report| panic!("a list is a list argument: {report}"));
}

/// A scalar returned by a function whose result is annotated `list`, where
/// no path returns a list, is refused by the translation, at the `return`,
/// with the type error.
#[test]
fn a_scalar_returned_by_a_function_whose_result_is_list_is_refused_by_the_translation() {
    let source = "fn f() -> list:\n    return 0\n";
    let diagnostics = translated(source).expect_err("the native entry refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.function, "f", "{diagnostic:?}");
    assert!(
        diagnostic.message.contains("expected list, got int"),
        "{diagnostic:?}"
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 12),
        "{diagnostic:?}"
    );
}

/// The same refusal under `-> dict` (P3 of VERIFY-52): the rule on the
/// scalar `ret` covers the two annotations of a collection.
#[test]
fn a_scalar_returned_by_a_function_whose_result_is_dict_is_refused_by_the_translation() {
    let source = "fn f() -> dict:\n    return 0\n";
    let diagnostics = translated(source).expect_err("the native entry refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.function, "f", "{diagnostic:?}");
    assert!(
        diagnostic.message.contains("expected dict, got int"),
        "{diagnostic:?}"
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 12),
        "{diagnostic:?}"
    );
}

/// A scalar returned beside a list by a function whose result is annotated
/// `list` is admitted: the case `list_return_element` of the corpus, where
/// the scalar is boxed at its `ret` (RTMEM-29).
#[test]
fn a_scalar_returned_beside_a_list_by_a_function_whose_result_is_list_is_admitted() {
    let module = translated(
        "fn pick(xs: list, i: int) -> list:\n    if i < len(xs):\n        return xs[i]\n    \
         return 0\n\nxs = [5, 6]\nlet r = pick(xs, 5)\n",
    )
    .expect("the translation admits the program");
    let pick = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "pick")
        .expect("the function `pick`");
    assert_eq!(pick.result, Type::Dynamic, "the result is a box");
    verify_module(&module)
        .unwrap_or_else(|report| panic!("the verifier admits the program: {report}"));
}

/// A function whose result is inferred keeps the boxing of RTMEM-29: the
/// program that returns an element or `0` translates with a box for result
/// and passes the verifier.
#[test]
fn a_scalar_returned_by_a_function_whose_result_is_inferred_is_admitted() {
    let module = translated(
        "fn f(xs: list, flag):\n    if flag:\n        return xs[0]\n    return 0\n\nys = [6]\nlet r = \
         f(ys, 0)\n",
    )
    .expect("the translation admits the program");
    let f = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the function `f`");
    assert_eq!(f.result, Type::Dynamic, "the result is a box");
    verify_module(&module)
        .unwrap_or_else(|report| panic!("the verifier admits the program: {report}"));
}
