//! The call path of a `mem explicit` function (AZ-0145; VERIFY-49, F3 and
//! F6): a call of a function that returns a list, and a parameter annotated
//! `list`, are refused by name with E-MEM-MANAGED, as the list forms are
//! (`list_values.rs`): the function holds owners and references alone, and
//! the callee would create a managed object on its call path. A local
//! assigned the same value in both arms of an `if` is read after the merge.

use azro_ir::Module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

const MEM_MANAGED: &str = "E-MEM-MANAGED";

fn diagnostics(source: &str) -> Vec<TranslationDiagnostic> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the native entry refuses the file")
}

fn refused(source: &str, function: &str, parts: &[&str]) -> TranslationDiagnostic {
    let diagnostics = diagnostics(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = diagnostics.into_iter().next().expect("one diagnostic");
    assert_eq!(diagnostic.function, function, "{diagnostic:?}");
    for part in parts {
        assert!(
            format!("{diagnostic:?}").contains(part),
            "the refusal does not name {part:?}: {diagnostic:?}"
        );
    }
    diagnostic
}

fn translated(source: &str) -> Module {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect("the file translates")
}

/// q8 of the review: before, the call was admitted and the compiled `f` held
/// a slot of handle for the list `build` creates on its call path.
#[test]
fn a_call_returning_a_list_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    let diagnostic = refused(
        "fn build(n: int) -> list:\n    return [n]\n\nfn f() mem explicit -> int:\n    \
         let ys = build(3)\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a call of `build` returning a list inside a `mem explicit` function",
            "a `mem explicit` function creates no managed object",
        ],
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 14),
        "{diagnostic:?}"
    );
}

/// The wording of the refusal of F3 for a `-> dict` callee (AZ-0099, slice
/// 4d; the condition 2 of the review VERIFY-56): the call is named as
/// returning a dict and the rule names a dict as the managed object.
#[test]
fn the_refusal_of_a_call_returning_a_dict_names_a_dict_as_the_managed_object() {
    refused(
        "fn build() -> dict:\n    return {\"a\": 1}\n\nfn f() mem explicit -> int:\n    \
         let d = build()\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a call of `build` returning a dict",
            "a dict is a managed object",
        ],
    );
}

/// The refusal is that of the explicit domain alone.
#[test]
fn the_same_call_inside_an_ordinary_function_translates() {
    translated(
        "fn build(n: int) -> list:\n    return [n]\n\nfn h() -> int:\n    let ys = build(3)\n    \
         return 0\n",
    );
}

/// q13 of the review: before, the function was admitted and its parameter
/// carried the handle of a list of the managed heap.
#[test]
fn a_list_parameter_of_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    refused(
        "fn f(xs: list) mem explicit -> int:\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a parameter annotated `list` inside a `mem explicit` function",
            "a `mem explicit` function creates no managed object",
        ],
    );
    translated("fn h(xs: list) -> int:\n    return 0\n");
}

/// A dict is a managed object as a list is (AZ-0099, slice 4d): a parameter
/// annotated `dict` and a call of a callee annotated `-> dict` are refused
/// inside a `mem explicit` function by the same rule (the merge of the two
/// slices). The text of the refusal of the call names a list for every
/// callee whose result is a box (the record (296) of the Director).
#[test]
fn a_dict_parameter_and_a_call_returning_a_dict_inside_a_mem_explicit_function_are_refused() {
    refused(
        "fn f(d: dict) mem explicit -> int:\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a parameter annotated `dict` inside a `mem explicit` function",
            "a `mem explicit` function creates no managed object",
        ],
    );
    translated("fn h(d: dict) -> int:\n    return 0\n");
    refused(
        "fn build() -> dict:\n    return {\"a\": 1}\n\nfn f() mem explicit -> int:\n    \
         let d = build()\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a call of `build`",
            "inside a `mem explicit` function",
            "a `mem explicit` function creates no managed object",
        ],
    );
    translated(
        "fn build() -> dict:\n    return {\"a\": 1}\n\nfn h() -> int:\n    let d = build()\n    \
         return 0\n",
    );
}

/// q1 and q4 of the review: before, the read after the merge was refused
/// with "`ys`, which is neither a parameter nor a local of the function".
#[test]
fn a_local_assigned_the_same_value_in_both_arms_of_an_if_is_read_after_the_merge() {
    translated(
        "fn f(xs: list) -> int:\n    if len(xs) > 0:\n        ys = xs\n    else:\n        \
         ys = xs\n    return len(ys)\n",
    );
}
