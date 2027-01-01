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
/// a slot of handle for the list `build` creates on its call path. The text
/// names a list, the collection the annotation `-> list` of the callee
/// declares (AZ-0320): the translation reads that annotation at the call as
/// it reads `-> dict`. A callee without an annotation is named by the test
/// below, with no kind (VERIFY-63, R4).
#[test]
fn a_call_returning_a_list_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    let diagnostic = refused(
        "fn build(n: int) -> list:\n    return [n]\n\nfn f() mem explicit -> int:\n    \
         let ys = build(3)\n    return 0\n",
        "f",
        &[
            MEM_MANAGED,
            "a call of `build` returning a list inside a `mem explicit` function",
            "a list is a managed object",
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

/// R4 of the review VERIFY-63: the result of an unannotated callee is a box
/// when its `return` statements do not agree (`int` beside `str`), or when a
/// path of its body ends without a `return` (`int`); it never builds a list.
/// Before, the refusal named a list, a kind the callee does not build. The
/// refusal names what the callee does — it puts a managed object on the call
/// path of its caller — and no kind; the position is still the call's.
#[test]
fn the_refusal_of_a_call_of_an_unannotated_callee_names_no_kind_the_callee_does_not_build() {
    let shapes = [
        (
            "an `int` beside a `str`",
            "fn pick(n: int):\n    if n > 0:\n        return 1\n    return \"x\"\n\nfn f() mem \
             explicit -> int:\n    let d = pick(1)\n    return 0\n",
            "pick",
            (7, 13),
        ),
        (
            "an `int` beside a path without a `return`",
            "fn maybe(n: int):\n    if n > 0:\n        return n\n\nfn f() mem explicit -> int:\n    \
             let d = maybe(1)\n    return 0\n",
            "maybe",
            (6, 13),
        ),
    ];
    for (name, source, callee, position) in shapes {
        // The premise of the shape: the callee returns no list.
        let ordinary = translated(&source.replacen(" mem explicit -> int:", " -> int:", 1));
        let returned = ordinary
            .functions
            .iter()
            .find(|function| function.name.as_str() == callee)
            .expect("the callee")
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .any(|instruction| azro_ir::printer::print_instruction(instruction).contains("list."));
        assert!(!returned, "{name}: the callee builds a list");
        let diagnostic = refused(
            source,
            "f",
            &[
                MEM_MANAGED,
                &format!(
                    "a call of `{callee}` returning a boxed value inside a `mem explicit` function"
                ),
                "the result is a box, a managed object the callee puts on the call path of its caller",
                "a `mem explicit` function creates no managed object",
            ],
        );
        let text = format!("{diagnostic:?}");
        for kind in ["a list", "a dict"] {
            assert!(
                !text.contains(kind),
                "{name}: the refusal names {kind}, a kind the callee does not build: {text}"
            );
        }
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            position,
            "{name}: the position of the call: {text}"
        );
    }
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
/// slices). The text of the refusal of the call names a dict when the callee
/// is annotated `-> dict`, and a boxed value of no kind otherwise
/// (VERIFY-63, R4; the record (296) of the Director).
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
