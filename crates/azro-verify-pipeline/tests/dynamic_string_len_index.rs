//! `len(x)` and `x[i]` on a value typed `dynamic` that holds a string at run
//! time (AZ-0200, the decision (559)): admitted to the string forms, `str.len`
//! and `str.get`, when the translation proves the value a string box on every
//! path reaching the use. Since AZ-0359 (the decision (B-78)) a value a path
//! gives a string and another path another kind is admitted too: a string
//! kind test on the box, `str.len` or `str.get` on the string arm, the rule of
//! a list (`list.len`, `list.get`) on the other arm. A box no path can give a
//! string keeps the rule of a list alone.

use azro_ir::verify::verify_module;
use azro_ir::{Module, Op};
use azro_verify_pipeline::TranslationDiagnostic;

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the program parses");
    azro_verify_pipeline::translate_module(&ast, "dynamic_string_len_index", source)
}

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn accepted(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The operations of every function of the module, lifted lambdas included,
/// in the order of their blocks.
fn ops(module: &Module) -> Vec<Op> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(|instruction| instruction.op.clone())
        .collect()
}

fn count(ops: &[Op], is: fn(&Op) -> bool) -> usize {
    ops.iter().filter(|op| is(op)).count()
}

fn is_str_len(op: &Op) -> bool {
    matches!(op, Op::StrLen { .. })
}

fn is_str_get(op: &Op) -> bool {
    matches!(op, Op::StrGet { .. })
}

fn is_list_len(op: &Op) -> bool {
    matches!(op, Op::ListLen { .. })
}

fn is_list_get(op: &Op) -> bool {
    matches!(op, Op::ListGet { .. })
}

fn is_kind_test(op: &Op) -> bool {
    matches!(op, Op::KindTest { .. })
}

fn no_list_form(ops: &[Op]) {
    assert!(
        !ops.iter().any(|op| {
            matches!(
                op,
                Op::ListGet { .. }
                    | Op::ListLen { .. }
                    | Op::ListNew { .. }
                    | Op::ListAppend { .. }
            )
        }),
        "a list form in {ops:?}"
    );
}

fn no_string_form(ops: &[Op]) {
    assert!(
        !ops.iter()
            .any(|op| matches!(op, Op::StrGet { .. } | Op::StrLen { .. })),
        "a string form in {ops:?}"
    );
}

/// The two forms of a string exactly: one `str.len` and one `str.get`, in
/// the functions of the lifted lambdas or of the nested function alone, and
/// no form of a list.
fn len_and_index_of_a_string(module: &Module) {
    let ops = ops(module);
    assert_eq!(count(&ops, is_str_len), 1, "{ops:?}");
    assert_eq!(count(&ops, is_str_get), 1, "{ops:?}");
    no_list_form(&ops);
}

/// The dynamic form of `len` on a box a path gives a string and another
/// path another kind (AZ-0359): the module is admitted and passes the
/// verifier; a string kind test is built, `str.len` sits on its string arm
/// and `list.len` on the other arm.
fn dynamic_len(source: &str) {
    let ops = ops(&accepted(source));
    assert!(count(&ops, is_kind_test) > 0, "a string kind test: {ops:?}");
    assert_eq!(count(&ops, is_str_len), 1, "{ops:?}");
    assert_eq!(count(&ops, is_list_len), 1, "{ops:?}");
}

/// The dynamic form of an index on such a box (AZ-0359): a string kind test,
/// `str.get` on its string arm and `list.get` on the other arm.
fn dynamic_index(source: &str) {
    let ops = ops(&accepted(source));
    assert!(count(&ops, is_kind_test) > 0, "a string kind test: {ops:?}");
    assert_eq!(count(&ops, is_str_get), 1, "{ops:?}");
    assert_eq!(count(&ops, is_list_get), 1, "{ops:?}");
}

/// A `str` parameter captured by a lambda: `len(s)` and `s[0]` inside the
/// lambda read its environment, a `dynamic` the string plan proves nothing
/// of. The type of the capture proves the box a string: `str.len` and
/// `str.get`, never the forms of a list.
#[test]
fn a_str_parameter_captured_by_a_lambda_is_a_string_for_len_and_the_index() {
    len_and_index_of_a_string(&accepted(
        "fn outer(s: str)\n    size = () => len(s)\n    first = () => s[0]\n    ? size()\n    \
         ? first()\nouter(\"ab\")\n",
    ));
}

/// The same through a nested function (AZ-0168), which reads the locals of
/// its enclosing function through its environment.
#[test]
fn a_str_parameter_captured_by_a_nested_function_is_a_string_for_len_and_the_index() {
    len_and_index_of_a_string(&accepted(
        "fn outer(s: str)\n    fn inner()\n        ? len(s)\n        ? s[0]\n    inner()\n\
         outer(\"ab\")\n",
    ));
}

/// A value typed `str` captured: one assigned from two string literals, on
/// both branches of an `if`.
#[test]
fn a_join_of_two_string_literals_captured_by_a_lambda_is_a_string_for_len() {
    let module = accepted(
        "fn outer(c)\n    if c\n        s = \"ab\"\n    else:\n        s = \"cd\"\n    size = () \
         => len(s)\n    ? size()\nouter(1)\n",
    );
    let ops = ops(&module);
    assert_eq!(count(&ops, is_str_len), 1, "{ops:?}");
    no_list_form(&ops);
}

/// A value typed `str` captured: the result of a `-> str` call.
#[test]
fn the_result_of_a_str_call_captured_by_a_lambda_is_a_string_for_the_index() {
    let module = accepted(
        "fn text() -> str\n    return \"ab\"\nfn outer()\n    s = text()\n    first = () => \
         s[0]\n    ? first()\nouter()\n",
    );
    let ops = ops(&module);
    assert_eq!(count(&ops, is_str_get), 1, "{ops:?}");
    no_list_form(&ops);
}

/// A join typed `dynamic` of two string boxes (a concatenation and a
/// literal): both paths prove it, the string forms.
#[test]
fn a_join_of_two_string_boxes_is_proved() {
    len_and_index_of_a_string(&accepted(
        "fn f(c)\n    if c\n        x = \"a\" + \"b\"\n    else:\n        x = \"ab\"\n    ? \
         len(x)\n    ? x[0]\nf(1)\n",
    ));
}

/// A string a loop carries and the body keeps a string: the entry and the
/// back edge both prove it, in the body and after the loop.
#[test]
fn a_string_a_loop_carries_and_keeps_is_proved() {
    let module = accepted("x = \"ab\"\nwhile 0 < 0\n    ? len(x)\n    x = x + \"!\"\n? x[0]\n");
    len_and_index_of_a_string(&module);
}

/// A `dynamic` that is a list on one path (AZ-0359): the dynamic form of
/// `len`; before the slice the translation refused it by name.
#[test]
fn a_dynamic_that_is_a_list_on_one_path_is_dynamic_for_len() {
    dynamic_len(
        "fn f(c)\n    if c\n        x = \"ab\"\n    else\n        x = [1, 2]\n    ? len(x)\n\
                 f(1)\n",
    );
}

/// The same at an index: the dynamic form.
#[test]
fn a_dynamic_that_is_a_list_on_one_path_is_dynamic_for_an_index() {
    dynamic_index(
        "fn f(c)\n    if c\n        x = \"ab\"\n    else\n        x = [1, 2]\n    ? x[0]\n\
                   f(1)\n",
    );
}

/// A `dynamic` a call of another kind returned on the other path: the
/// dynamic form, as a list on the other path is.
#[test]
fn a_dynamic_a_call_of_another_kind_returned_on_one_path_is_dynamic() {
    dynamic_len(
        "fn other() -> list\n    return [1, 2]\nfn f(c)\n    if c\n        x = \"ab\"\n    \
                 else\n        x = other()\n    ? len(x)\nf(1)\n",
    );
}

/// A string a loop carries that the body turns into a list (AZ-0359): the
/// uses inside the loop take the dynamic form, each of them.
#[test]
fn a_string_a_loop_carries_and_its_body_turns_into_a_list_is_dynamic() {
    dynamic_len("x = \"ab\"\nwhile 0 < 0\n    ? len(x)\n    x = [1]\n");
    dynamic_index("x = \"ab\"\nwhile 0 < 0\n    ? x[0]\n    x = [1]\n");
}

/// The exit parameter of such a loop: the dynamic form after the loop too.
#[test]
fn a_string_a_loop_turns_into_a_list_is_dynamic_after_the_loop() {
    dynamic_len("x = \"ab\"\nwhile 0 < 0\n    ? x\n    x = [1]\n? len(x)\n");
}

/// The back edge of a `continue` counts (AZ-0359): the index inside the loop
/// takes the dynamic form.
#[test]
fn the_back_edge_of_a_continue_is_read_with_the_one_of_the_end_of_the_body() {
    dynamic_index(
        "x = \"ab\"\nwhile 0 < 0\n    ? x[0]\n    if 1 < 2\n        continue\n    x = [1]\n",
    );
}

/// A `break` passes its value to the exit parameter: a list there gives the
/// dynamic form to the use after the loop (AZ-0359).
#[test]
fn the_value_a_break_passes_decides_the_exit_parameter() {
    dynamic_len(
        "x = \"ab\"\nwhile 0 < 0\n    if 1 < 2\n        x = [1]\n        break\n    x = \
         \"cd\"\n? len(x)\n",
    );
}

/// The conditional expression joins two paths as an `if` does: the dynamic
/// form.
#[test]
fn a_conditional_expression_that_joins_a_string_and_a_list_is_dynamic() {
    dynamic_len("fn f(c)\n    x = \"ab\" if c else [1, 2]\n    ? len(x)\nf(1)\n");
}

/// A box of unstated kind keeps the rule of a list (AZ-0099): no path can
/// give it a string, so no string test is built (AZ-0359); the element of
/// a list, a list an index reads, are served by R25 and R24 at run time.
#[test]
fn a_box_of_unstated_kind_keeps_the_rule_of_a_list() {
    let ops = ops(&accepted("m = [[1, 2], [3]]\n? m[0][1]\n? len(m[0])\n"));
    // `m[0]` is read twice and its element once.
    assert_eq!(
        count(&ops, |op| matches!(op, Op::ListGet { .. })),
        3,
        "{ops:?}"
    );
    assert_eq!(count(&ops, is_list_len), 1, "{ops:?}");
    assert_eq!(count(&ops, is_kind_test), 0, "{ops:?}");
    no_string_form(&ops);
}

/// A list on both paths is a list.
#[test]
fn a_join_of_two_lists_is_a_list() {
    let ops = ops(&accepted(
        "if 1 < 2\n    xs = [1]\nelse\n    xs = [2]\n? len(xs)\n? xs[0]\n",
    ));
    assert_eq!(count(&ops, is_list_len), 1, "{ops:?}");
    assert_eq!(
        count(&ops, |op| matches!(op, Op::ListGet { .. })),
        1,
        "{ops:?}"
    );
    assert_eq!(count(&ops, is_kind_test), 0, "{ops:?}");
    no_string_form(&ops);
}

/// `len` of a value that is no box keeps its refusal: a built-in no service
/// answers.
#[test]
fn len_of_a_scalar_keeps_its_refusal() {
    let diagnostics = translated("fn other()\n    return 3\nx = other()\n? len(x)\n")
        .expect_err("the program is refused");
    assert_eq!(
        diagnostics[0].message,
        "a call of `len`, which is not a function of the file"
    );
}
