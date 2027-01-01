//! AZ-0178: the gate of the top level lets a `for` over a string literal
//! reach the translation of the module body, as it does for a dict literal
//! (the decision (533)); the body decides as it does inside a function
//! (AZ-0164): an index loop over `str.len` whose body reads each scalar value
//! through `str.get`, never a list built from the characters. The refusals
//! around it stay: the gate still refuses a `for` over any other iterable and
//! every other construct of the top level it refused; the body still refuses
//! a name it cannot iterate and a loop variable that names a binding.

use azro_ast::Module as Ast;
use azro_ir::verify::verify_module;
use azro_ir::{Module, Op};
use azro_verify_pipeline::translate::describe_top_level;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    translate_module(&ast, "string_loop", source)
}

/// The module `source` translates to; the verifier admits it.
fn accepted(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the verifier admits it");
    module
}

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

fn is_str_get(op: &Op) -> bool {
    matches!(op, Op::StrGet { .. })
}

fn is_str_len(op: &Op) -> bool {
    matches!(op, Op::StrLen { .. })
}

fn is_list_get(op: &Op) -> bool {
    matches!(op, Op::ListGet { .. })
}

fn is_list_len(op: &Op) -> bool {
    matches!(op, Op::ListLen { .. })
}

/// The loops over a string `source` holds: `loops` reads of the length
/// through R54 and as many reads of a scalar value through R52, and no form
/// of a list.
fn index_loops(source: &str, loops: usize) {
    let ops = ops(&accepted(source));
    assert_eq!(count(&ops, is_str_len), loops, "{source:?}: {ops:?}");
    assert_eq!(count(&ops, is_str_get), loops, "{source:?}: {ops:?}");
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
        "{source:?}: a form of a list in {ops:?}"
    );
}

/// The answer of the gate to the last statement of the top level of
/// `source`: the `for` loop it ends with.
fn gate(source: &str) -> Option<String> {
    let ast: Ast = azro_parser::parse(source).expect("the source parses");
    describe_top_level(ast.stmts.last().expect("a statement of the top level"))
}

/// The diagnostics of the refusal of `source`; at least one.
fn refusal(source: &str) -> Vec<TranslationDiagnostic> {
    let diagnostics = translated(source).expect_err("the program is refused");
    assert!(!diagnostics.is_empty(), "{source:?}");
    diagnostics
}

/// `source` is refused: its first diagnostic names `construct` at `line`
/// and `column` (from 1), and `diagnostics` of them are given.
fn refused(source: &str, construct: &str, line: u32, column: u32, diagnostics: usize) {
    let all = refusal(source);
    assert_eq!(all.len(), diagnostics, "{source:?}: {all:?}");
    let first = &all[0];
    assert!(
        first.message.contains(construct) && first.line == line && first.column == column,
        "{source:?}: {}:{}: {} does not name {construct:?} at {line}:{column}",
        first.line,
        first.column,
        first.message
    );
}

/// `for c in "abc"` at the top level of a file is the index loop it is inside
/// a function: the gate lets it reach the body, which reads the length of
/// the literal once through R54 and each character once through R52. The
/// empty literal makes the same loop, which runs zero times; the loop in a
/// block of the top level and two loops in a row are the same loop.
#[test]
fn a_for_over_a_string_literal_at_the_top_level_is_an_index_loop() {
    for source in [
        "for c in \"abc\"\n    ? c\n",
        "for c in \"héllo\"\n    ? c\n",
        "for c in \"\"\n    ? c\n",
        "for c in \"abc\":\n    ? c\n",
        "n = 2\nif n > 1:\n    for c in \"abc\"\n        ? c\n",
    ] {
        assert_eq!(gate(source), None, "{source:?}: the gate lets it through");
        index_loops(source, 1);
    }
    index_loops("for c in \"ab\"\n    ? c\nfor d in \"cd\"\n    ? d\n", 2);
    // `break` and `continue` leave the loop as they leave any loop.
    accepted("for c in \"abc\"\n    if c == \"b\"\n        break\n    ? c\n");
    accepted("for c in \"abc\"\n    if c == \"b\"\n        continue\n    ? c\n");
}

/// The corpus case of the loop over a string, as it is written, translates and
/// its Typed IR verifies.
#[test]
fn the_corpus_case_for_string_translates_and_verifies() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/L1/");
    let case = std::fs::read_to_string(format!("{dir}for_string.az")).expect("the case");
    assert_eq!(gate(&case), None);
    index_loops(&case, 1);
}

/// A loop over a string in a function is as before (AZ-0164): the literal and
/// a parameter annotated `str`; a file holds one at the top level and one in
/// a function; the refusal by name under `mem explicit` stays.
#[test]
fn a_for_over_a_string_in_a_function_is_an_index_loop_as_before() {
    index_loops(
        "fn f()\n    for c in \"abc\"\n        ? c\n    return 0\nf()\n",
        1,
    );
    index_loops(
        "fn f(s: str)\n    for c in s\n        ? c\n    return 0\nf(\"abc\")\n",
        1,
    );
    index_loops(
        "fn f()\n    for c in \"abc\"\n        ? c\n    return 0\nfor c in \"ab\"\n    ? c\nf()\n",
        2,
    );
    // The loop creates a managed object: refused at the literal.
    let diagnostics =
        refusal("fn f() mem explicit\n    for c in \"abc\"\n        ? c\n    return 0\nf()\n");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("a `for` loop over a string")
            && diagnostic.line == 2
            && diagnostic.column == 14),
        "{diagnostics:?}"
    );
}

/// The gate still refuses a `for` over any other iterable, before the body
/// translates: the literal alone reaches the body. A string that is not a
/// literal (a concatenation, a repetition, an index, a slice, an interpolated
/// string, a conditional expression), a value of another kind, a call that
/// is not the built-in `range` and a `range` of another shape are refused as
/// ``a `for` loop`` where the statement stands, by the gate and then by the
/// body.
#[test]
fn the_gate_still_refuses_a_for_over_any_other_iterable() {
    for (source, line) in [
        ("for x in 5\n    ? x\n", 1),
        ("for x in 1.5\n    ? x\n", 1),
        ("for x in true\n    ? x\n", 1),
        ("for x in null\n    ? x\n", 1),
        ("for x in -\"ab\"\n    ? x\n", 1),
        ("for x in \"a\" + \"b\"\n    ? x\n", 1),
        ("for x in (\"a\" + \"b\")\n    ? x\n", 1),
        ("for x in \"a\" * 2\n    ? x\n", 1),
        ("for x in \"abc\"[1]\n    ? x\n", 1),
        ("for x in \"abc\"[0:2]\n    ? x\n", 1),
        ("for c in $\"a $\"\n    ? c\n", 1),
        ("for x in \"a\" if 1 else \"b\"\n    ? x\n", 1),
        ("for x in len(\"ab\")\n    ? x\n", 1),
        ("for x in \"ab\".upper()\n    ? x\n", 1),
        ("for x in [\"a\"].copy()\n    ? x\n", 1),
        ("for x in range(1, 2, 3, 4)\n    ? x\n", 1),
        ("for x in range(1, 2, step = 1)\n    ? x\n", 1),
        ("i = 0\nfor x in \"a\" + \"b\"\n    ? x\n", 2),
    ] {
        assert_eq!(
            gate(source).as_deref(),
            Some("a `for` loop"),
            "{source:?}: the gate refuses it"
        );
        // The gate, then the body with the same name at the same place.
        refused(source, "a `for` loop", line, 1, 2);
    }
}

/// The gate lets a name and a call of `range` reach the body, which decides
/// them: a name bound to a string is a loop over a string; a name the body
/// cannot iterate and a `range` that is a function of the file are refused by
/// the body alone; a loop variable that already names a binding is refused as
/// it is for a list.
#[test]
fn the_body_decides_a_for_over_a_name_and_the_loop_variable() {
    // One loop: over the string through `str.len` and `str.get`, or over a
    // list through `list.len` and `list.get` (a dict through its keys).
    for (source, string) in [
        ("n = \"ab\"\nfor x in n\n    ? x\n", true),
        ("n = [1, 2]\nfor x in n\n    ? x\n", false),
        ("n = {\"a\": 1}\nfor x in n\n    ? x\n", false),
        ("for x in range(0, 3)\n    ? x\n", false),
        ("for x in 1..3\n    ? x\n", false),
        ("for x in [1, 2]\n    ? x\n", false),
        ("for x in {\"a\": 1}\n    ? x\n", false),
    ] {
        assert_eq!(gate(source), None, "{source:?}: the gate lets it through");
        let ops = ops(&accepted(source));
        let expected = usize::from(string);
        assert_eq!(count(&ops, is_str_len), expected, "{source:?}: {ops:?}");
        assert_eq!(count(&ops, is_str_get), expected, "{source:?}: {ops:?}");
        assert_eq!(
            count(&ops, is_list_len),
            1 - expected,
            "{source:?}: {ops:?}"
        );
        assert_eq!(
            count(&ops, is_list_get),
            1 - expected,
            "{source:?}: {ops:?}"
        );
    }
    for (source, line) in [
        ("n = 5\nfor x in n\n    ? x\n", 2),
        ("for x in s\n    ? x\n", 1),
        (
            "fn range(a, b)\n    return [a, b]\nfor x in range(1, 2)\n    ? x\n",
            3,
        ),
    ] {
        assert_eq!(gate(source), None, "{source:?}: the gate lets it through");
        refused(source, "a `for` loop", line, 1, 1);
    }
    refused(
        "let c = 1\nfor c in \"abc\"\n    ? c\n",
        "the loop variable `c` of a `for` loop",
        2,
        1,
        1,
    );
}

/// Every other refusal of the gate stays: an export of a name that is not a
/// function of the file (AZ-0304), a `match` statement, an owner outside a
/// `mem explicit` function and an import inside a block of the top level are
/// refused as they were, the diagnostic of the gate first.
#[test]
fn the_other_refusals_of_the_gate_stay() {
    refused(
        "export small\n",
        "which is not a function of the file: a module exports its functions alone \
         (E-EXPORT-UNKNOWN)",
        1,
        1,
        1,
    );
    refused(
        "n = 1\nmatch n\n    1\n        ? 1\n",
        "a `match` statement",
        2,
        1,
        2,
    );
    refused(
        "own o = alloc int(1)\n",
        "outside a `mem explicit` function (E-MEM-EXIT)",
        1,
        1,
        2,
    );
    refused(
        "let c = 1\nif c != 0:\n    import math\n",
        "an import inside a block of the top level",
        3,
        5,
        1,
    );
}
