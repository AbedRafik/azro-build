//! AZ-0164: the translation of the services of a string on a string the
//! translation knows — the index, the slice, the repetition with `*`, `len`
//! and the loop — builds the Typed IR forms R52 to R55, never a list of the
//! characters; each module the verifier accepts, and the refusals by name.

use azro_ir::{Module, Op, Terminator, ValueId, verify::verify_module};

fn translated(source: &str) -> Result<Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    let module = azro_parser::parse(source).expect("the program parses");
    azro_verify_pipeline::translate_module(&module, "string_services", source)
}

fn accepted(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    assert!(
        verify_module(&module).is_ok(),
        "{:?}",
        verify_module(&module)
    );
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

fn is_str_slice(op: &Op) -> bool {
    matches!(op, Op::StrSlice { .. })
}

fn is_str_len(op: &Op) -> bool {
    matches!(op, Op::StrLen { .. })
}

fn is_str_repeat(op: &Op) -> bool {
    matches!(op, Op::StrRepeat { .. })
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
        "a list form in {:?}",
        ops
    );
}

/// The instructions of the functions of `module`, in the order of their
/// blocks: the operation and the value it defines, when it defines one.
fn instructions(module: &Module) -> Vec<(&Op, Option<&ValueId>)> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(|instruction| (&instruction.op, instruction.result.as_ref()))
        .collect()
}

/// The operation that defines `value`.
fn defining<'a>(instructions: &'a [(&'a Op, Option<&'a ValueId>)], value: &ValueId) -> &'a Op {
    instructions
        .iter()
        .find_map(|(op, result)| result.filter(|defined| *defined == value).map(|_| op))
        .unwrap_or_else(|| panic!("no instruction defines {value}"))
}

/// The position of the first instruction `is` accepts.
fn position(
    instructions: &[(&Op, Option<&ValueId>)],
    is: impl Fn(&Op) -> bool,
    what: &str,
) -> usize {
    instructions
        .iter()
        .position(|(op, _)| is(op))
        .unwrap_or_else(|| panic!("no {what} in {instructions:?}"))
}

/// The operands of the one `str.slice` of `instructions`: the string, the
/// start, the stop and the step.
fn the_str_slice(instructions: &[(&Op, Option<&ValueId>)]) -> (ValueId, ValueId, ValueId, ValueId) {
    let mut slices = instructions.iter().filter(|(op, _)| is_str_slice(op));
    let Op::StrSlice {
        string,
        start,
        stop,
        step,
    } = slices
        .next()
        .unwrap_or_else(|| panic!("one `str.slice` in {instructions:?}"))
        .0
    else {
        unreachable!("the instruction is a `str.slice`");
    };
    assert!(
        slices.next().is_none(),
        "one `str.slice` alone: {instructions:?}"
    );
    (string.clone(), start.clone(), stop.clone(), step.clone())
}

/// Whether `op` is a call of the function `name`.
fn calls(name: &'static str) -> impl Fn(&Op) -> bool {
    move |op| matches!(op, Op::Call { callee, .. } if callee.as_str() == name)
}

/// `s[0]`, `s[2]`, `s[-1]` and `len(s)`: three `str.get` and one `str.len`
/// on a string bound to a name, and no form of a list.
#[test]
fn an_index_and_len_of_a_string_build_str_get_and_str_len() {
    let ops = ops(&accepted(
        "s = \"abc\"\n? s[0]\n? s[2]\n? s[-1]\n? len(s)\n",
    ));
    assert_eq!(count(&ops, is_str_get), 3, "{ops:?}");
    assert_eq!(count(&ops, is_str_len), 1, "{ops:?}");
    no_list_form(&ops);
}

/// `s[1:3]`, `s[-3:]` and `s[::-1]` on `"héllo"`: one `str.slice` per
/// slice, each on one length read through R54, and no walk of a list.
#[test]
fn a_slice_of_a_string_builds_str_slice_on_a_length_read_through_r54() {
    let ops = ops(&accepted("s = \"héllo\"\n? s[1:3]\n? s[-3:]\n? s[::-1]\n"));
    assert_eq!(count(&ops, is_str_slice), 3, "{ops:?}");
    assert_eq!(count(&ops, is_str_len), 3, "{ops:?}");
    no_list_form(&ops);
}

/// A slice of a `str` literal whose bounds and step are literals stays one
/// constant, as before.
#[test]
fn a_literal_slice_with_literal_bounds_stays_one_constant() {
    let ops = ops(&accepted("? \"abc\"[1:]\n"));
    assert_eq!(count(&ops, is_str_slice), 0, "{ops:?}");
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ConstStr(text) if text == "bc"))
    );
}

/// `"ab" * 3`, `3 * "ab"` and `"ab" * -1` build `str.repeat` on either side.
#[test]
fn the_repetition_builds_str_repeat_on_either_side() {
    let ops = ops(&accepted("? \"ab\" * 3\n? 3 * \"ab\"\n? \"ab\" * -1\n"));
    assert_eq!(count(&ops, is_str_repeat), 3, "{ops:?}");
}

/// A parameter annotated `str`, a concatenation and a slice of a string are
/// strings the translation knows: the forms chain on their results.
#[test]
fn a_str_parameter_a_concatenation_and_a_slice_chain_the_forms() {
    let ops = ops(&accepted(
        "fn first(s: str)\n    return s[0]\n? first(\"abc\")\n? (\"a\" + \"bc\")[1:]\n? (\"ab\" * 2)[::-1]\n",
    ));
    assert_eq!(count(&ops, is_str_get), 1, "{ops:?}");
    assert_eq!(count(&ops, is_str_slice), 2, "{ops:?}");
    assert_eq!(count(&ops, is_str_repeat), 1, "{ops:?}");
    no_list_form(&ops);
}

/// Inside a function, `for c in "abc"` is an index loop over `str.len` with
/// `str.get`, never a list built from the characters; at the top level of a
/// file the same loop translates since AZ-0178 (`top_level_string_loop.rs`).
#[test]
fn a_for_over_a_string_inside_a_function_is_an_index_loop() {
    let ops = ops(&accepted(
        "fn f()\n    for c in \"abc\"\n        ? c\n    return 0\nf()\n",
    ));
    assert_eq!(count(&ops, is_str_len), 1, "{ops:?}");
    assert_eq!(count(&ops, is_str_get), 1, "{ops:?}");
    no_list_form(&ops);
}

/// An index of a box of unstated kind keeps the rule of a list: `list.get`,
/// dispatched on the kind byte at run time.
#[test]
fn an_index_of_a_box_of_an_unstated_kind_keeps_the_rule_of_a_list() {
    let ops = ops(&accepted(
        "fn at(xs: list, i)\n    return xs[i]\nat([1, 2], 0)\n",
    ));
    assert_eq!(count(&ops, is_str_get), 0, "{ops:?}");
    assert!(
        ops.iter().any(|op| matches!(op, Op::ListGet { .. })),
        "{ops:?}"
    );
}

/// The terminators of the blocks of the functions of `module`.
fn terminators(module: &Module) -> Vec<&Terminator> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .map(|block| &block.term)
        .collect()
}

/// A step of zero follows the rule of the slice of a list (AZ-0180, the
/// decision (537)): the translation refuses it no longer. `"012345"[1:3:0]`
/// and `s[1:3:0]` translate to one `str.slice` whose step is the constant 0,
/// after one length read through R54; R53 raises the error 9 at run time,
/// and the translation emits no `raise.err` for it.
#[test]
fn a_step_of_zero_of_a_string_slice_translates_to_one_str_slice_of_step_zero() {
    for source in [
        "? \"012345\"[1:3:0]\n",
        "s = \"012345\"\n? s[1:3:0]\n",
        "s = \"012345\"\n? s[::0]\n",
        "s = \"012345\"\n? s[::-0]\n",
    ] {
        let module = accepted(source);
        let ops = ops(&module);
        assert_eq!(count(&ops, is_str_slice), 1, "{source:?}: {ops:?}");
        assert_eq!(count(&ops, is_str_len), 1, "{source:?}: {ops:?}");
        no_list_form(&ops);
        assert!(
            !terminators(&module)
                .iter()
                .any(|terminator| matches!(terminator, Terminator::RaiseErr { .. })),
            "{source:?}: the step of zero is not refused by the translation: {:?}",
            module
        );
        let instrs = instructions(&module);
        let (_, _, _, step) = the_str_slice(&instrs);
        assert_eq!(
            defining(&instrs, &step),
            &Op::ConstInt(0),
            "{source:?}: the step of the slice is the constant 0"
        );
        assert!(
            position(&instrs, is_str_len, "`str.len`")
                < position(&instrs, is_str_slice, "`str.slice`"),
            "{source:?}: the length is read before the slice: {instrs:?}"
        );
    }
}

/// The bounds are evaluated once, before the `str.slice` of a step of zero,
/// as the bounds of a slice of a list are: each call of a written bound comes
/// once, and the length is read, the step built and the slice built after
/// it, in that order.
#[test]
fn the_bounds_of_a_string_slice_of_step_zero_are_evaluated_once_before_it() {
    let twice = accepted("fn bound()\n    return 1\n? \"012345\"[bound():bound():0]\n");
    let instrs = instructions(&twice);
    assert_eq!(
        instrs.iter().filter(|(op, _)| calls("bound")(op)).count(),
        2,
        "each written bound is evaluated once: {instrs:?}"
    );

    let module = accepted("fn bound()\n    return 1\n? \"012345\"[bound():3:0]\n");
    let instrs = instructions(&module);
    let (_, _, _, step) = the_str_slice(&instrs);
    assert_eq!(defining(&instrs, &step), &Op::ConstInt(0));
    let bound = position(&instrs, calls("bound"), "the call of `bound`");
    let len = position(&instrs, is_str_len, "`str.len`");
    let zero = position(&instrs, |op| *op == Op::ConstInt(0), "the constant 0");
    let slice = position(&instrs, is_str_slice, "`str.slice`");
    assert!(
        bound < len && len < zero && zero < slice,
        "the bound at {bound}, the length at {len}, the step at {zero}, the slice at {slice}"
    );
}

/// Refused by name: a step that is not an integer literal (a step of zero is
/// one, and translates since AZ-0180), and every form under `mem explicit`,
/// which creates a managed object.
#[test]
fn the_refusals_by_name() {
    for (source, construct, line) in [
        (
            "fn f(n)\n    return \"abc\"[::n]\nf(1)\n",
            "a slice whose step is not an integer literal",
            2,
        ),
        (
            "n = 2\n? \"012345\"[1:3:n]\n",
            "a slice whose step is not an integer literal",
            2,
        ),
        (
            "fn f() mem explicit\n    return len(\"abc\")\nf()\n",
            "`len` of a string",
            2,
        ),
        (
            "fn f() mem explicit\n    return \"abc\"[0]\nf()\n",
            "an index of a string",
            2,
        ),
        (
            "fn f() mem explicit\n    s = \"abc\"\n    return s[1:]\nf()\n",
            "a slice of a string",
            3,
        ),
        (
            "fn f() mem explicit\n    return \"ab\" * 2\nf()\n",
            "the repetition of a string",
            2,
        ),
    ] {
        let diagnostics = translated(source).expect_err("the program is refused");
        let first = &diagnostics[0];
        assert!(
            first.message.contains(construct) && first.line == line,
            "{source:?}: {:?} does not name {construct:?} at line {line}",
            first.message
        );
    }
}
