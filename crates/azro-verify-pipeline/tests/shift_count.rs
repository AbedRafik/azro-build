//! AZ-0321: a shift whose count is not a constant in `0..=63` (`1 << n`,
//! `1 << 64`, `n << -1`) is refused by the translation of the native entry,
//! by name, at the position of the shift, before any lowering: the module
//! that holds it has no Typed IR to lower. The lowering keeps the same check
//! as a guard. A shift whose count is a literal in the range is translated
//! to `ishl` or `ishr` as before, and a count that is not an `int` keeps its
//! refusal by the type of the operand.

use azro_ir::{Module, printer::print_module};
use azro_verify_pipeline::{
    MODULE_BODY, TranslateError, TranslatedModule, TranslationDiagnostic,
    translate_module_with_ownership,
};

/// The text of the refusal of a shift of another count than a constant in
/// `0..=63`.
const SHIFT_COUNT: &str = "the count of a shift must be a constant between 0 and 63";

fn translated(source: &str) -> Result<TranslatedModule, TranslateError> {
    translate_module_with_ownership(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The Typed IR of `source`, which the native entry admits.
fn admitted(source: &str) -> Module {
    translated(source)
        .unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"))
        .module
}

/// The text of the Typed IR of `source`.
fn text(source: &str) -> String {
    print_module(&admitted(source))
}

/// The lines of `text` that define a value with the row `row`.
fn rows<'t>(text: &'t str, row: &str) -> Vec<&'t str> {
    text.lines()
        .filter(|line| line.contains(&format!("= {row} ")))
        .collect()
}

/// The one diagnostic of the refusal of `source` by the translation.
fn refused_alone(source: &str) -> TranslationDiagnostic {
    let diagnostics = match translated(source).expect_err("the native entry refuses the file") {
        TranslateError::Outside(diagnostics) => {
            assert!(!diagnostics.is_empty(), "{source:?}");
            diagnostics
        }
        TranslateError::Ownership(refusal) => {
            panic!("{source:?}: an ownership refusal: {refusal:?}")
        }
    };
    assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
    diagnostics.into_iter().next().expect("one diagnostic")
}

/// The source is refused by the translation alone, with the text of the
/// count, at `line`:`column`.
fn refused_count(source: &str, line: u32, column: u32) {
    let first = refused_alone(source);
    assert_eq!(first.message, SHIFT_COUNT, "{source:?}");
    assert_eq!(
        (first.line, first.column),
        (line, column),
        "{source:?}: the position of the shift"
    );
}

/// A shift whose count is not a constant in `0..=63` is refused by name: a
/// literal count above 63 or below 0, a count that is an operation, a
/// parameter, an element read from a list or the result of a call, on the
/// left as on the right, at the top level as inside a function.
#[test]
fn a_shift_whose_count_is_not_a_constant_in_the_range_is_refused_by_name() {
    refused_count("? 1 << 64\n", 1, 3);
    refused_count("? 64 >> 64\n", 1, 3);
    refused_count("? 1 << -1\n", 1, 3);
    refused_count("? 1 >> -1\n", 1, 3);
    refused_count("? 1 << (2 + 3)\n", 1, 3);
    refused_count("? 1 << (64 - 1)\n", 1, 3);
    // A count that is a box the analysis does not prove is a dynamic shift
    // since AZ-0354: R12 raises the code 9 at run time for a count outside
    // 0 to 63 (the rule 3.4 of the ABI), with no refusal by name.
    assert_eq!(
        rows(&text("xs = [3]\n? 1 << xs[0]\n"), "dyn.binop AZOP_SHL").len(),
        1
    );
    assert_eq!(
        rows(
            &text("xs = [3]\n? xs[0] << 1\n? 1 << xs[0]\n"),
            "dyn.binop AZOP_SHL"
        )
        .len(),
        2
    );
    refused_count("fn two() -> int:\n    2\n\n? 1 << two()\n", 4, 3);
    refused_count("fn two() -> int:\n    2\n\n? 1 >> two()\n", 4, 3);
    refused_count(
        "fn shifted(n: int) -> int:\n    1 << n\n\nexport shifted\n",
        2,
        5,
    );
    refused_count(
        "fn shifted(n: int) -> int:\n    n << -1\n\nexport shifted\n",
        2,
        5,
    );
    refused_count(
        "fn shifted(n: int) -> int:\n    n >> n\n\nexport shifted\n",
        2,
        5,
    );
}

/// The position of the refusal is that of the shift alone: inside a print
/// statement and an addition, the column is the one of the left operand of
/// the shift; the diagnostic names the function that holds it, or the top
/// level of the file.
#[test]
fn the_refusal_is_at_the_position_of_the_shift() {
    let first = refused_alone("fn shifted(n: int) -> int:\n    1 + (2 << n)\n\nexport shifted\n");
    assert_eq!(first.message, SHIFT_COUNT);
    assert_eq!((first.line, first.column), (2, 10), "the `2` of `2 << n`");
    assert_eq!(first.function, "shifted");
    let first = refused_alone("? 1 + (2 << 64)\n");
    assert_eq!((first.line, first.column), (1, 8), "the `2` of `2 << 64`");
    assert_eq!(first.function, MODULE_BODY);
}

/// The refusal stops the translation of the file: a function that shifts by
/// a constant in the range beside one that does not gives no Typed IR, and
/// the diagnostic names the function at fault.
#[test]
fn a_shift_of_another_count_in_one_function_refuses_the_file() {
    let first = refused_alone(
        "fn good(n: int) -> int:\n    n << 6\n\nfn bad(n: int) -> int:\n    n << 7 + n\n\n",
    );
    assert_eq!(first.message, SHIFT_COUNT);
    assert_eq!(first.function, "bad");
}

/// A shift whose count is a literal in `0..=63` is translated to `ishl` or
/// `ishr` as before: the bounds of the range included, a negative left
/// operand, inside a function and at the top level.
#[test]
fn a_shift_whose_count_is_a_literal_in_the_range_is_translated() {
    let text = text("? 1 << 6\n? 64 >> 6\n? 1 << 0\n? 1 << 63\n? -1 >> 63\n? -8 >> 1\n");
    assert_eq!(rows(&text, "ishl").len(), 3, "{text}");
    assert_eq!(rows(&text, "ishr").len(), 3, "{text}");
    assert_eq!(
        rows(&text, "ishl")[0],
        "  %t3 = ishl %k1, %k2 @1:3",
        "{text}"
    );
}

/// A name bound to a literal holds the `const.int` the lowering reads: a
/// count read through it is a constant.
#[test]
fn a_count_read_through_a_name_bound_to_a_literal_is_a_constant() {
    let top = text("n = 3\n? 1 << n\n? 64 >> n\n");
    assert_eq!(rows(&top, "ishl").len(), 1, "{top}");
    assert_eq!(rows(&top, "ishr").len(), 1, "{top}");
    let inside = text("fn shifted(n: int) -> int:\n    let count = 2\n    n << count\n");
    assert_eq!(rows(&inside, "ishl").len(), 1, "{inside}");
}

/// A count that is not an `int` keeps its refusal by the type of the
/// operand, which is more precise than the one of the count.
#[test]
fn a_count_that_is_not_an_int_keeps_its_refusal_by_type() {
    let first = refused_alone("? 1 << \"a\"\n");
    assert_eq!(first.message, "the operator `<<` on a `str`");
    let first = refused_alone("? 1 << 2.0\n");
    assert_eq!(first.message, "the operator `<<` on a `float`");
    let first = refused_alone("? 1 << true\n");
    assert_eq!(first.message, "the operator `<<` on a `bool`");
}
