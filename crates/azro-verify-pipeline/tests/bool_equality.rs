//! AZ-0209: `==` and `!=` on two `bool`s build the rows `beq` and `bne`, as
//! `not` builds `beq` on the truthiness of a value; a `bool` beside a value of
//! another kind keeps its refusal by name, and the comparisons on `int`,
//! `float` and `str` keep their rows.

use azro_ir::{Module, verify::verify_module};
use azro_verify_pipeline::TranslationDiagnostic;

fn translated(name: &str, source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    azro_verify_pipeline::translate_module(
        &azro_parser::parse(source).expect("the program parses"),
        name,
        source,
    )
}

/// The program translates and its Typed IR verifies.
fn accepted(source: &str) -> Module {
    let module = translated("bool_equality", source).unwrap_or_else(|diagnostics| {
        panic!("{source:?} is refused: {diagnostics:?}");
    });
    verify_module(&module).unwrap_or_else(|error| panic!("{source:?} does not verify: {error}"));
    module
}

/// The text of the Typed IR of `source`.
fn text(source: &str) -> String {
    azro_ir::printer::print_module(&accepted(source))
}

/// The lines of `text` that define a value with the row `row`.
fn rows<'t>(text: &'t str, row: &str) -> Vec<&'t str> {
    text.lines()
        .filter(|line| line.contains(&format!("= {row} ")))
        .collect()
}

/// The program is refused: its first diagnostic names `construct` at
/// `line`:`column`.
fn refused(source: &str, construct: &str, line: u32, column: u32) {
    let mut diagnostics = match translated("bool_equality", source) {
        Ok(module) => panic!(
            "{source:?} is not refused:\n{}",
            azro_ir::printer::print_module(&module)
        ),
        Err(diagnostics) => diagnostics,
    };
    let first = diagnostics.remove(0);
    assert!(
        first.message.contains(construct) && first.line == line && first.column == column,
        "{source:?}: {}:{}: {:?} does not name {construct:?} at {line}:{column}",
        first.line,
        first.column,
        first.message
    );
}

/// The native cases of the decision: two `bool` literals compare through the
/// two rows, a comparison beside a `bool` literal too; no row of `int` is
/// built for a `bool`.
#[test]
fn two_bools_compare_through_beq_and_bne() {
    let text = text("? true == true\n? true != false\n? (1 < 2) == true\n");
    let beq = rows(&text, "beq");
    let bne = rows(&text, "bne");
    assert_eq!((beq.len(), bne.len()), (2, 1), "{text}");
    assert!(
        beq[0].ends_with("@1:3") && beq[1].ends_with("@3:4"),
        "{text}"
    );
    assert!(bne[0].ends_with("@2:3"), "{text}");
    assert_eq!(
        rows(&text, "ieq").len() + rows(&text, "ineq").len(),
        0,
        "{text}"
    );
    assert_eq!(rows(&text, "ilt").len(), 1, "the comparison of two `int`s");
}

/// A binding typed `bool` and the `bool` a call answers are compared the
/// same; the result is a `bool` a condition reads.
#[test]
fn a_bool_binding_and_a_bool_returned_compare_the_same() {
    let text = text(
        "fn answer()\n    return true\nflag = answer()\n? flag == false\n\
         if flag != true\n    ? \"no\"\n? (flag == answer()) == false\n",
    );
    assert_eq!(rows(&text, "beq").len(), 3, "{text}");
    assert_eq!(rows(&text, "bne").len(), 1, "{text}");
    assert!(text.contains("br %"), "{text}");
    assert_eq!(rows(&text, "ieq").len(), 0, "{text}");
}

/// The corpus case `booleans` translates and verifies: `not` twice and two
/// `==` build `beq` four times, `!=` builds `bne`, and `1 < 2` builds `ilt`.
#[test]
fn the_corpus_case_booleans_translates_and_verifies() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../azro-cli/tests/compat/");
    let source = std::fs::read_to_string(format!("{dir}L1/booleans.az")).expect("the case");
    let text = text(&source);
    assert_eq!(
        (rows(&text, "beq").len(), rows(&text, "bne").len()),
        (4, 1),
        "{text}"
    );
    assert_eq!(rows(&text, "ilt").len(), 2, "{text}");
}

/// A `bool` beside a value of another kind keeps its refusal by name, at the
/// position of the comparison; a `bool` beside a string is refused on the
/// string first; the corpus case of the contract stays refused.
#[test]
fn a_bool_beside_a_value_of_another_kind_is_refused_by_name() {
    for (source, construct) in [
        ("? true == 1\n", "the operator `==` on a `bool`"),
        ("? 1 == true\n", "the operator `==` on a `bool`"),
        ("? true == \"a\"\n", "the operator `==` on a `bool`"),
        ("? false != 1\n", "the operator `!=` on a `bool`"),
        ("? true == 1.5\n", "the operator `==` on a `bool`"),
        ("? \"a\" == true\n", "the operator `==` on a `str`"),
    ] {
        refused(source, construct, 1, 3);
    }
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../azro-cli/tests/compat/L1/bool_eq_int_type_error.az"
    ))
    .expect("the case");
    refused(&source, "the operator `==` on a `bool`", 2, 3);
}

/// A box beside a `bool` follows the rule of a box beside a scalar (an
/// element read from a list): it is unboxed to `bool` and the lowering checks
/// its kind at run time, as beside an `int`.
#[test]
fn a_box_beside_a_bool_is_unboxed_as_beside_a_scalar() {
    let text = text("? true == [1]\n");
    assert!(text.contains("= unbox %t4 -> bool @1:3"), "{text}");
    assert_eq!(rows(&text, "beq").len(), 1, "{text}");
}

/// The comparisons on `int`, `float` and `str` keep their rows, and `not`
/// keeps `beq`.
#[test]
fn the_comparisons_on_other_types_keep_their_rows() {
    let text = text("? 1 == 1\n? 1.5 == 1.5\n? \"a\" == \"a\"\n? not true\n");
    assert_eq!(rows(&text, "ieq").len(), 1, "{text}");
    assert_eq!(rows(&text, "feq").len(), 1, "{text}");
    assert_eq!(rows(&text, "seq").len(), 1, "{text}");
    assert_eq!(rows(&text, "beq").len(), 1, "{text}");
}

/// A `bool` subject of a `match` compares its `true:` arm through the same
/// row: the arm comes with the comparison of two `bool`s (AZ-0209); a
/// subject typed `int` beside a `bool` pattern keeps the refusal by name.
#[test]
fn a_bool_subject_of_a_match_compares_its_true_arm_through_beq() {
    let text = text(
        "fn answer()\n    match 1 < 2:\n        true:\n            return \"yes\"\n        else:\n            return \"no\"\n? answer()\n",
    );
    assert_eq!(rows(&text, "beq").len(), 1, "{text}");
    assert!(text.contains("br %"), "{text}");
    refused(
        "fn f(n)\n    match n:\n        true:\n            ? \"yes\"\n",
        "the operator `==` on a `bool`",
        3,
        9,
    );
}
