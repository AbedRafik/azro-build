//! The null value in the native subset (AZ-0170, the decision (564)): the
//! literal through `const.none`; a binding holding the null; `is null` and
//! `is not null` through `kind.test`; `??` a null test and never a truthiness;
//! `and`/`or` with a null operand; an equality on the null through R35;

use azro_ir::Op;
use azro_ir::OperatorCode;
use azro_ir::SourceLoc;
use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_verify_pipeline::TranslationDiagnostic;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The first diagnostic of the refusal of `source`, which must be refused;
/// the Typed IR is printed when the program is admitted.
fn refused(source: &str) -> TranslationDiagnostic {
    let ast = azro_parser::parse(source).expect("the source parses");
    match azro_verify_pipeline::translate_module(&ast, "program", source) {
        Ok(module) => panic!("{source}is admitted:\n{}", print_module(&module)),
        Err(mut diagnostics) => diagnostics.remove(0),
    }
}

/// The Typed IR of `source`, printed.
fn text(source: &str) -> String {
    print_module(&translated(source))
}

/// How many operations of the module answer `yes`.
fn count(source: &str, yes: impl Fn(&Op) -> bool) -> usize {
    translated(source)
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter().flat_map(|block| &block.instrs))
        .map(|instruction| &instruction.op)
        .filter(|op| yes(op))
        .count()
}

#[test]
fn the_literal_prints_through_the_constant_and_a_binding_holds_the_null() {
    let module = translated("? null\nx = null\n? x\n? [null]\n");
    let body = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let constants = body
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| matches!(&instruction.op, Op::ConstNone))
        .count();
    // The first print, the binding and the element of the list: three
    // constants (the read of `x` gives the box of the binding).
    assert_eq!(constants, 3, "{}", print_module(&module));
    assert_eq!(
        count("? null\nx = null\n? x\n? [null]\n", |op| matches!(
            op,
            Op::Print { .. }
        )),
        3
    );
}

/// `x is null` is a `kind.test` on `AZVK_NONE`; `is not null` is its
/// negation; the literal may stand at either side; any other `is` keeps R34.
#[test]
fn is_null_is_a_kind_test_and_is_not_its_negation() {
    let source = "x = null\n? x is null\n? x is not null\n? 5 is null\n? null is x\n? 5 is 6\n";
    assert_eq!(
        count(source, |op| matches!(
            op,
            Op::KindTest {
                kind: azro_ir::Kind::None,
                ..
            }
        )),
        4
    );
    // The negation of a bool is its comparison with `false`.
    assert_eq!(
        count(source, |op| matches!(
            op,
            Op::Binary {
                op: azro_ir::BinaryOp::BEq,
                ..
            }
        )),
        1
    );
    // `5 is 6`: the identity of two boxes through R34, as before.
    assert!(text(source).contains("dyn.binop"));
}

/// A function gives the null as its result like any function of no result:
/// the call is typed `none`, which the lowering gives as the box of the
/// kind `AZVK_NONE` at the boundary of the function.
#[test]
fn the_null_returned_by_a_function_is_the_none_box_of_a_call() {
    let source = "fn p()\n    return null\n? p()\nfn q()\n    null\n? q()\n";
    let text = text(source);
    assert_eq!(text.matches("call @p() -> none").count(), 1, "{text}");
    assert_eq!(text.matches("call @q() -> none").count(), 1, "{text}");
    // The print takes the box of each result.
    assert_eq!(
        count(source, |op| matches!(op, Op::Print { .. })),
        2,
        "{text}"
    );
}

/// `a ?? b` is the left operand alone when its type is known and is neither
/// the null nor a box; otherwise `kind.test` on the box of the left operand
/// branches, and the right operand stands on the path of the null alone.
#[test]
fn the_coalesce_is_folded_when_the_type_is_known_and_a_kind_test_otherwise() {
    assert_eq!(
        count("? 0 ?? \"d\"\n? \"s\" ?? \"d\"\n", |op| matches!(
            op,
            Op::KindTest { .. }
        )),
        0
    );
    let source = "a = null\n? a ?? \"default\"\n? a ?? null ?? \"last\"\n";
    assert_eq!(
        count(source, |op| matches!(
            op,
            Op::KindTest {
                kind: azro_ir::Kind::None,
                ..
            }
        )),
        3
    );
    // Each coalesce has its four blocks: the test, the path of the null, the
    // short path and the end.
    let body = translated(source)
        .functions
        .into_iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    assert!(body.blocks.len() >= 9, "{}", body.blocks.len());
}

/// A null operand of `and` or `or` is its box, the condition of a null
/// left operand is `false` and `not null` is `true`: the null box is never
/// truthy.
#[test]
fn a_null_operand_of_a_logical_operator_is_its_box() {
    let source = "? null or \"d\"\n? null and \"d\"\n? 1 and null\n";
    assert_eq!(count(source, |op| matches!(op, Op::ConstBool(false))), 2);
    // `not null` and `not x` for a null `x` are `true`: the comparison of
    // the condition `false` with `false`.
    for source in ["? not null\n", "x = null\n? not x\n"] {
        assert_eq!(
            count(source, |op| matches!(op, Op::ConstBool(false))),
            2,
            "{source}"
        );
        assert_eq!(
            count(source, |op| matches!(
                op,
                Op::Binary {
                    op: azro_ir::BinaryOp::BEq,
                    ..
                }
            )),
            1,
            "{source}"
        );
        assert!(!text(source).contains("dyn.binop"), "{source}");
    }
    assert_eq!(
        count("? 0 or \"x\"\n", |op| matches!(op, Op::Truthy { .. })),
        1
    );
}

/// `==` and `!=` on the null are the comparison of two boxes: the null is
/// its box, a scalar beside it takes its box, and R35 answers at run time
/// with the recorded type error on a null operand (AZ-0212); no typed
/// comparison is built on the two constants.
#[test]
fn the_equality_on_the_null_is_the_comparison_of_two_boxes() {
    for (source, line, column, code) in [
        ("? null == null\n", 1, 3, OperatorCode::Eq),
        ("x = null\n? x != null\n", 2, 3, OperatorCode::Ne),
        ("x = [1]\n? null == x\n", 2, 3, OperatorCode::Eq),
        ("x = [1]\n? x == null\n", 2, 3, OperatorCode::Eq),
        ("? null == 5\n", 1, 3, OperatorCode::Eq),
        ("? 5 == null\n", 1, 3, OperatorCode::Eq),
    ] {
        let module = translated(source);
        let tests: Vec<_> = module
            .functions
            .iter()
            .flat_map(|function| function.blocks.iter().flat_map(|block| &block.instrs))
            .filter(|instruction| matches!(&instruction.op, Op::DynBinop { op, .. } if *op == code))
            .collect();
        assert_eq!(tests.len(), 1, "{source}:\n{}", print_module(&module));
        assert_eq!(tests[0].loc, SourceLoc::new(line, column), "{source}");
    }
    assert_eq!(
        count("? null == null\n", |op| matches!(
            op,
            Op::Binary {
                op: azro_ir::BinaryOp::BEq,
                ..
            }
        )),
        0
    );
}

/// The refusals by name: an operation on the null, a null for a typed
/// parameter, an index, a `len`, a key of a dict, a `-> str` result, the
/// explicit domain, and the words `None` and `none`.
#[test]
fn the_constructs_on_the_null_that_wait_are_refused_by_name() {
    for source in [
        "? null + 1\n",
        "? null < 1\n",
        "? -null\n",
        "fn f(x: int)\n    return x\n? f(null)\n",
        "? null[0]\n",
        "? len(null)\n",
        "d = {null: 1}\n",
        "fn g() -> str\n    return null\n? g()\n",
        "fn h() mem explicit\n    return null\n? h()\n",
        // A null key of a dict: the literal, a binding holding it, a store.
        "x = null\n? {x: 1}\n",
        "d = {\"a\": 1}\nd[null] = 2\n",
        "x = null\nd = {\"a\": 1}\nd[x] = 2\n",
        "fn k()\n    x = null\n    return {x: 1}\n",
    ] {
        let diagnostic = refused(source);
        // The refusal stands in the module body, or in the function whose
        // return, whose explicit body or whose dict holds the null.
        assert!(
            ["module", "g", "h", "k"].contains(&diagnostic.function.as_str()),
            "{source}: {}",
            diagnostic.function
        );
        assert!(diagnostic.line >= 1 && diagnostic.column >= 1, "{source}");
    }
    // `None` and `none` are not words of the language: the parser refuses.
    for source in ["? None\n", "? none\n"] {
        assert!(
            azro_parser::parse(source).is_err(),
            "{source}is refused by the parser"
        );
    }
}
