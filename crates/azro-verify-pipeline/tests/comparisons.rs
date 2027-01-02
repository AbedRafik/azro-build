//! The translation of the comparison of two boxes (AZ-0099, slice 4e):
//! `x in xs` on a list the translation knows and `part in text` on a string
//! it knows are `dyn.binop` with the code `AZOP_IN` (or `AZOP_NOTIN`) on the
//! two boxes, `a is b` and `a is not b` are `dyn.binop` with `AZOP_IS` (or
//! `AZOP_ISNOT`), and `==` and `!=` on two boxes are `dyn.binop` with
//! `AZOP_EQ` (or `AZOP_NE`): each gives a `bool`, which the backend lowers
//! through R33, R36, R34 and R35. `k in d` on a dict stays `dict.has` (R32).
//! A box beside a scalar keeps its unboxing for `==`, an order of two boxes,
//! `in` on a scalar and the forms inside a `mem explicit` function are
//! refused by name.

use azro_ir::printer::print_module;
use azro_ir::{Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    module
}

fn text(source: &str) -> String {
    print_module(&translated(source))
}

fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The ops of the body of the module, as names, and the type each result
/// is written with.
fn ops(module: &azro_ir::Module) -> Vec<String> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DynBinop { op, .. } => format!("dyn.binop {op}"),
            Op::DictHas { .. } => "dict.has".to_owned(),
            Op::ListNew { .. } => "list.new".to_owned(),
            Op::TupleNew { .. } => "tuple.new".to_owned(),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::ConstInt(value) => format!("const.int {value}"),
            Op::ConstStr(value) => format!("const.str {value:?}"),
            Op::ConstNone => "const.none".to_owned(),
            Op::Unbox { .. } => "unbox".to_owned(),
            other => format!("{other:?}"),
        })
        .collect()
}

/// The written type of every instruction of the body that has a result.
fn result_types(module: &azro_ir::Module) -> Vec<Option<Type>> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| instruction.ty.clone())
        .collect()
}

#[test]
fn the_membership_in_a_list_is_dyn_binop_in_on_two_boxes() {
    let module = translated("? 2 in [1, 2]\n");
    // The collection is evaluated before the element, as for a dict.
    assert_eq!(
        ops(&module),
        [
            "const.int 1",
            "box",
            "const.int 2",
            "box",
            "list.new",
            "const.int 2",
            "box",
            "dyn.binop AZOP_IN",
            "box",
            "print",
        ]
    );
    // The comparison is a `bool`; the `box` after it is the operand of the
    // print, as for any `bool` printed.
    let types = result_types(&module);
    assert_eq!(types[7], Some(Type::Bool));
    assert_eq!(types[8], Some(Type::Dynamic));
    assert!(
        text("? 2 in [1, 2]\n").contains("= dyn.binop AZOP_IN "),
        "{}",
        text("? 2 in [1, 2]\n")
    );
}

#[test]
fn the_negated_membership_is_dyn_binop_notin() {
    let module = translated("? 3 not in [1]\n");
    let names = ops(&module);
    assert!(
        names.contains(&"dyn.binop AZOP_NOTIN".to_owned()),
        "{names:?}"
    );
    assert_eq!(result_types(&module)[5], Some(Type::Bool));
}

/// AZ-0159, the decision (472): `in` on a tuple the translation knows is
/// `dyn.binop AZOP_IN` (or `AZOP_NOTIN`) on the two boxes, as on a list — the
/// backend lowers it through R33, which reads a tuple as a list. The tuple is
/// a literal or a name bound to one. A tuple is also admitted as the element
/// looked for in a list, where it compares by its elements.
#[test]
fn the_membership_in_a_tuple_is_dyn_binop_in_on_two_boxes() {
    // The collection is built before the element, as for a list.
    let module = translated("? 2 in (1, 2)\n");
    assert_eq!(
        ops(&module),
        [
            "const.int 1",
            "box",
            "const.int 2",
            "box",
            "tuple.new",
            "const.int 2",
            "box",
            "dyn.binop AZOP_IN",
            "box",
            "print",
        ]
    );
    assert_eq!(result_types(&module)[7], Some(Type::Bool));
    // A name bound to a tuple, and the negated form.
    let names = ops(&translated("t = (1, 2)\n? 3 not in t\n"));
    assert!(
        names.contains(&"dyn.binop AZOP_NOTIN".to_owned()),
        "{names:?}"
    );
    // A tuple looked for in a list: two tuples are built, then the list.
    let names = ops(&translated("? (1, 2) in [(1, 2)]\n"));
    assert_eq!(
        names.iter().filter(|name| *name == "tuple.new").count(),
        2,
        "{names:?}"
    );
    assert!(names.contains(&"list.new".to_owned()), "{names:?}");
    let module = translated("? (1, 2) in [(1, 2)]\n");
    let types = result_types(&module);
    let at = names
        .iter()
        .position(|name| name == "dyn.binop AZOP_IN")
        .expect("the membership");
    assert_eq!(types[at], Some(Type::Bool), "{names:?} / {types:?}");
}

#[test]
fn a_string_beside_a_string_box_is_dyn_binop_in_too() {
    // A `str` value is boxed for the service, as for the concatenation; a
    // built string is a box already.
    let module = translated("? \"a\" in \"cat\"\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"cat\"",
            "box",
            "const.str \"a\"",
            "box",
            "dyn.binop AZOP_IN",
            "box",
            "print",
        ]
    );
    let module = translated("s = \"ca\" + \"t\"\n? \"at\" in s\n");
    let names = ops(&module);
    assert_eq!(
        names
            .iter()
            .filter(|name| *name == "dyn.binop AZOP_IN")
            .count(),
        1
    );
    // The concatenation is `dyn.binop AZOP_ADD`; the membership is the `In`.
    assert!(
        names.contains(&"dyn.binop AZOP_ADD".to_owned()),
        "{names:?}"
    );
}

#[test]
fn the_identity_is_dyn_binop_is_on_two_boxes() {
    let module = translated("let a = [1]\nlet b = a\n? a is b\n? a is not [1]\n? null is null\n");
    let names = ops(&module);
    assert_eq!(
        names
            .iter()
            .filter(|name| *name == "dyn.binop AZOP_IS")
            .count(),
        2,
        "{names:?}"
    );
    assert_eq!(
        names
            .iter()
            .filter(|name| *name == "dyn.binop AZOP_ISNOT")
            .count(),
        1,
        "{names:?}"
    );
    // The null value is boxed as any scalar is (`box` of `const.none`).
    assert!(names.contains(&"const.none".to_owned()), "{names:?}");
    for ty in result_types(&module).into_iter().flatten() {
        assert!(matches!(ty, Type::Bool | Type::Dynamic), "{ty}");
    }
    let module = translated("? 1 is 1\n");
    let names = ops(&module);
    assert_eq!(
        names,
        [
            "const.int 1",
            "box",
            "const.int 1",
            "box",
            "dyn.binop AZOP_IS",
            "box",
            "print"
        ]
    );
}

#[test]
fn the_equality_of_two_lists_is_dyn_binop_eq_and_its_negation_ne() {
    let module = translated("? [1, 2] == [1, 2]\n");
    let names = ops(&module);
    assert_eq!(
        names.iter().filter(|name| *name == "list.new").count(),
        2,
        "{names:?}"
    );
    assert_eq!(
        names
            .iter()
            .filter(|name| *name == "dyn.binop AZOP_EQ")
            .count(),
        1,
        "{names:?}"
    );
    let module = translated("xs = [1]\n? xs != xs\n");
    let names = ops(&module);
    assert!(names.contains(&"dyn.binop AZOP_NE".to_owned()), "{names:?}");
    // Two values read from a dict compare as boxes, not as unboxed ints.
    let module = translated("d = {\"a\": 1, \"b\": 1}\n? d[\"a\"] == d[\"b\"]\n");
    let names = ops(&module);
    assert!(names.contains(&"dyn.binop AZOP_EQ".to_owned()), "{names:?}");
    assert!(!names.contains(&"unbox".to_owned()), "{names:?}");
}

#[test]
fn a_box_beside_a_scalar_keeps_its_unboxing_for_the_equality() {
    // `d["a"] == 1` unboxes the element and compares two ints: no service.
    let module = translated("d = {\"a\": 1}\n? d[\"a\"] == 1\n");
    let names = ops(&module);
    assert!(names.contains(&"unbox".to_owned()), "{names:?}");
    assert!(
        !names.iter().any(|name| name.starts_with("dyn.binop")),
        "{names:?}"
    );
}

#[test]
fn the_membership_in_a_dict_stays_dict_has() {
    let module = translated("? \"k\" in {\"k\": 1}\n");
    let names = ops(&module);
    assert!(names.contains(&"dict.has".to_owned()), "{names:?}");
    assert!(
        !names.iter().any(|name| name.starts_with("dyn.binop")),
        "{names:?}"
    );
}

#[test]
fn what_stays_refused_is_refused_by_name() {
    for (source, construct) in [
        ("? 1 in 2\n", "`in`"),
        ("? \"a\" in 5\n", "`in`"),
        ("xs = [1]\n? xs in 2\n", "`in`"),
        // An order of two boxes: no service compares them.
        ("xs = [1]\n? xs < xs\n", "the operator `<` on a boxed value"),
        (
            "d = {\"a\": 1}\n? d[\"a\"] > d[\"a\"]\n",
            "the operator `>` on a boxed value",
        ),
        // The membership on a box of a kind the translation does not know.
        // `1 in d["a"]`, a box on the right, is admitted since AZ-0354:
        // `dyn.binop AZOP_IN` decides at run time through R12.
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostic.message
        );
    }
}

/// The identifier of the refusal of a managed object inside a `mem explicit`
/// function (AZ-0145).
const MEM_MANAGED: &str = "E-MEM-MANAGED";

#[test]
fn the_comparisons_inside_a_mem_explicit_function_are_refused_with_e_mem_managed() {
    for (source, form) in [
        (
            "fn f() mem explicit:\n    ? 2 in [1, 2]\n    return 1\n",
            "a list literal",
        ),
        (
            "fn f() mem explicit:\n    ? \"a\" in \"cat\"\n    return 1\n",
            "`in` on a string",
        ),
        (
            "fn f() mem explicit:\n    ? 1 is 1\n    return 1\n",
            "`is` on two boxes",
        ),
    ] {
        let diagnostics = translate_module(
            &azro_parser::parse(source).expect("the source parses"),
            "program",
            source,
        )
        .expect_err("the program is refused");
        let joined: Vec<String> = diagnostics.iter().map(|d| d.message.clone()).collect();
        assert!(
            joined.iter().any(|message| message.contains(form)),
            "{source:?}: {joined:?} does not name {form:?}"
        );
        assert!(
            joined.iter().any(|message| message.contains(MEM_MANAGED)),
            "{source:?}: {joined:?} does not carry {MEM_MANAGED}"
        );
    }
}
