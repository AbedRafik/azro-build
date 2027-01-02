//! The conversions of the built-ins and the loop over a dict (AZ-0165): the
//! translation of `int`, `str`, `type` and of the string case of `float`
//! through the forms `str.parse_int`, `str.parse_float`, `value.text` and
//! `type.name`; a `for` over a dict iterates the snapshot of its keys,
//! `dict.keys`, as a list; the refusals by name.

use azro_ir::verify::verify_module;
use azro_ir::{Instruction, Module, Op};
use azro_verify_pipeline::translate_module;

fn translated(source: &str) -> Result<Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    translate_module(&ast, "conversions", source)
}

/// The ops of every function and block of the module, by row name.
fn ops(module: &Module) -> Vec<String> {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(|instruction: &Instruction| match &instruction.op {
            Op::ValueText { .. } => "value.text".to_owned(),
            Op::TypeName { .. } => "type.name".to_owned(),
            Op::StrParseInt { .. } => "str.parse_int".to_owned(),
            Op::StrParseFloat { .. } => "str.parse_float".to_owned(),
            Op::DictKeys { .. } => "dict.keys".to_owned(),
            Op::DictGet { .. } => "dict.get".to_owned(),
            Op::ListGet { .. } => "list.get".to_owned(),
            Op::ListLen { .. } => "list.len".to_owned(),
            Op::ConstFloat(value) => format!("const.float {value}"),
            other => format!("{other:?}")
                .split(' ')
                .next()
                .unwrap_or("")
                .to_owned(),
        })
        .collect()
}

fn count(module: &Module, op: &str) -> usize {
    ops(module)
        .iter()
        .filter(|other| other.as_str() == op)
        .count()
}

/// The refusal of `source`, as its debug text.
fn refusal(source: &str) -> String {
    let diagnostics = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "conversions",
        source,
    )
    .expect_err("the program is refused");
    format!("{diagnostics:?}")
}

/// `for k in d` over a dict literal and over a name the translation knows
/// to be a dict: `dict.keys` once, then the loop over a list, `list.len`
/// and `list.get`, the body reading `d[k]` through `dict.get`.
#[test]
fn a_loop_over_a_dict_iterates_the_snapshot_of_its_keys() {
    let module =
        translated("d = {\"key\": 1}\nfor k in d\n    ? k\n    ? d[k]\n").expect("translates");
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "dict.keys"), 1);
    assert_eq!(count(&module, "list.len"), 1);
    assert_eq!(count(&module, "list.get"), 1);
    assert_eq!(count(&module, "dict.get"), 1);
    let literal = translated("for k in {\"key\": 1}\n    ? k\n").expect("translates");
    verify_module(&literal).expect("the verifier admits it");
    assert_eq!(count(&literal, "dict.keys"), 1);
}

/// `int("12")` is `str.parse_int` of the box of the literal; `str(12)` is
/// `value.text`; `type(1)` and `type("a")` are `type.name` of the box;
/// `float("1.5")` keeps its constant, `float(s)` of a string value is
/// `str.parse_float`.
#[test]
fn the_built_ins_translate_through_their_forms() {
    let module =
        translated("? int(\"12\")\n? str(12)\n? type(1)\n? type(\"a\")\n").expect("translates");
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "str.parse_int"), 1);
    assert_eq!(count(&module, "value.text"), 1);
    assert_eq!(count(&module, "type.name"), 2);
    let folded = translated("? float(\"1.5\")\ns = \"2.5\"\n? float(s)\n").expect("translates");
    verify_module(&folded).expect("the verifier admits it");
    assert_eq!(count(&folded, "const.float 1.5"), 1);
    assert_eq!(count(&folded, "str.parse_float"), 1);
    let numbers = translated("n = 1.9\n? int(n)\n").expect("translates");
    verify_module(&numbers).expect("the verifier admits it");
    assert_eq!(count(&numbers, "str.parse_int"), 1);
}

/// The refusals by name: the arity of each conversion, and `int` of a value
/// of a kind it does not take.
#[test]
fn the_conversions_refuse_by_name() {
    assert!(refusal("? int(1, 2)\n").contains("a call of `int` with 2 arguments"));
    assert!(refusal("? str(1, 2)\n").contains("a call of `str` with 2 arguments"));
    assert!(refusal("? type(1, 2)\n").contains("a call of `type` with 2 arguments"));
    assert!(refusal("? int(null)\n").contains("the conversion by `int` of the null value"));
}

/// A function of the file named as a built-in wins over the conversion.
#[test]
fn a_function_of_the_file_named_as_a_built_in_wins() {
    let module = translated("fn int(x)\n    return x + 1\n? int(1)\n").expect("translates");
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "str.parse_int"), 0);
}

/// The two corpus cases translate as they are written, without the colon of
/// a block head, and pass the verifier.
#[test]
fn the_corpus_cases_translate() {
    let r#loop = r#"d = {"key": 1}
for k in d
    ? k
    ? d[k]

scores = {"a": 1, "b": 2, "c": 3}
count = 0
total = 0
for k in scores
    count += 1
    total += scores[k]
? count
? total
"#;
    let module = translated(r#loop).unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "dict.keys"), 2);
    let built_ins =
        translated("? int(\"12\")\n? float(\"1.5\")\n? str(12)\n? type(1)\n? type(\"a\")\n")
            .expect("translates");
    verify_module(&built_ins).expect("the verifier admits it");
}

/// `ord(s)` is `str.ord` (AZ-0325): a literal and a `str` parameter take the
/// service and the verifier admits the form; a value of another kind and a
/// wrong count of arguments are refused by name.
#[test]
fn ord_is_the_code_point_of_the_first_scalar_value() {
    let module =
        translated("? ord(\"A\")\ns = \"\\xE9\"\n? ord(s)\nfn f(c: str)\n    ? ord(c)\nf(\"b\")\n")
            .expect("translates");
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "StrOrd"), 3);
    assert!(refusal("? ord(1)\n").contains("`ord` of"));
    assert!(refusal("? ord(\"a\", \"b\")\n").contains("where it takes one"));
}

/// `chr(n)` and `hex(n)` are `int.chr` and `int.hex` (AZ-0342): a literal, an
/// `int` binding, an `int` parameter and a box of the file take the services,
/// which refuse a box of another kind at run time, and the verifier admits the
/// forms. An operand of another kind, a wrong count of arguments and a call
/// inside a `mem explicit` function, which would build a managed string, are
/// refused by name.
#[test]
fn chr_and_hex_are_the_forms_of_an_int_box() {
    let module = translated(
        "? chr(65)\nn = 255\n? hex(n)\nfn f(c)\n    ? chr(c)\n    ? hex(c)\nf(233)\n\
         xs = [65, 1]\n? chr(xs[0])\n? hex(xs[1])\n",
    )
    .expect("translates");
    verify_module(&module).expect("the verifier admits it");
    assert_eq!(count(&module, "IntChr"), 3);
    assert_eq!(count(&module, "IntHex"), 3);
    assert!(refusal("? chr(\"A\")\n").contains("`chr` of"));
    assert!(refusal("? hex(1.5)\n").contains("`hex` of"));
    assert!(refusal("? hex(true)\n").contains("`hex` of"));
    assert!(refusal("? chr(null)\n").contains("`chr` of"));
    assert!(refusal("? chr(65, 1)\n").contains("where it takes one"));
    assert!(refusal("? hex()\n").contains("where it takes one"));
    let explicit = "fn f() mem explicit -> int:\n    ? hex(255)\n    return 1\n? f()\n";
    assert!(refusal(explicit).contains("E-MEM-MANAGED"));
}

/// The result of `chr(n)` and of `hex(n)` is a built string (AZ-0350, the
/// decision (B-60)): `ord` and `len` of it, the concatenation with it, its
/// interpolation, its comparison with a string and its passage to a parameter
/// annotated `str` are admitted by the translation and pass the verifier of
/// the Typed IR, at the top level and inside a function. Before, the
/// translation took the result for a box of no kind: `ord` of it was refused
/// as the `ord` of a boxed value, and the string analysis refused the other
/// forms.
#[test]
fn the_results_of_chr_and_hex_are_built_strings() {
    for source in [
        "? ord(chr(66))\n",
        "? len(chr(233))\n",
        "? ord(hex(65))\n",
        "? len(hex(255))\n",
        "? \"a\" + chr(65)\n",
        "? hex(255) + \"a\"\n",
        "? $\"{chr(65)}\"\n",
        "? $\"n={hex(255)}\"\n",
        "? chr(65) == \"A\"\n",
        "? \"A\" != hex(65)\n",
        "fn f(s: str)\n    ? s\nf(chr(65))\nf(hex(255))\n",
        "fn g()\n    ? ord(chr(66))\n    ? len(hex(255))\n    ? \"a\" + chr(65)\n    \
         ? $\"{hex(255)}\"\n    ? chr(65) == \"A\"\n    return 0\ng()\n",
    ] {
        let module = translated(source)
            .unwrap_or_else(|diagnostics| panic!("{source:?}: refused: {diagnostics:?}"));
        verify_module(&module).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    }
    // The two services are called once per form, on the box of the argument.
    let module = translated("? ord(chr(66))\n? len(hex(255))\n").expect("translates");
    assert_eq!(count(&module, "IntChr"), 1);
    assert_eq!(count(&module, "IntHex"), 1);
    assert_eq!(count(&module, "StrOrd"), 1);
    assert_eq!(count(&module, "StrLen"), 1);
}
