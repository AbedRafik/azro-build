//! The translation of the dict constructs (AZ-0099, slice 4d): the literal
//! `{k: v, ...}` is `dict.new` of the boxes of its keys and of its values,
//! the read `d[k]` is `dict.get`, the store `d[k] = v` is `dict.set`, the
//! attribute `d.name` is the read of the key `"name"`, `k in d` is
//! `dict.has` and `len(d)` is `dict.len`, on a value the translation knows
//! to be a dict: a literal, a parameter annotated `dict` or the result of a
//! callee annotated `-> dict` (the decision (291) of the Director). The
//! iteration of a dict stays refused by name, and a dict construct inside a
//! `mem explicit` function is refused with E-MEM-MANAGED, as a list one.

use azro_ir::printer::print_module;
use azro_ir::{BinaryOp, Op, Type};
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

/// The ops of the module body, as names.
fn ops(module: &azro_ir::Module) -> Vec<String> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DictNew { keys, values } => {
                format!("dict.new {} {}", keys.len(), values.len())
            }
            Op::DictLen { .. } => "dict.len".to_owned(),
            Op::DictGet { .. } => "dict.get".to_owned(),
            Op::DictSet { .. } => "dict.set".to_owned(),
            Op::DictHas { .. } => "dict.has".to_owned(),
            Op::ListNew { .. } => "list.new".to_owned(),
            Op::ListGet { .. } => "list.get".to_owned(),
            Op::ListLen { .. } => "list.len".to_owned(),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::ConstInt(value) => format!("const.int {value}"),
            Op::ConstStr(value) => format!("const.str {value:?}"),
            Op::ConstBool(value) => format!("const.bool {value}"),
            Op::Binary { op, .. } => format!("binary {op}"),
            _ => "other".to_owned(),
        })
        .collect()
}

const DICTS_CASE: &str = include_str!("../../azro-cli/tests/compat/L1/dicts.az");

#[test]
fn the_corpus_cases_translate_to_their_dict_forms() {
    for name in [
        "dicts",
        "dict_missing_key",
        "dict_multi_key_lookups",
        "syntax_dict_attribute_access",
        "dict_argument",
        "dict_return",
        "dict_return_owned",
        "dict_unhashable_key",
        "dict_key_type_error",
    ] {
        let path = format!("../azro-cli/tests/compat/L1/{name}.az");
        let source = std::fs::read_to_string(&path).expect("the corpus case");
        let module = translated(&source);
        let text = print_module(&module);
        assert!(text.contains("dict.new"), "{name}:\n{text}");
    }
    let ops = ops(&translated(DICTS_CASE));
    assert_eq!(ops[0], "const.str \"name\"");
    assert_eq!(ops[1], "box");
    assert_eq!(ops[2], "const.str \"Ada\"");
    assert_eq!(ops[3], "box");
    assert_eq!(ops[4], "dict.new 1 1");
    assert!(ops.contains(&"dict.get".to_owned()));
    assert!(ops.contains(&"dict.len".to_owned()));
    assert!(ops.contains(&"dict.set".to_owned()));
    assert_eq!(ops.iter().filter(|op| *op == "dict.has").count(), 2);
    assert!(ops.contains(&"dict.new 0 0".to_owned()), "{ops:?}");
    assert!(ops.contains(&"dict.new 1 1".to_owned()));
    assert!(
        !ops.iter().any(|op| op.starts_with("list.")),
        "no list form in {ops:?}"
    );
}

#[test]
fn a_literal_boxes_its_keys_and_values_and_a_read_is_a_box() {
    let module = translated("d = {1: \"one\", true: [2]}\n? d[1]\n? d[true]\n");
    let ops = ops(&module);
    assert_eq!(
        ops,
        [
            "const.int 1",
            "box",
            "const.str \"one\"",
            "box",
            "const.bool true",
            "box",
            "const.int 2",
            "box",
            "list.new",
            "dict.new 2 2",
            "const.int 1",
            "box",
            "dict.get",
            "print",
            "const.bool true",
            "box",
            "dict.get",
            "print",
        ]
    );
    // The result of a read is a box of `dynamic` type.
    let read = module.functions[0].blocks[0]
        .instrs
        .iter()
        .find(|instruction| matches!(instruction.op, Op::DictGet { .. }))
        .expect("a read");
    assert_eq!(read.ty, Some(Type::Dynamic));
    let printed = text("d = {\"k\": null}\n? d[\"k\"]\n");
    assert!(printed.contains("dict.new"), "{printed}");
}

#[test]
fn an_attribute_a_membership_and_a_len_translate_on_a_known_dict() {
    let ops = ops(&translated(
        "p = {\"x\": 1}\n? p.x\n? \"x\" in p\n? \"y\" not in p\n? len(p)\np.y = 2\n",
    ));
    // `p.x`: the key is the attribute as a static string, boxed.
    assert_eq!(&ops[5..9], ["const.str \"x\"", "box", "dict.get", "print"]);
    // `in`: the answer is a bool, boxed for the print.
    assert_eq!(&ops[9..13], ["const.str \"x\"", "box", "dict.has", "box"]);
    assert_eq!(ops[13], "print");
    // `not in`: the answer compared with `false`.
    assert_eq!(
        &ops[14..21],
        [
            "const.str \"y\"",
            "box",
            "dict.has",
            "const.bool false",
            "binary beq",
            "box",
            "print",
        ]
    );
    assert_eq!(&ops[21..24], ["dict.len", "box", "print"]);
    // `p.y = 2`: the attribute as a key, then a store through its box.
    assert_eq!(
        &ops[24..],
        ["const.str \"y\"", "box", "const.int 2", "box", "dict.set"]
    );
    assert_eq!(ops.len(), 29, "{ops:?}");
}

#[test]
fn a_callee_annotated_dict_gives_a_dict_the_translation_knows() {
    let module = translated(
        "fn make() -> dict:\n    return {\"a\": 1}\n\nfn show(d: dict):\n    x = make()\n    ? x[\"a\"]\n    ? len(x)\n    ? \"a\" in x\n    x[\"b\"] = 2\n    ? d[\"a\"]\n    ? len(d)\n",
    );
    let make = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "make")
        .expect("the callee");
    assert_eq!(
        make.result,
        Type::Dynamic,
        "the result of a dict callee is a box"
    );
    let main = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "show")
        .expect("the caller");
    assert_eq!(
        main.params[0].ty,
        Type::Dynamic,
        "a `dict` parameter is a box"
    );
    let names: Vec<String> = main.blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DictGet { .. } => "dict.get".to_owned(),
            Op::DictLen { .. } => "dict.len".to_owned(),
            Op::DictHas { .. } => "dict.has".to_owned(),
            Op::DictSet { .. } => "dict.set".to_owned(),
            Op::Call { callee, .. } => format!("call {}", callee.as_str()),
            Op::ListGet { .. } | Op::ListLen { .. } => "list form".to_owned(),
            _ => "other".to_owned(),
        })
        .collect();
    assert_eq!(
        names
            .iter()
            .filter(|name| name.starts_with("dict."))
            .count(),
        6,
        "{names:?}"
    );
    assert!(
        !names.iter().any(|name| name == "list form"),
        "a dict never reaches a list form: {names:?}"
    );
    // A parameter annotated `list` stays a list for the translation.
    let ops = ops(&translated(
        "fn main(xs: list):\n    ? xs[0]\n    ? len(xs)\n",
    ));
    let module = translated("fn main(xs: list):\n    ? xs[0]\n    ? len(xs)\n");
    let main = &module.functions[0];
    assert_eq!(main.params[0].ty, Type::Dynamic);
    assert!(ops.contains(&"list.get".to_owned()), "{ops:?}");
    assert!(ops.contains(&"list.len".to_owned()), "{ops:?}");
}

/// Two values read from a dict add through R12 (AZ-0354): the addition is a
/// `dyn.binop` on the two boxes, with no unboxing through R16; the service
/// decides at run time that two `int` boxes add (the corpus case
/// `dict_multi_key_lookups` sums three reads).
#[test]
fn two_values_read_from_a_dict_add_through_r12() {
    let module = translated("d = {\"a\": 1, \"b\": 2}\n? d[\"a\"] + d[\"b\"]\n");
    let unboxes = module.functions[0].blocks[0]
        .instrs
        .iter()
        .filter(|instruction| matches!(instruction.op, Op::Unbox { .. }))
        .count();
    assert_eq!(unboxes, 0);
    let adds = module.functions[0].blocks[0]
        .instrs
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.op,
                Op::DynBinop {
                    op: azro_ir::OperatorCode::Add,
                    ..
                }
            )
        })
        .count();
    assert_eq!(adds, 1);
}

#[test]
fn the_constructs_outside_the_subset_are_refused_by_name() {
    for (source, construct) in [
        // A `for` over a dict translates since AZ-0165 (the test below).
        ("x = 1\n? x.name\n", "a field access"),
        ("xs = [1]\n? xs.name\n", "a field access"),
        // The equality of two boxes and the membership in a list translate
        // since AZ-0099, slice 4e (`tests/comparisons.rs`); an order of two
        // boxes keeps its refusal.
        (
            "d = {\"a\": 1}\n? d[\"a\"] < d[\"a\"]\n",
            "the operator `<` on a boxed value",
        ),
        // A store of an attribute into a value that is neither `self` nor
        // an instance of a known class (AZ-0158): named as the class is.
        (
            "xs = [1]\nxs.name = 2\n",
            "a store of an attribute into a value whose class is not known",
        ),
        (
            "x = 1\nx.name = 2\n",
            "a store of an attribute into a value whose class is not known",
        ),
        ("? 1 in 2\n", "`in`"),
        ("d = {}\n? d.append(1)\n", "a call of `append`"),
        ("d = {}\n? d[0:1]\n", "a slice"),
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
/// function, as the diagnostics of the translation carry it (AZ-0145).
const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// The dict forms inside a `mem explicit` function carry E-MEM-MANAGED
/// (AZ-0145). A dict literal is refused at the literal; a `mem explicit`
/// function holds no handle of a managed object, so its parameter annotated
/// `dict` is refused at the signature before any form on it (AZ-0145,
/// VERIFY-49 F3, as a parameter annotated `list` is; the merge of the two
/// slices): the four cases name the parameter.
#[test]
fn the_dict_forms_inside_a_mem_explicit_function_are_refused_with_e_mem_managed() {
    for (source, form) in [
        (
            "fn f() mem explicit:\n    d = {\"a\": 1}\n    return 1\n",
            "a dict literal",
        ),
        (
            "fn f(d: dict) mem explicit:\n    ? d[\"a\"]\n    return 1\n",
            "a parameter annotated `dict`",
        ),
        (
            "fn f(d: dict) mem explicit:\n    d[\"a\"] = 1\n    return 1\n",
            "a parameter annotated `dict`",
        ),
        (
            "fn f(d: dict) mem explicit:\n    ? len(d)\n    return 1\n",
            "a parameter annotated `dict`",
        ),
        (
            "fn f(d: dict) mem explicit:\n    ? \"a\" in d\n    return 1\n",
            "a parameter annotated `dict`",
        ),
    ] {
        let diagnostics = translate_module(
            &azro_parser::parse(source).expect("the source parses"),
            "program",
            source,
        )
        .expect_err("the native entry refuses the file");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        let message = &diagnostics[0].message;
        assert!(message.contains(MEM_MANAGED), "{message}");
        assert!(
            message.contains(&format!("{form} inside a `mem explicit` function")),
            "{message}"
        );
    }
}

/// A `for` over a dict iterates the snapshot of its keys since AZ-0165: a
/// literal, a name, an empty dict, a dict local to a function, a parameter
/// annotated `dict` and the result of a callee annotated `-> dict` translate
/// through `dict.keys` and pass the verifier.
#[test]
fn a_loop_over_a_dict_translates_through_its_keys() {
    for source in [
        "d = {\"a\": 1}\nfor k in d:\n    ? k\n",
        "for k in {\"a\": 1}:\n    ? k\n",
        "d = {}\nfor k in d:\n    ? k\n",
        "fn f():\n    d = {}\n    for k in d:\n        ? k\n",
        "fn f(d: dict):\n    for k in d:\n        ? k\n",
        "fn make() -> dict:\n    return {}\n\nfn f():\n    d = make()\n    for k in d:\n        ? k\n",
    ] {
        let text = text(source);
        assert!(text.contains("dict.keys"), "{source}:\n{text}");
    }
}
