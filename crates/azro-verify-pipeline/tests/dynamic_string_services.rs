//! The string services on a box the function does not prove a string box
//! (AZ-0359; the slice 4b of the plan of the dynamic values; the decision
//! (B-78)): `len(x)`, `x[i]`, the repetition and the six comparisons of a
//! string with an unproved box are admitted by a `kind.test` on the box. The
//! string arm takes the string service; the other arm takes the rule of a box
//! of unstated kind (`list.len`, `list.get`) or `raise.type`, which R10 lowers
//! with the text of the retired interpreter. A value the function proves keeps
//! the direct service, with no kind test. The repetition with an unproved
//! string operand is the dynamic arithmetic of R12.

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Op, OperatorCode, Terminator, ValueId};
use azro_verify_pipeline::translate_module;

fn translated(source: &str) -> azro_ir::Module {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let module = translate_module(&module, "m", source)
        .unwrap_or_else(|diagnostics| panic!("{source}: {diagnostics:?}"));
    verify_module(&module)
        .unwrap_or_else(|error| panic!("{source}: the verifier refuses it: {error}"));
    module
}

fn refused(source: &str) {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    assert!(
        translate_module(&module, "m", source).is_err(),
        "{source}: admitted"
    );
}

fn the_function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

fn instructions(function: &azro_ir::Function) -> Vec<&azro_ir::Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .collect()
}

fn count<F: std::borrow::Borrow<azro_ir::Function>>(function: F, is: fn(&Op) -> bool) -> usize {
    let function = function.borrow();
    instructions(function).iter().filter(|i| is(&i.op)).count()
}

fn kind_tests(op: &Op) -> bool {
    matches!(op, Op::KindTest { .. })
}

fn is(op: &Op, row: BinaryOp) -> bool {
    matches!(op, Op::Binary { op, .. } if *op == row)
}

fn str_len(op: &Op) -> bool {
    matches!(op, Op::StrLen { .. })
}

fn str_get(op: &Op) -> bool {
    matches!(op, Op::StrGet { .. })
}

fn list_len(op: &Op) -> bool {
    matches!(op, Op::ListLen { .. })
}

fn list_get(op: &Op) -> bool {
    matches!(op, Op::ListGet { .. })
}

fn str_repeat(op: &Op) -> bool {
    matches!(op, Op::StrRepeat { .. })
}

fn dyn_mul(op: &Op) -> bool {
    matches!(
        op,
        Op::DynBinop {
            op: OperatorCode::Mul,
            ..
        }
    )
}

/// The `br` of `function` whose condition tests a string kind of the value its
/// then-edge passes: the then block, the else block and the tested box.
fn string_branch(
    function: &azro_ir::Function,
) -> Option<(&azro_ir::Block, &azro_ir::Block, ValueId)> {
    for block in &function.blocks {
        let Terminator::Br {
            cond,
            then_edge,
            else_edge,
            ..
        } = &block.term
        else {
            continue;
        };
        let [tested] = then_edge.args.as_slice() else {
            continue;
        };
        let tests_string = |value: &ValueId| {
            instructions(function).into_iter().any(|instruction| {
                instruction.result.as_ref() == Some(value)
                    && matches!(
                        &instruction.op,
                        Op::KindTest { operand, kind: azro_ir::Kind::StrStatic | azro_ir::Kind::Str }
                            if operand == tested
                    )
            })
        };
        let is_or = instructions(function).into_iter().any(|instruction| {
            instruction.result.as_ref() == Some(cond)
                && matches!(&instruction.op, Op::Binary { op: BinaryOp::BOr, lhs, rhs }
                    if tests_string(lhs) && tests_string(rhs))
        });
        if !is_or {
            continue;
        }
        let then = function
            .blocks
            .iter()
            .find(|other| other.label == then_edge.target)?;
        let else_block = function
            .blocks
            .iter()
            .find(|other| other.label == else_edge.target)?;
        return Some((then, else_block, tested.clone()));
    }
    None
}

fn holds(block: &azro_ir::Block, is: impl Fn(&Op) -> bool) -> bool {
    block.instrs.iter().any(|instruction| is(&instruction.op))
}

/// The two arms of the string services of a box: a string branch whose then
/// block holds `string` and whose else block holds `other`.
fn two_arms(module: &azro_ir::Module, name: &str, string: fn(&Op) -> bool, other: fn(&Op) -> bool) {
    let function = the_function(module, name);
    let (then, else_block, _) = string_branch(function)
        .unwrap_or_else(|| panic!("no string kind test in {name}: {:?}", function.blocks));
    assert!(holds(then, string), "the string arm: {then:?}");
    assert!(holds(else_block, other), "the other arm: {else_block:?}");
}

const ROWS: [(&str, BinaryOp); 6] = [
    ("==", BinaryOp::SEq),
    ("!=", BinaryOp::SNe),
    ("<", BinaryOp::SLt),
    ("<=", BinaryOp::SLe),
    (">", BinaryOp::SGt),
    (">=", BinaryOp::SGe),
];

/// `len(x)` on a box the function does not prove: a value read from a dict, a
/// merge of a string and a list, a loop a back edge turns into a list, and the
/// box of a two-kind binding. Each takes a kind test; the string arm holds
/// `str.len`, the other arm `list.len`; the module passes the verifier.
#[test]
fn len_of_an_unproved_box_is_a_kind_test() {
    for source in [
        "x = \"ab\"\nif 1\n    x = [1]\n? len(x)\n",
        "x = \"ab\"\nwhile 0 < 0\n    ? len(x)\n    x = [1]\n",
    ] {
        let module = translated(source);
        two_arms(&module, "module", str_len, list_len);
    }
    let module = translated("x = 1\nx = \"a\"\nfn f()\n    ? len(x)\nf()\n");
    two_arms(&module, "f", str_len, list_len);
    let function = the_function(&module, "f");
    let (_, _, tested) = string_branch(function).expect("the test");
    assert!(
        instructions(function).into_iter().any(|instruction| {
            instruction.result.as_ref() == Some(&tested)
                && matches!(instruction.op, Op::LoadGlobal { .. })
        }),
        "the tested box is the read of the binding"
    );
}

/// `x[i]` on a box the function does not prove: the string arm holds `str.get`
/// on its parameter, the other arm `list.get` on the box; the result is the
/// parameter of the join, which may carry a handle.
#[test]
fn the_index_of_an_unproved_box_is_a_kind_test() {
    let module = translated("x = \"ab\"\nif 1\n    x = [1]\n? x[0]\n");
    two_arms(&module, "module", str_get, list_get);
    let module = translated("x = 1\nx = \"a\"\nfn f()\n    ? x[0]\nf()\n");
    two_arms(&module, "f", str_get, list_get);
}

/// A box no path can give a string keeps the rule of a list (AZ-0359, the
/// ruling R2): the value of a dict takes `list.len` and `list.get` with no
/// string test, as before the slice.
#[test]
fn a_box_no_path_gives_a_string_keeps_the_rule_of_a_list() {
    let module = translated("d = {\"k\": 1}\n? len(d[\"k\"])\n? d[\"k\"][0]\n");
    let function = the_function(&module, "module");
    assert_eq!(count(function, kind_tests), 0, "{function:?}");
    assert_eq!(count(function, list_len), 1);
    assert_eq!(count(function, list_get), 1);
}

/// What the function proves keeps the direct service: a `str` value, a built
/// string, the slot of a binding that holds a string alone, a list and a dict
/// the translation knows. No kind test is built.
#[test]
fn a_proved_string_keeps_the_direct_service() {
    for (source, name) in [
        ("? len(\"abc\")\n? \"abc\"[0]\n", "module"),
        ("s = \"a\" + \"b\"\n? len(s)\n? s[0]\n", "module"),
        ("x = \"abc\"\nfn f()\n    ? len(x)\n    ? x[0]\nf()\n", "f"),
        ("fn f(s: str)\n    ? len(s)\nf(\"a\")\n", "f"),
    ] {
        let module = translated(source);
        // The function under test alone: the module body of the last two
        // sources calls `f` and holds no form of its own.
        let function = the_function(&module, name);
        assert_eq!(count(function, kind_tests), 0, "{source}: {function:?}");
        assert_eq!(count(function, list_len), 0, "{source}");
        assert_eq!(count(function, list_get), 0, "{source}");
    }
    for source in ["? len([1, 2])\n? [1, 2][0]\n", "? len({\"a\": 1})\n"] {
        let module = translated(source);
        assert_eq!(
            count(the_function(&module, "module"), kind_tests),
            0,
            "{source}"
        );
    }
}

/// A `str` key on a box of an unknown kind stays `dict.get` (R30 refuses a box
/// that is no dict); a slice of a box stays refused by name.
#[test]
fn a_string_key_keeps_the_rule_of_a_dict() {
    let module = translated("d = {\"k\": {\"a\": 1}}\n? d[\"k\"][\"a\"]\n");
    let function = the_function(&module, "module");
    assert_eq!(count(function, kind_tests), 0);
    assert_eq!(count(function, |op| matches!(op, Op::DictGet { .. })), 2);
}

/// The repetition with a string operand the function does not prove is the
/// dynamic arithmetic: `dyn.binop AZOP_MUL` on the two boxes, no `str.repeat`.
/// The count of a proved string stays `str.repeat`.
#[test]
fn the_repetition_of_an_unproved_string_is_the_dynamic_arithmetic() {
    let module = translated("x = 1\nx = \"a\"\nfn f()\n    ? x * 2\n    ? 2 * x\nf()\n");
    let function = the_function(&module, "f");
    assert_eq!(count(function, dyn_mul), 2, "{function:?}");
    assert_eq!(count(function, str_repeat), 0);
    let module = translated("x = \"ab\"\nif 1\n    x = [1]\n? x * 2\n");
    assert_eq!(count(the_function(&module, "module"), dyn_mul), 1);
    assert_eq!(count(the_function(&module, "module"), str_repeat), 0);
    // Guards: a proved string and an unproved count.
    let module = translated("? \"ab\" * 3\nx = \"ab\"\nfn f()\n    ? x * 2\nf()\n");
    assert_eq!(count(the_function(&module, "module"), str_repeat), 1);
    assert_eq!(count(the_function(&module, "f"), str_repeat), 1);
    let module = translated("d = {\"k\": 2}\n? \"ab\" * d[\"k\"]\n");
    assert_eq!(count(the_function(&module, "module"), dyn_mul), 1);
}

/// The six comparisons of a string with an unproved box, in both orders: a
/// kind test on the box; the string arm holds the row on its parameter; the
/// other arm ends with `raise.type` of the comparison's code.
#[test]
fn a_comparison_of_a_string_with_an_unproved_box_is_a_kind_test_and_a_raise() {
    for (source_op, row) in ROWS {
        for source in [
            format!("d = {{\"k\": 1}}\n? \"ab\" {source_op} d[\"k\"]\n"),
            format!("d = {{\"k\": 1}}\n? d[\"k\"] {source_op} \"ab\"\n"),
            format!("x = \"ab\"\nif 1\n    x = 1\n? x {source_op} \"ab\"\n"),
        ] {
            let module = translated(&source);
            let function = the_function(&module, "module");
            let (then, else_block, _) =
                string_branch(function).unwrap_or_else(|| panic!("{source}: no kind test"));
            assert!(holds(then, |op| is(op, row)), "{source}: {then:?}");
            assert!(
                matches!(&else_block.term, Terminator::RaiseType { .. }),
                "{source}: {else_block:?}"
            );
        }
    }
    let module = translated("x = 1\nx = \"a\"\nfn f()\n    ? x == \"a\"\nf()\n");
    let function = the_function(&module, "f");
    let (_, else_block, _) = string_branch(function).expect("the test in f");
    assert!(matches!(
        &else_block.term,
        Terminator::RaiseType {
            op: OperatorCode::Eq,
            ..
        }
    ));
    // Guards: two proved strings keep their row with no kind test.
    let module = translated(
        "s = \"a\" + \"b\"\n? s == \"ab\"\nx = \"abc\"\nfn f()\n    ? x == \"a\"\nf()\n",
    );
    for function in &module.functions {
        assert_eq!(count(function, kind_tests), 0, "{function:?}");
    }
}

/// `x + y` on two unproved boxes stays the dynamic arithmetic of R12: no kind
/// test, no `raise.type`.
#[test]
fn two_unproved_boxes_under_plus_stay_the_dynamic_arithmetic() {
    let module = translated("xs = [\"a\", 1]\n? xs[0] + xs[1]\n");
    let function = the_function(&module, "module");
    assert_eq!(count(function, kind_tests), 0);
    assert!(
        function
            .blocks
            .iter()
            .all(|block| !matches!(block.term, Terminator::RaiseType { .. }))
    );
}

/// The refusals that protect a contract stay: inside a `mem explicit` function
/// no kind test is built and the forms keep their refusal.
#[test]
fn the_explicit_domain_keeps_its_refusals() {
    refused("fn f() mem explicit:\n    d = {\"k\": 1}\n    ? len(d[\"k\"])\n");
    refused("fn f() mem explicit:\n    d = {\"k\": 1}\n    ? d[\"k\"][0]\n");
    refused("x = 1\nx = \"a\"\nfn f() mem explicit:\n    ? x * 2\n");
    refused("x = 1\nx = \"a\"\nfn f() mem explicit:\n    ? x == \"a\"\n");
}

/// The use is decided once the function is built: a loop a back edge keeps a
/// string builds no kind test for the `len` inside it.
#[test]
fn a_loop_that_keeps_a_string_tests_nothing() {
    let module = translated("x = \"ab\"\nwhile 0 < 0\n    ? len(x)\n    x = x + \"!\"\n");
    let function = the_function(&module, "module");
    assert_eq!(count(function, kind_tests), 0);
    assert_eq!(count(function, str_len), 1);
}

fn str_upper(op: &Op) -> bool {
    matches!(op, Op::StrUpper { .. })
}

fn str_split(op: &Op) -> bool {
    matches!(op, Op::StrSplit { .. })
}

fn str_find(op: &Op) -> bool {
    matches!(op, Op::StrFind { .. })
}

fn dyn_in(op: &Op) -> bool {
    matches!(
        op,
        Op::DynBinop {
            op: OperatorCode::In,
            ..
        }
    )
}

fn instance_call(op: &Op) -> bool {
    matches!(op, Op::InstanceCall { .. })
}

/// The five methods of a string on a box the function does not prove a string:
/// a kind test on the box; the string arm
/// holds the method's service on its parameter, the other arm `instance.call`
/// on the box, which R50 answers with the error 19 on a box of another kind.
/// A receiver read from a dict, and a local merged from a string and a list
/// (the service ran on the unchecked box before, and R16 answered with its
/// text on the other kind).
#[test]
fn the_five_methods_on_an_unproved_box_are_a_kind_test() {
    /// A predicate on an instruction, as `two_arms` takes the arms' rows.
    type Row = fn(&Op) -> bool;
    let methods: [(&str, Row); 5] = [
        ("upper()", str_upper),
        ("split(\"b\")", str_split),
        ("contains(\"a\")", dyn_in),
        ("find(\"b\")", str_find),
        ("repeat(2)", str_repeat),
    ];
    for (call, service) in methods {
        let module = translated(&format!(
            "d = {{\"k\": \"ab\"}}\nfn f()\n    ? d[\"k\"].{call}\nf()\n"
        ));
        two_arms(&module, "f", service, instance_call);
        let module = translated(&format!(
            "fn f()\n    x = [1]\n    if 0\n        x = \"ab\"\n    ? x.{call}\nf()\n"
        ));
        two_arms(&module, "f", service, instance_call);
    }
}

/// The result of the method keeps its type across the join: `find` gives an
/// `int` a caller adds an `int` to, and the other arm gives it through one
/// `unbox -> int`, the kind test of a box the method of an instance returned.
#[test]
fn the_result_of_a_method_on_an_unproved_box_keeps_its_type() {
    let module = translated("d = {\"k\": \"ab\"}\nfn f()\n    ? d[\"k\"].find(\"b\") + 1\nf()\n");
    let function = the_function(&module, "f");
    assert_eq!(count(function, str_find), 1);
    assert_eq!(count(function, instance_call), 1);
    assert_eq!(
        instructions(function)
            .iter()
            .filter(|instruction| matches!(&instruction.op, Op::Unbox { .. }))
            .count(),
        1,
        "the other arm unboxes the answer of R50 to an `int`"
    );
    assert_eq!(count(function, |op| is(op, BinaryOp::IAdd)), 1);
}

/// A receiver of a kind the translation states keeps its path: an instance
/// calls the method of its class, a list or a dict answers the error 19
/// through R50 with no kind test, and a proved string keeps the direct
/// service. A call of the five methods with a wrong shape on an unproved
/// receiver keeps the path of R50 too: the receiver may be an instance whose
/// method takes that shape.
#[test]
fn the_other_receivers_keep_their_paths() {
    let module = translated(
        "d = {\"k\": \"ab\"}\nfn cat(a: str, b: str) -> str\n    return a + b\nfn f()\n    ? cat(\"a\", \"b\").upper()\n    ? cat(\"a\", \"b\").split(\"a\")\nf()\n",
    );
    let function = the_function(&module, "f");
    assert_eq!(count(function, kind_tests), 0, "a `str` value is proved");
    assert_eq!(count(function, str_upper), 1);
    assert_eq!(count(function, instance_call), 0);
    let module = translated("xs = [1]\nfn f()\n    ? xs.upper()\nf()\n");
    let function = the_function(&module, "f");
    assert_eq!(count(function, kind_tests), 0, "a list is a stated kind");
    assert_eq!(count(function, instance_call), 1);
    let module = translated(
        "d = {\"k\": 1}\nfn f()\n    ? d[\"k\"].upper(1)\n    ? d[\"k\"].split()\nf()\n",
    );
    let function = the_function(&module, "f");
    assert_eq!(count(function, kind_tests), 0, "a wrong shape keeps R50");
    assert_eq!(count(function, instance_call), 2);
    let module = translated("d = {\"k\": 1}\nfn f()\n    ? d[\"k\"].foo()\nf()\n");
    let function = the_function(&module, "f");
    assert_eq!(count(function, kind_tests), 0, "another method keeps R50");
    assert_eq!(count(function, instance_call), 1);
}
