//! The dict forms of the Typed IR (AZ-0099, slice 4d; the plan of the
//! managed collections, section 4): `dict.new`, `dict.len`, `dict.get`,
//! `dict.set` and `dict.has` print as written, verify in a function with its
//! `err` block, are refused by V13 when the dict, a key or a value is not a
//! box or when `dict.new` takes as many values as keys, by R1 when a written
//! result type contradicts the row or a store defines a value, and the
//! string plan names the results of a `dict.new` and of a `dict.get` as
//! values that may carry a handle, and no other value.

use azro_ir::printer::print_instruction;
use azro_ir::strings::string_plan;
use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, SourceLoc, Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// The box `%result` of the integer `%operand`: `box %operand -> dynamic`.
fn boxed(result: &str, operand: &str) -> Instruction {
    ins(
        Some(result),
        Some(Type::Dynamic),
        Op::Box {
            operand: v(operand),
        },
    )
}

/// A function holding `instrs` in its entry block, with an `err` block when
/// `with_err`, and the module holding it.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        },
    }];
    if with_err {
        blocks.push(Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Module {
        classes: Vec::new(),
        name: "dicts".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::from("module"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }],
    }
}

fn int(name: &str) -> Instruction {
    ins(Some(name), None, Op::ConstInt(1))
}

/// The boxes `%k` and `%x`, built from an integer each, and the integer `%i`.
fn setup() -> Vec<Instruction> {
    vec![
        int("a"),
        boxed("k", "a"),
        int("b"),
        boxed("x", "b"),
        int("i"),
    ]
}

fn the_forms_print_as_written() {
    let forms = [
        (
            ins(
                Some("d"),
                Some(Type::Dynamic),
                Op::DictNew {
                    keys: vec![v("k")],
                    values: vec![v("x")],
                },
            ),
            "%d = dict.new [%k], [%x] -> dynamic",
        ),
        (
            ins(Some("n"), Some(Type::Int), Op::DictLen { dict: v("d") }),
            "%n = dict.len %d -> int",
        ),
        (
            ins(
                Some("e"),
                Some(Type::Dynamic),
                Op::DictGet {
                    dict: v("d"),
                    key: v("k"),
                },
            ),
            "%e = dict.get %d, %k -> dynamic",
        ),
        (
            ins(
                None,
                None,
                Op::DictSet {
                    dict: v("d"),
                    key: v("k"),
                    value: v("x"),
                },
            ),
            "dict.set %d, %k, %x",
        ),
        (
            ins(
                Some("h"),
                Some(Type::Bool),
                Op::DictHas {
                    dict: v("d"),
                    key: v("k"),
                },
            ),
            "%h = dict.has %d, %k -> bool",
        ),
    ];
    for (instruction, text) in forms {
        let line = print_instruction(&instruction);
        assert!(line.trim().starts_with(text), "{line:?} vs {text:?}");
    }
    // An empty dict prints its two empty lists.
    let empty = ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::DictNew {
            keys: Vec::new(),
            values: Vec::new(),
        },
    );
    let line = print_instruction(&empty);
    assert!(
        line.trim().starts_with("%d = dict.new [], [] -> dynamic"),
        "{line:?}"
    );
}

#[test]
fn the_five_forms_print_as_written() {
    the_forms_print_as_written();
}

#[test]
fn the_five_forms_verify_with_an_err_block() {
    let mut instrs = setup();
    instrs.extend([
        ins(
            Some("d"),
            Some(Type::Dynamic),
            Op::DictNew {
                keys: vec![v("k")],
                values: vec![v("x")],
            },
        ),
        ins(Some("n"), Some(Type::Int), Op::DictLen { dict: v("d") }),
        ins(
            Some("e"),
            Some(Type::Dynamic),
            Op::DictGet {
                dict: v("d"),
                key: v("k"),
            },
        ),
        ins(
            None,
            None,
            Op::DictSet {
                dict: v("d"),
                key: v("k"),
                value: v("e"),
            },
        ),
        ins(
            Some("h"),
            Some(Type::Bool),
            Op::DictHas {
                dict: v("d"),
                key: v("k"),
            },
        ),
    ]);
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
    // A key and a value that are boxes read from a dict are admitted: the
    // read value is a box, which the dict forms take.
    let mut instrs = setup();
    instrs.extend([
        ins(
            Some("d"),
            Some(Type::Dynamic),
            Op::DictNew {
                keys: Vec::new(),
                values: Vec::new(),
            },
        ),
        ins(
            Some("e"),
            Some(Type::Dynamic),
            Op::DictGet {
                dict: v("d"),
                key: v("k"),
            },
        ),
        ins(Some("n"), Some(Type::Int), Op::DictLen { dict: v("e") }),
    ]);
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
}

#[test]
fn a_function_without_its_err_block_is_refused_by_v6() {
    for op in [
        Op::DictNew {
            keys: vec![v("k")],
            values: vec![v("x")],
        },
        Op::DictLen { dict: v("k") },
        Op::DictGet {
            dict: v("k"),
            key: v("k"),
        },
        Op::DictSet {
            dict: v("k"),
            key: v("k"),
            value: v("x"),
        },
        Op::DictHas {
            dict: v("k"),
            key: v("k"),
        },
    ] {
        let mut instrs = setup();
        let result = match &op {
            Op::DictSet { .. } => None,
            Op::DictLen { .. } => Some("n"),
            Op::DictHas { .. } => Some("h"),
            _ => Some("d"),
        };
        instrs.push(ins(result, None, op));
        let error =
            verify_module(&module_of(instrs, false)).expect_err("the err block is required");
        assert_eq!(error.id, "V6");
    }
}

fn refused(instrs: Vec<Instruction>) -> VerifierError {
    verify_module(&module_of(instrs, true)).expect_err("the module is refused")
}

#[test]
fn a_dict_that_is_not_a_box_is_refused_by_v13() {
    for op in [
        Op::DictLen { dict: v("i") },
        Op::DictGet {
            dict: v("i"),
            key: v("k"),
        },
        Op::DictSet {
            dict: v("i"),
            key: v("k"),
            value: v("x"),
        },
        Op::DictHas {
            dict: v("i"),
            key: v("k"),
        },
    ] {
        let mut instrs = setup();
        let result = match &op {
            Op::DictSet { .. } => None,
            Op::DictLen { .. } => Some("n"),
            Op::DictHas { .. } => Some("h"),
            _ => Some("d"),
        };
        instrs.push(ins(result, None, op));
        let error = refused(instrs);
        assert_eq!(error.id, "V13", "{error}");
        assert!(error.to_string().contains("the dict"), "{error}");
    }
}

#[test]
fn a_key_or_a_value_that_is_not_a_box_is_refused_by_v13() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::DictNew {
            keys: vec![v("k"), v("i")],
            values: vec![v("x"), v("x")],
        },
    ));
    let error = refused(instrs);
    assert_eq!(error.id, "V13", "{error}");
    assert!(
        error.to_string().contains("key 2") && error.to_string().contains("int"),
        "{error}"
    );
    let mut instrs = setup();
    instrs.push(ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::DictNew {
            keys: vec![v("k")],
            values: vec![v("i")],
        },
    ));
    let error = refused(instrs);
    assert_eq!(error.id, "V13", "{error}");
    assert!(error.to_string().contains("value 1"), "{error}");
    for op in [
        Op::DictGet {
            dict: v("k"),
            key: v("i"),
        },
        Op::DictHas {
            dict: v("k"),
            key: v("i"),
        },
        Op::DictSet {
            dict: v("k"),
            key: v("i"),
            value: v("x"),
        },
        Op::DictSet {
            dict: v("k"),
            key: v("k"),
            value: v("i"),
        },
    ] {
        let mut instrs = setup();
        let result = match &op {
            Op::DictSet { .. } => None,
            Op::DictHas { .. } => Some("h"),
            _ => Some("d"),
        };
        instrs.push(ins(result, None, op));
        let error = refused(instrs);
        assert_eq!(error.id, "V13", "{error}");
    }
}

#[test]
fn a_dict_new_whose_lists_differ_is_refused_by_v13() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::DictNew {
            keys: vec![v("k")],
            values: vec![v("x"), v("x")],
        },
    ));
    let error = refused(instrs);
    assert_eq!(error.id, "V13", "{error}");
    assert!(
        error.to_string().contains("1 key(s) and 2 value(s)"),
        "{error}"
    );
}

#[test]
fn a_written_result_type_other_than_the_row_is_refused_by_r1() {
    for op in [
        Op::DictNew {
            keys: vec![v("k")],
            values: vec![v("x")],
        },
        Op::DictGet {
            dict: v("k"),
            key: v("k"),
        },
    ] {
        let mut instrs = setup();
        instrs.push(ins(Some("d"), Some(Type::Int), op));
        assert_eq!(refused(instrs).id, "R1");
    }
    let mut instrs = setup();
    instrs.push(ins(
        Some("n"),
        Some(Type::Dynamic),
        Op::DictLen { dict: v("k") },
    ));
    assert_eq!(refused(instrs).id, "R1");
    let mut instrs = setup();
    instrs.push(ins(
        Some("h"),
        Some(Type::Dynamic),
        Op::DictHas {
            dict: v("k"),
            key: v("k"),
        },
    ));
    assert_eq!(refused(instrs).id, "R1");
}

#[test]
fn a_store_defines_no_value() {
    let mut instrs = setup();
    instrs.push(ins(
        Some("s"),
        None,
        Op::DictSet {
            dict: v("k"),
            key: v("k"),
            value: v("x"),
        },
    ));
    let error = refused(instrs);
    assert_eq!(error.id, "R1", "{error}");
    assert!(error.to_string().contains("defines"), "{error}");
}

#[test]
fn the_plan_names_a_new_dict_and_a_read_value_as_managed() {
    let function = Function {
        name: FnName::from("module"),
        params: Vec::new(),
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: vec![
                int("a"),
                boxed("k", "a"),
                int("i"),
                ins(
                    Some("d"),
                    Some(Type::Dynamic),
                    Op::DictNew {
                        keys: vec![v("k")],
                        values: vec![v("k")],
                    },
                ),
                ins(
                    Some("e"),
                    Some(Type::Dynamic),
                    Op::DictGet {
                        dict: v("d"),
                        key: v("k"),
                    },
                ),
                ins(Some("n"), Some(Type::Int), Op::DictLen { dict: v("d") }),
                ins(
                    Some("h"),
                    Some(Type::Bool),
                    Op::DictHas {
                        dict: v("d"),
                        key: v("k"),
                    },
                ),
                ins(
                    None,
                    None,
                    Op::DictSet {
                        dict: v("d"),
                        key: v("k"),
                        value: v("e"),
                    },
                ),
            ],
            term: Terminator::Ret {
                value: None,
                loc: SourceLoc::new(1, 1),
            },
        }],
    };
    let plan = string_plan(&function);
    assert!(plan.managed.contains("d"), "{:?}", plan.managed);
    assert!(plan.managed.contains("e"), "{:?}", plan.managed);
    assert_eq!(plan.managed.len(), 2, "{:?}", plan.managed);
    assert!(plan.concatenations.is_empty());
    assert!(plan.strings.is_empty());
}
