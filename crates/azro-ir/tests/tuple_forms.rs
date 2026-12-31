//! The tuple forms (AZ-0159): `tuple.new` prints as `tuple.new [%a, ...]`,
//! its result is a box of kind `AZVK_TUPLE` that the string plan names
//! managed, V13 takes a box for every element, V14 lets `list.len` and
//! `list.get` read a tuple box and refuses it to the forms that change a
//! list, naming the producer, V6 counts it raising and R1 fixes its result
//! to `dynamic`.

use azro_ir::strings::string_plan;
use azro_ir::{
    Block, FnName, Function, Instruction, Kind, Module, Op, SourceLoc, Terminator, Type, ValueId,
    managed::is_managed_instruction, printer::print_instruction, verify::verify_module,
};

fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(ValueId::from),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

/// The constants and boxes a form reads: `%k` an `int`, `%b` its box.
fn scalars() -> Vec<Instruction> {
    vec![
        instruction(Some("k"), None, Op::ConstInt(0)),
        instruction(Some("b"), Some(Type::Dynamic), Op::Box { operand: v("k") }),
    ]
}

/// A module whose function holds `instrs`, with an `err` block when `err`.
fn module_of(instrs: Vec<Instruction>, err: bool) -> Module {
    let entry = Block {
        label: azro_ir::Label::new("entry".to_owned()),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        },
    };
    let mut blocks = vec![entry];
    if err {
        blocks.push(Block {
            label: azro_ir::Label::new("err".to_owned()),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Module {
        classes: Vec::new(),
        name: "tuple_forms".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: Some(SourceLoc::new(1, 1)),
            slots: Vec::new(),
            blocks,
        }],
    }
}

/// `%t = tuple.new [%b] -> dynamic`.
fn tuple_new() -> Instruction {
    instruction(
        Some("t"),
        Some(Type::Dynamic),
        Op::TupleNew {
            elements: vec![v("b")],
        },
    )
}

#[test]
fn tuple_new_prints_its_textual_form() {
    let text = print_instruction(&instruction(
        Some("r"),
        Some(Type::Dynamic),
        Op::TupleNew {
            elements: vec![v("a"), v("b")],
        },
    ));
    assert_eq!(text, "  %r = tuple.new [%a, %b] -> dynamic @1:1\n");
    assert_eq!(
        print_instruction(&instruction(
            Some("e"),
            Some(Type::Dynamic),
            Op::TupleNew {
                elements: Vec::new()
            }
        )),
        "  %e = tuple.new [] -> dynamic @1:1\n"
    );
}

#[test]
fn the_forms_that_change_a_list_refuse_a_tuple_box_by_the_producer() {
    for (op, name) in [
        (
            Op::ListSet {
                list: v("t"),
                index: v("k"),
                value: v("b"),
            },
            "list.set",
        ),
        (
            Op::ListAppend {
                list: v("t"),
                value: v("b"),
            },
            "list.append",
        ),
        (
            Op::ListMap {
                list: v("t"),
                callback: v("b"),
            },
            "list.map",
        ),
        (
            Op::ListFilter {
                list: v("t"),
                callback: v("b"),
            },
            "list.filter",
        ),
    ] {
        let mut instrs = scalars();
        instrs.push(tuple_new());
        let result = (name == "list.map" || name == "list.filter").then_some("r");
        instrs.push(instruction(result, result.map(|_| Type::Dynamic), op));
        let error = verify_module(&module_of(instrs, true)).expect_err(name);
        assert_eq!(error.id, "V14", "{name}: {error}");
        assert!(
            error.message.contains(&format!(
                "{name} takes a list for the list and got a tuple box: %t is defined by tuple.new"
            )),
            "{name}: {}",
            error.message
        );
    }
}

#[test]
fn list_len_and_list_get_read_a_tuple_box() {
    for op in [
        Op::ListLen { list: v("t") },
        Op::ListGet {
            list: v("t"),
            index: v("k"),
        },
    ] {
        let mut instrs = scalars();
        instrs.push(tuple_new());
        instrs.push(instruction(Some("r"), None, op));
        assert!(
            verify_module(&module_of(instrs, true)).is_ok(),
            "a list form on a tuple box"
        );
    }
    // A tuple box is still refused by a dict form.
    let mut instrs = scalars();
    instrs.push(tuple_new());
    instrs.push(instruction(Some("r"), None, Op::DictLen { dict: v("t") }));
    let error = verify_module(&module_of(instrs, true)).expect_err("a dict form");
    assert_eq!(error.id, "V14");
    assert!(
        error.message.contains(
            "dict.len takes a dict for the dict and got a tuple box: %t is defined by tuple.new"
        ),
        "{}",
        error.message
    );
    assert_eq!(
        azro_ir::kinds::produced_kind(&Op::TupleNew {
            elements: Vec::new()
        }),
        Some(Kind::Tuple)
    );
    assert_eq!(azro_ir::kinds::kind_name(Kind::Tuple), "tuple");
}

#[test]
fn a_scalar_element_of_a_tuple_new_is_refused_by_v13() {
    let mut instrs = scalars();
    instrs.push(instruction(
        Some("t"),
        Some(Type::Dynamic),
        Op::TupleNew {
            elements: vec![v("k")],
        },
    ));
    let error = verify_module(&module_of(instrs, true)).expect_err("a scalar element");
    assert_eq!(error.id, "V13", "{error}");
    assert!(
        error
            .message
            .contains("tuple.new takes a box for element 1 and got int"),
        "{}",
        error.message
    );
}

#[test]
fn a_tuple_new_needs_an_error_block_and_writes_a_dynamic_result() {
    let mut instrs = scalars();
    instrs.push(tuple_new());
    let error = verify_module(&module_of(instrs, false)).expect_err("no err block");
    assert_eq!(error.id, "V6", "{error}");
    let mut instrs = scalars();
    instrs.push(instruction(
        Some("t"),
        Some(Type::Int),
        Op::TupleNew {
            elements: Vec::new(),
        },
    ));
    let error = verify_module(&module_of(instrs, true)).expect_err("an int result");
    assert_eq!(error.id, "R1", "{error}");
}

#[test]
fn a_tuple_new_is_managed_and_its_result_may_carry_a_handle() {
    let created = tuple_new();
    assert!(is_managed_instruction(&created));
    let mut instrs = scalars();
    instrs.push(created);
    let module = module_of(instrs, true);
    let plan = string_plan(&module.functions[0]);
    assert!(plan.managed.contains("t"));
    assert!(!plan.strings.contains("t"));
}
