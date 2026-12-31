//! V14 (AZ-0099, TYPES-19): the managed kind of a box. A collection form
//! refuses an object defined by a `dict.new` or a `list.new` of the other
//! kind; a box whose kind no instruction states is admitted by every form.

use azro_ir::{
    Block, FnName, Function, Instruction, Kind, Module, Op, SourceLoc, Terminator, Type, ValueId,
    verify::verify_module,
};

fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(ValueId::from),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// A module whose function reads `%l`, a `list.new` result, through `read`.
fn module_reading(read: Op) -> Module {
    let entry = Block {
        label: azro_ir::Label::new("entry".to_owned()),
        params: Vec::new(),
        instrs: vec![
            instruction(
                Some("l"),
                Some(Type::Dynamic),
                Op::ListNew {
                    elements: Vec::new(),
                },
            ),
            instruction(Some("k"), None, Op::ConstStr("a".to_owned())),
            instruction(
                Some("kb"),
                Some(Type::Dynamic),
                Op::Box {
                    operand: ValueId::from("k"),
                },
            ),
            instruction(Some("v"), Some(Type::Dynamic), read),
            instruction(
                None,
                None,
                Op::Print {
                    operand: ValueId::from("v"),
                },
            ),
        ],
        term: Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        },
    };
    let err = Block {
        label: azro_ir::Label::new("err".to_owned()),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    };
    Module {
        classes: Vec::new(),
        name: "managed_kinds".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: Some(SourceLoc::new(1, 1)),
            slots: Vec::new(),
            blocks: vec![entry, err],
        }],
    }
}

#[test]
fn a_dict_form_refuses_a_list_new_result() {
    let module = module_reading(Op::DictGet {
        dict: ValueId::from("l"),
        key: ValueId::from("kb"),
    });
    let error = verify_module(&module).expect_err("a dict form on a list box");
    assert_eq!(error.id, "V14");
    assert_eq!(error.name, "managed kind of a box");
    assert_eq!(error.position, "@f/entry/3");
    assert!(
        error
            .message
            .contains("dict.get takes a dict for the dict and got a list box"),
        "{}",
        error.message
    );
}

#[test]
fn a_list_form_refuses_a_dict_new_result() {
    let mut module = module_reading(Op::ListGet {
        list: ValueId::from("d"),
        index: ValueId::from("kb"),
    });
    let entry = &mut module.functions[0].blocks[0];
    entry.instrs[0].op = Op::DictNew {
        keys: Vec::new(),
        values: Vec::new(),
    };
    entry.instrs[0].result = Some(ValueId::from("d"));
    let error = verify_module(&module).expect_err("a list form on a dict box");
    assert_eq!(error.id, "V14");
    assert!(
        error
            .message
            .contains("list.get takes a list for the list and got a dict box"),
        "{}",
        error.message
    );
}

#[test]
fn a_list_form_takes_a_list_new_result_and_a_kindless_box() {
    // The same form on the `list.new` result: admitted.
    let module = module_reading(Op::ListGet {
        list: ValueId::from("l"),
        index: ValueId::from("kb"),
    });
    assert!(verify_module(&module).is_ok());
    // A `kind.test` on a managed kind is a box operation the verifier types
    // alone; the kinds module names the two managed kinds.
    assert!(azro_ir::kinds::is_managed(Kind::List) && azro_ir::kinds::is_managed(Kind::Dict));
    assert_eq!(
        azro_ir::kinds::produced_kind(&Op::DictNew {
            keys: Vec::new(),
            values: Vec::new()
        }),
        Some(Kind::Dict)
    );
    assert_eq!(azro_ir::kinds::produced_kind(&Op::ConstNone), None);
}
