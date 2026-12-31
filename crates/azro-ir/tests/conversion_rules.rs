//! R5, R1 and V6 on the conversion forms (AZ-0165), `dict.keys`, `type.name`,
//! `str.parse_int` and `str.parse_float`: the operand is a box, the written
//! result type is `dynamic`, and the instruction raises; on a box operand
//! each is admitted, the keys of a dict are a list box that may carry a
//! handle, the name of a kind a string box that may carry one, and the two
//! parses answer a box that carries none; the textual form writes the row.

use azro_ir::verify::verify_module;
use azro_ir::{
    Block, FnName, Function, Instruction, Kind, Module, Op, SourceLoc, Terminator, Type, ValueId,
};

fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(ValueId::from),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// A module whose function `f` holds `instrs` and returns, with an `err`
/// block when `with_err` is set.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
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
    if with_err {
        blocks.push(Block {
            label: azro_ir::Label::new("err".to_owned()),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Module {
        classes: Vec::new(),
        name: "conversion_rules".to_owned(),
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

/// `%n = const.int 7`, `%b = box %n -> dynamic`.
fn boxed_int() -> Vec<Instruction> {
    vec![
        instruction(Some("n"), None, Op::ConstInt(7)),
        instruction(
            Some("b"),
            Some(Type::Dynamic),
            Op::Box {
                operand: ValueId::from("n"),
            },
        ),
    ]
}

fn form(name: &str, operand: &str, ty: Type) -> Instruction {
    let operand = ValueId::from(operand);
    let op = match name {
        "dict.keys" => Op::DictKeys { dict: operand },
        "type.name" => Op::TypeName { operand },
        "str.parse_int" => Op::StrParseInt { operand },
        "str.parse_float" => Op::StrParseFloat { operand },
        other => panic!("no form {other}"),
    };
    instruction(Some("t"), Some(ty), op)
}

const FORMS: [&str; 4] = ["dict.keys", "type.name", "str.parse_int", "str.parse_float"];

/// R5: the operand of every conversion form is a box; the `int` constant
/// alone is refused by name, with the operand and its type.
#[test]
fn a_conversion_form_on_a_scalar_operand_is_refused_by_r5() {
    for form in FORMS {
        let mut instrs = vec![instruction(Some("n"), None, Op::ConstInt(7))];
        instrs.push(self::form(form, "n", Type::Dynamic));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("a scalar operand");
        assert_eq!(error.id, "R5", "{form}");
        assert!(
            error.message.contains(&format!("{form} takes")) && error.message.ends_with("got int"),
            "{}",
            error.message
        );
    }
}

/// R1: the written result type of every conversion form is `dynamic`;
/// another one is refused, whatever the operand is.
#[test]
fn a_conversion_form_with_another_written_result_type_is_refused_by_r1() {
    for form in FORMS {
        let mut instrs = boxed_int();
        instrs.push(self::form(form, "b", Type::Int));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("a written result type int");
        assert_eq!(error.id, "R1", "{form}");
        assert!(error.message.contains(form), "{}", error.message);
    }
}

/// V6: every conversion form raises, so a function that holds one has an
/// `err` block.
#[test]
fn a_conversion_form_without_an_err_block_is_refused_by_v6() {
    for form in FORMS {
        let mut instrs = boxed_int();
        instrs.push(self::form(form, "b", Type::Dynamic));
        let module = module_of(instrs, false);
        let error = verify_module(&module).expect_err("no err block");
        assert_eq!(error.id, "V6", "{form}");
        assert!(error.message.contains("no err block"), "{}", error.message);
    }
}

/// On a box every conversion form is admitted: the keys of a dict are a list
// box that may carry a handle (the string plan), the name of a kind a string
// box that may carry one, the parses answer a box that carries none; the two
// forms of the heap are instructions of the managed heap and the parses are
// not.
#[test]
fn every_conversion_form_on_a_box_is_admitted_with_its_box() {
    for form in FORMS {
        let mut instrs = boxed_int();
        instrs.push(self::form(form, "b", Type::Dynamic));
        let module = module_of(instrs, true);
        assert!(verify_module(&module).is_ok(), "{form}");
        let plan = azro_ir::strings::string_plan(&module.functions[0]);
        let managed =
            azro_ir::managed::is_managed_instruction(&self::form(form, "b", Type::Dynamic));
        let t = ValueId::from("t");
        match form {
            "dict.keys" => {
                assert!(plan.managed.contains("t") && !plan.is_string_box(&t));
                assert!(managed);
                assert_eq!(
                    azro_ir::kinds::produced_kind(&Op::DictKeys {
                        dict: ValueId::from("b")
                    }),
                    Some(Kind::List)
                );
            }
            "type.name" => {
                assert!(plan.is_string_box(&t) && plan.managed.contains("t"));
                assert!(managed);
                assert_eq!(
                    azro_ir::kinds::produced_kind(&Op::TypeName {
                        operand: ValueId::from("b")
                    }),
                    Some(Kind::Str)
                );
            }
            _ => {
                assert!(!plan.managed.contains("t") && !plan.is_string_box(&t));
                assert!(!managed);
            }
        }
    }
}

/// The textual form of the rows.
#[test]
fn the_textual_form_writes_the_conversion_forms() {
    let rows = [
        ("dict.keys", "  %t = dict.keys %b -> dynamic @1:1\n"),
        ("type.name", "  %t = type.name %b -> dynamic @1:1\n"),
        ("str.parse_int", "  %t = str.parse_int %b -> dynamic @1:1\n"),
        (
            "str.parse_float",
            "  %t = str.parse_float %b -> dynamic @1:1\n",
        ),
    ];
    for (form, text) in rows {
        assert_eq!(
            azro_ir::printer::print_instruction(&self::form(form, "b", Type::Dynamic)),
            text
        );
    }
}
