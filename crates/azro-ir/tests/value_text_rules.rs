//! R5, R1 and V6 on `value.text` (AZ-0161): the operand is a box, the
//! written result type is `dynamic`, and the instruction raises; a box
//! operand is admitted and its result is a string box that may carry a
//! handle; the textual form writes the row.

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
        name: "value_text_rules".to_owned(),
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

fn value_text(operand: &str, ty: Type) -> Instruction {
    instruction(
        Some("t"),
        Some(ty),
        Op::ValueText {
            operand: ValueId::from(operand),
        },
    )
}

/// R5: the operand of `value.text` is a box; the `int` constant alone is
/// refused by name, with the operand and its type.
#[test]
fn a_value_text_on_a_scalar_operand_is_refused_by_r5() {
    let mut instrs = vec![instruction(Some("n"), None, Op::ConstInt(7))];
    instrs.push(value_text("n", Type::Dynamic));
    let module = module_of(instrs, true);
    let error = verify_module(&module).expect_err("a scalar operand");
    assert_eq!(error.id, "R5");
    assert!(
        error.message.contains("value.text takes") && error.message.ends_with("got int"),
        "{}",
        error.message
    );
}

/// R1: the written result type of `value.text` is `dynamic`; another one is
/// refused, whatever the operand is.
#[test]
fn a_value_text_with_another_written_result_type_is_refused_by_r1() {
    let mut instrs = boxed_int();
    instrs.push(value_text("b", Type::Int));
    let module = module_of(instrs, true);
    let error = verify_module(&module).expect_err("a written result type int");
    assert_eq!(error.id, "R1");
    assert!(error.message.contains("value.text"), "{}", error.message);
}

/// V6: `value.text` raises, so a function that holds it has an `err` block.
#[test]
fn a_value_text_without_an_err_block_is_refused_by_v6() {
    let mut instrs = boxed_int();
    instrs.push(value_text("b", Type::Dynamic));
    let module = module_of(instrs, false);
    let error = verify_module(&module).expect_err("no err block");
    assert_eq!(error.id, "V6");
    assert!(error.message.contains("no err block"), "{}", error.message);
}

/// A `value.text` on a box is admitted: its result is a `dynamic` value of
/// kind `AZVK_STR`, a string box that may carry a handle for the string plan.
#[test]
fn a_value_text_on_a_box_is_admitted_and_its_result_is_a_string_box() {
    let mut instrs = boxed_int();
    instrs.push(value_text("b", Type::Dynamic));
    let module = module_of(instrs, true);
    assert!(verify_module(&module).is_ok());
    let function = &module.functions[0];
    let plan = azro_ir::strings::string_plan(function);
    assert!(plan.is_string_box(&ValueId::from("t")));
    assert!(plan.managed.contains("t"));
    assert!(!plan.concatenations.contains("t"));
    assert_eq!(
        azro_ir::kinds::produced_kind(&Op::ValueText {
            operand: ValueId::from("b")
        }),
        Some(Kind::Str)
    );
}

/// The textual form of the row (TYPED_IR.md 4.18).
#[test]
fn the_textual_form_writes_value_text() {
    let text = azro_ir::printer::print_instruction(&value_text("b", Type::Dynamic));
    assert_eq!(text, "  %t = value.text %b -> dynamic @1:1\n");
}
