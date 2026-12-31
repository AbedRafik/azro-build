//! The arms of the error text of the Typed IR (AZ-0157) that no other test
//! of the verifier binds (AZ-0162): a guarded call is not a raising
//! instruction, a catch target that names no block, one that starts with
//! `err.code` alone, and a `raise.err` whose text is not a box.

use azro_ir::verify::verify_module;
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, SourceLoc, Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn at(line: u32, column: u32) -> SourceLoc {
    SourceLoc::new(line, column)
}

fn ins(result: Option<&str>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty: None,
        op,
        loc: at(1, 1),
    }
}

fn ci(name: &str, n: i64) -> Instruction {
    ins(Some(name), Op::ConstInt(n))
}

/// A call of `@g` whose catch target is `catch`.
fn guarded(catch: &str) -> Instruction {
    let mut call = ins(
        Some("r"),
        Op::Call {
            callee: FnName::from("g"),
            args: vec![],
            catch: Some(Label::from(catch)),
        },
    );
    call.ty = Some(Type::None);
    call
}

fn ret() -> Terminator {
    Terminator::Ret {
        value: None,
        loc: at(1, 1),
    }
}

fn block(label: &str, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::from(label),
        params: vec![],
        instrs,
        term,
    }
}

fn function(name: &str, blocks: Vec<Block>) -> Function {
    Function {
        name: FnName::from(name),
        params: vec![],
        result: Type::None,
        loc: None,
        slots: vec![],
        blocks,
    }
}

/// `@g` and `@f`, whose entry makes the guarded call to `@g`.
fn module(catch: Vec<Instruction>) -> Module {
    Module {
        classes: vec![],
        name: "error_text_rules".to_owned(),
        slots: vec![],
        functions: vec![
            function("g", vec![block("entry", vec![], ret())]),
            function(
                "f",
                vec![
                    block("entry", vec![guarded("c")], ret()),
                    block("c", catch, ret()),
                ],
            ),
        ],
    }
}

fn take() -> Instruction {
    ins(Some("e"), Op::ErrTake)
}

/// A guarded call raises nothing itself: without an `err` block the verifier
/// names the `err.take` of the catch block as the raising instruction, at
/// its own position.
#[test]
fn a_guarded_call_is_not_a_raising_instruction() {
    let error =
        verify_module(&module(vec![take()])).expect_err("the take raises and @f has no err block");
    assert_eq!((error.id, error.name), ("V6", "error block"));
    assert_eq!(error.position, "@f/c/0");
    assert_eq!(
        error.message,
        "@f has a raising instruction, err.take and no err block"
    );
}

#[test]
fn a_catch_target_that_is_no_block_is_refused_by_v5() {
    let mut module = module(vec![take()]);
    let Function { blocks, .. } = &mut module.functions[1];
    blocks[0].instrs = vec![guarded("nowhere")];
    let error = verify_module(&module).expect_err("the catch target names no block");
    assert_eq!((error.id, error.name), ("V5", "valid control flow"));
    assert_eq!(error.position, "@f/entry/0");
    assert_eq!(
        error.message,
        "the catch target nowhere of the call is not a block of @f"
    );
}

/// `err.code` is allowed before the take of a catch target; alone it leaves
/// the error pending.
#[test]
fn a_catch_target_that_starts_with_err_code_alone_is_refused_by_v6() {
    let module = module(vec![ins(Some("k"), Op::ErrCode), ci("a", 1)]);
    let error = verify_module(&module).expect_err("the catch target never takes the error");
    assert_eq!((error.id, error.name), ("V6", "error block"));
    assert_eq!(error.position, "@f/entry/0");
    assert_eq!(
        error.message,
        "the catch target c of the call in @f must start with err.take, optionally preceded by err.code"
    );
}

/// The text of `raise.err` is a box: an `int` is refused by R5, at the
/// terminator.
#[test]
fn a_raise_err_whose_text_is_not_a_box_is_refused_by_r5() {
    let raised = function(
        "f",
        vec![
            block(
                "entry",
                vec![ci("c", 1), ci("e", 2)],
                Terminator::RaiseErr {
                    code: v("c"),
                    text: v("e"),
                    loc: at(1, 1),
                },
            ),
            block("err", vec![], Terminator::RetErr),
        ],
    );
    let module = Module {
        classes: vec![],
        name: "raise_err_text".to_owned(),
        slots: vec![],
        functions: vec![raised],
    };
    let error = verify_module(&module).expect_err("the text of the raise is an int");
    assert_eq!((error.id, error.name), ("R5", "operand kinds"));
    assert_eq!(error.position, "@f/entry/2");
    assert!(
        error.message.contains("for the text and got int"),
        "{}",
        error.message
    );
}
