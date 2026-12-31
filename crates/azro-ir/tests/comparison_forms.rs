//! The comparison codes of `dyn.binop` (AZ-0099, slice 4e): the equality, the
//! membership and the identity of two boxes are `dyn.binop` with the codes
//! `AZOP_EQ` to `AZOP_ISNOT`; they print as written, give a `bool` (the row
//! of 4.11 as the slice amends it) and verify in a function with its `err`
//! block. R1 refuses a comparison written with another result type, R5 an
//! operand that is not a box, V6 a function without its `err` block (the row
//! raises: its lowering calls a service of the runtime). A code of arithmetic
//! keeps the box of the row.

use azro_ir::printer::print_instruction;
use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, FnName, Function, Instruction, Label, Module, Op, OperatorCode, SourceLoc, Terminator,
    Type, ValueId,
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

fn boxed(result: &str, operand: &str) -> Instruction {
    ins(
        Some(result),
        Some(Type::Dynamic),
        Op::Box {
            operand: v(operand),
        },
    )
}

fn comparison(result: Option<&str>, ty: Option<Type>, code: OperatorCode) -> Instruction {
    ins(
        result,
        ty,
        Op::DynBinop {
            op: code,
            lhs: v("a"),
            rhs: v("b"),
        },
    )
}

/// A function holding `instrs` in its entry block, with an `err` block when
/// `with_err`.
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
        name: "comparisons".to_owned(),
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

fn setup() -> Vec<Instruction> {
    vec![
        ins(Some("k1"), None, Op::ConstInt(1)),
        boxed("a", "k1"),
        ins(Some("k2"), None, Op::ConstInt(2)),
        boxed("b", "k2"),
    ]
}

fn refused(instrs: Vec<Instruction>) -> VerifierError {
    verify_module(&module_of(instrs, true)).expect_err("the module is refused")
}

const COMPARISONS: [OperatorCode; 10] = [
    OperatorCode::Eq,
    OperatorCode::Ne,
    OperatorCode::Lt,
    OperatorCode::Le,
    OperatorCode::Gt,
    OperatorCode::Ge,
    OperatorCode::In,
    OperatorCode::NotIn,
    OperatorCode::Is,
    OperatorCode::IsNot,
];

#[test]
fn the_ten_comparison_codes_are_named_by_is_comparison() {
    for code in COMPARISONS {
        assert!(code.is_comparison(), "{code}");
    }
    for code in [
        OperatorCode::Add,
        OperatorCode::Sub,
        OperatorCode::Mul,
        OperatorCode::Div,
        OperatorCode::FloorDiv,
        OperatorCode::Mod,
        OperatorCode::Pow,
        OperatorCode::BitAnd,
        OperatorCode::BitOr,
        OperatorCode::BitXor,
        OperatorCode::Shl,
        OperatorCode::Shr,
        OperatorCode::Neg,
        OperatorCode::BitNot,
        OperatorCode::Not,
    ] {
        assert!(!code.is_comparison(), "{code}");
    }
    assert_eq!(OperatorCode::In.as_str(), "AZOP_IN");
    assert_eq!(OperatorCode::IsNot.as_str(), "AZOP_ISNOT");
}

#[test]
fn the_comparisons_print_as_written() {
    for (code, text) in [
        (OperatorCode::Eq, "AZOP_EQ"),
        (OperatorCode::Ne, "AZOP_NE"),
        (OperatorCode::In, "AZOP_IN"),
        (OperatorCode::NotIn, "AZOP_NOTIN"),
        (OperatorCode::Is, "AZOP_IS"),
        (OperatorCode::IsNot, "AZOP_ISNOT"),
    ] {
        let line = print_instruction(&comparison(Some("t"), Some(Type::Bool), code));
        assert_eq!(
            line.trim(),
            format!("%t = dyn.binop {text} %a, %b -> bool @1:1")
        );
    }
}

#[test]
fn the_comparisons_verify_as_bools_with_an_err_block() {
    for code in COMPARISONS {
        let mut instrs = setup();
        instrs.push(comparison(Some("t"), Some(Type::Bool), code));
        verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{code}: {report}"));
        // The written type is optional: the row gives `bool`.
        let mut instrs = setup();
        instrs.push(comparison(Some("t"), None, code));
        verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{code}: {report}"));
    }
}

#[test]
fn a_comparison_written_as_a_box_is_refused_by_r1() {
    for code in [OperatorCode::Eq, OperatorCode::In, OperatorCode::Is] {
        let mut instrs = setup();
        instrs.push(comparison(Some("t"), Some(Type::Dynamic), code));
        let error = refused(instrs);
        assert_eq!(error.id, "R1", "{error}");
        assert!(
            error
                .message
                .contains("writes the result type dynamic and its row gives bool"),
            "{error}"
        );
    }
}

#[test]
fn a_comparison_of_an_operand_that_is_not_a_box_is_refused_by_r5() {
    for code in [OperatorCode::Eq, OperatorCode::In, OperatorCode::Is] {
        for (lhs, rhs, named) in [("k1", "b", "operand 1"), ("a", "k2", "operand 2")] {
            let error = refused(vec![
                ins(Some("k1"), None, Op::ConstInt(1)),
                boxed("a", "k1"),
                ins(Some("k2"), None, Op::ConstInt(2)),
                boxed("b", "k2"),
                ins(
                    Some("t"),
                    Some(Type::Bool),
                    Op::DynBinop {
                        op: code,
                        lhs: v(lhs),
                        rhs: v(rhs),
                    },
                ),
            ]);
            assert_eq!(error.id, "R5", "{error}");
            assert!(error.message.contains(named), "{error}");
        }
    }
}

#[test]
fn a_comparison_without_its_err_block_is_refused_by_v6() {
    for code in [OperatorCode::Eq, OperatorCode::In, OperatorCode::Is] {
        let mut instrs = setup();
        instrs.push(comparison(Some("t"), Some(Type::Bool), code));
        let error =
            verify_module(&module_of(instrs, false)).expect_err("the err block is required");
        assert_eq!(error.id, "V6", "{error}");
    }
}

#[test]
fn a_code_of_arithmetic_keeps_the_box_of_the_row() {
    let mut instrs = setup();
    instrs.push(comparison(
        Some("t"),
        Some(Type::Dynamic),
        OperatorCode::Add,
    ));
    verify_module(&module_of(instrs, true)).unwrap_or_else(|report| panic!("{report}"));
    let line = print_instruction(&comparison(
        Some("t"),
        Some(Type::Dynamic),
        OperatorCode::Add,
    ));
    assert_eq!(
        line.trim(),
        "%t = dyn.binop AZOP_ADD %a, %b -> dynamic @1:1"
    );
    // A code of arithmetic written as a `bool` is refused by R1.
    let mut instrs = setup();
    instrs.push(comparison(Some("t"), Some(Type::Bool), OperatorCode::Add));
    let error = refused(instrs);
    assert_eq!(error.id, "R1", "{error}");
    assert!(
        error
            .message
            .contains("writes the result type bool and its row gives dynamic"),
        "{error}"
    );
}
