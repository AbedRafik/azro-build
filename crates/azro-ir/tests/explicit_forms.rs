//! The forms of the explicit domain in the Typed IR (AZ-0145, slice 1;
//! `EXPLICIT_DOMAIN_WIRING_PLAN.md`, section 1.4): the two types `own<T, A>`
//! and `ref<T>`, the four instructions that read and define them, their
//! printing and the two rules the verifier adds, V11 (the structural rule of
//! each form) and V12 (a value of the domain reaches no box, no call, no
//! function boundary and no `ret`). The text of the forms is fixed here: the
//! crate prints and parses no text, so the tests build the structures and
//! compare what the printer writes.

use azro_ir::printer::{print_function, print_instruction};
use azro_ir::verify::verify_module;
use azro_ir::{
    BLOCK_ALIGN, Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn at() -> SourceLoc {
    SourceLoc::new(3, 5)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(),
    }
}

fn own(element: Type) -> Type {
    Type::Own {
        element: Box::new(element),
        align: BLOCK_ALIGN,
    }
}

fn r#ref(element: Type) -> Type {
    Type::Ref {
        element: Box::new(element),
    }
}

fn err_block() -> Block {
    Block {
        label: Label::from("err"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    }
}

/// `fn @f() -> none`: `instrs` in the entry block, `ret`, and an `err` block
/// when `with_err`.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: at(),
        },
    }];
    if with_err {
        blocks.push(err_block());
    }
    Module {
        classes: Vec::new(),
        name: "explicit".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::from("f"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }],
    }
}

/// The first program, `probe`, as the translation builds it: one allocation,
/// one borrow, two reads, and the function ends without a release (the
/// release is a side table the lowering reads, not an instruction).
fn probe() -> Module {
    module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(21)),
            ins(
                Some("o"),
                Some(own(Type::Int)),
                Op::MemBlockAlloc {
                    value: v("k"),
                    align: BLOCK_ALIGN,
                },
            ),
            ins(
                Some("r"),
                Some(r#ref(Type::Int)),
                Op::MemBlockBorrow { owner: v("o") },
            ),
            ins(
                Some("d"),
                Some(Type::Int),
                Op::MemBlockRead { pointer: v("o") },
            ),
            ins(
                Some("t"),
                Some(Type::Int),
                Op::MemBlockRead { pointer: v("r") },
            ),
            ins(
                Some("s"),
                None,
                Op::Binary {
                    op: azro_ir::BinaryOp::IAdd,
                    lhs: v("d"),
                    rhs: v("t"),
                },
            ),
        ],
        true,
    )
}

fn line(instruction: &Instruction) -> String {
    print_instruction(instruction)
        .trim()
        .strip_suffix(" @3:5")
        .expect("the location ends the line")
        .to_owned()
}

#[test]
fn the_five_forms_print_as_the_plan_writes_them() {
    let ir = probe();
    let text = print_function(&ir.functions[0]);
    for expected in [
        "%k = const.int 21",
        "%o = mem.block.alloc %k, align 8 -> own<int, 8>",
        "%r = mem.block.borrow %o -> ref<int>",
        "%d = mem.block.read %o -> int",
        "%t = mem.block.read %r -> int",
    ] {
        assert!(text.contains(expected), "{expected:?} is not in\n{text}");
        assert!(!text.contains("mem.block.release"), "{text}");
    }
    let release = ins(None, None, Op::MemBlockRelease { owner: v("o") });
    assert_eq!(line(&release), "mem.block.release %o");
    assert_eq!(
        own(Type::Float).to_string(),
        "own<float, 16>".replace("16", "8")
    );
    assert_eq!(
        Type::Own {
            element: Box::new(Type::Float),
            align: 16
        }
        .to_string(),
        "own<float, 16>"
    );
    assert_eq!(r#ref(Type::Float).to_string(), "ref<float>");
    verify_module(&ir).expect("probe is valid Typed IR");
}

#[test]
fn the_explicit_release_is_an_instruction_without_a_result() {
    let mut ir = probe();
    ir.functions[0].blocks[0]
        .instrs
        .push(ins(None, None, Op::MemBlockRelease { owner: v("o") }));
    verify_module(&ir).expect("the explicit release is valid");
}

/// A value of the domain reaches no box, no slot, no dynamic operation and
/// no `print` (V12).
#[test]
fn an_owner_or_a_reference_reaches_no_box() {
    let owner = (
        Some("o"),
        Some(own(Type::Int)),
        Op::MemBlockAlloc {
            value: v("k"),
            align: BLOCK_ALIGN,
        },
    );
    for (op, ty, what) in [
        (Op::Box { operand: v("o") }, Some(Type::Dynamic), "box"),
        (
            Op::StoreBox {
                slot: azro_ir::SlotId::from("s"),
                operand: v("o"),
            },
            None,
            "store.box",
        ),
        (
            Op::KindTest {
                operand: v("o"),
                kind: azro_ir::Kind::Int,
            },
            None,
            "kind.test",
        ),
        (Op::Truthy { operand: v("o") }, None, "truthy"),
        (Op::DynTruthy { operand: v("o") }, None, "dyn.truthy"),
        (Op::Print { operand: v("o") }, None, "print"),
        (
            Op::Unary {
                op: azro_ir::UnaryOp::INeg,
                operand: v("o"),
            },
            None,
            "ineg",
        ),
    ] {
        let ir = module_of(
            vec![
                ins(Some("k"), None, Op::ConstInt(21)),
                ins(owner.0, owner.1.clone(), owner.2.clone()),
                ins(
                    if matches!(op, Op::Print { .. } | Op::StoreBox { .. }) {
                        None
                    } else {
                        Some("x")
                    },
                    ty,
                    op,
                ),
            ],
            true,
        );
        let error = verify_module(&ir).expect_err(what);
        // The rules of the slice 0 refuse the box first (V2, R5); a rule of
        // the slice 1 would refuse it too. The message names the value.
        assert!(error.message.contains("own<int, 8>"), "{what}: {error}");
    }
    // A reference as well.
    let ir = module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(21)),
            ins(owner.0, owner.1.clone(), owner.2.clone()),
            ins(
                Some("r"),
                Some(r#ref(Type::Int)),
                Op::MemBlockBorrow { owner: v("o") },
            ),
            ins(Some("x"), Some(Type::Dynamic), Op::Box { operand: v("r") }),
        ],
        true,
    );
    let error = verify_module(&ir).expect_err("a reference is never boxed");
    assert!(error.message.contains("ref<int>"), "{error}");
}

/// An owner as an argument of a call, as a parameter or as a result of a
/// function, and as a returned value: refused (V12).
#[test]
fn an_owner_crosses_no_function_boundary() {
    let mut ir = module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(21)),
            ins(
                Some("o"),
                Some(own(Type::Int)),
                Op::MemBlockAlloc {
                    value: v("k"),
                    align: BLOCK_ALIGN,
                },
            ),
            ins(
                Some("x"),
                Some(Type::None),
                Op::Call {
                    callee: FnName::from("g"),
                    args: vec![v("o")],
                    catch: None,
                },
            ),
        ],
        true,
    );
    let callee = Function {
        name: FnName::from("g"),
        params: vec![Param {
            name: v("p"),
            ty: Type::Dynamic,
        }],
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::Ret {
                value: None,
                loc: at(),
            },
        }],
    };
    ir.functions.push(callee);
    let error = verify_module(&ir).expect_err("an owner is no argument");
    assert_eq!(error.id, "V12");
    assert!(error.message.contains("call"), "{error}");

    // A parameter of the explicit domain.
    let mut ir = module_of(Vec::new(), false);
    ir.functions[0].params.push(Param {
        name: v("p"),
        ty: own(Type::Int),
    });
    let error = verify_module(&ir).expect_err("an owner is no parameter");
    assert_eq!(error.id, "V12");
    assert!(error.message.contains("parameter"), "{error}");

    // A result of the explicit domain.
    let mut ir = module_of(Vec::new(), false);
    ir.functions[0].result = r#ref(Type::Int);
    // V7 refuses the `ret` without a value before V12 reads the result type.
    let error = verify_module(&ir).expect_err("a reference is no result");
    assert!(error.message.contains("ref<int>"), "{error}");

    // A returned owner, in a function whose result is a box: the
    // compatibility of T3 would admit it.
    let mut ir = probe();
    ir.functions[0].result = Type::Dynamic;
    ir.functions[0].blocks[0].term = Terminator::Ret {
        value: Some(v("o")),
        loc: at(),
    };
    let error = verify_module(&ir).expect_err("an owner is never returned");
    assert_eq!(error.id, "V12");
    assert!(error.message.contains("ret returns own<int, 8>"), "{error}");
}

/// An edge argument of the domain goes to a block parameter of the same
/// type, never to one typed `dynamic`; an owner or a reference is never a
/// member of a union.
#[test]
fn an_explicit_value_crosses_an_edge_to_a_parameter_of_its_type_alone() {
    let mut ir = probe();
    ir.functions[0].blocks[0].term = Terminator::Jump {
        target: Label::from("join"),
        args: vec![v("r")],
        loc: at(),
    };
    ir.functions[0].blocks.push(Block {
        label: Label::from("join"),
        params: vec![Param {
            name: v("r2"),
            ty: Type::Dynamic,
        }],
        instrs: Vec::new(),
        term: Terminator::Ret {
            value: None,
            loc: at(),
        },
    });
    let error = verify_module(&ir).expect_err("a reference is never a box parameter");
    assert_eq!(error.id, "V12");
    assert!(error.message.contains("jump passes ref<int>"), "{error}");
    ir.functions[0].blocks[2].params[0].ty = r#ref(Type::Int);
    verify_module(&ir).expect("the same type on the edge is admitted");

    let ir = module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(1)),
            ins(
                Some("u"),
                Some(Type::Union(vec![Type::Int, own(Type::Int)])),
                Op::Box { operand: v("k") },
            ),
        ],
        true,
    );
    let error = verify_module(&ir).expect_err("an owner is never a union member");
    assert_eq!(error.id, "R2");
    assert!(error.message.contains("never boxed"), "{error}");
}

/// V11: the operand and result types of each form, a constant alignment that
/// is a power of two of at least 8, and an element type without a release.
#[test]
fn the_forms_follow_their_structural_rule() {
    let k = ins(Some("k"), None, Op::ConstInt(21));
    let alloc = |ty: Option<Type>, align: u32| {
        ins(
            Some("o"),
            ty,
            Op::MemBlockAlloc {
                value: v("k"),
                align,
            },
        )
    };

    // The alignment: not a power of two, or below 8.
    for align in [12u32, 4] {
        let ir = module_of(vec![k.clone(), alloc(Some(own(Type::Int)), align)], true);
        let error = verify_module(&ir).expect_err("the alignment is refused");
        assert_eq!(error.id, "V11", "{error}");
        assert!(error.message.contains("not a power of two"), "{error}");
    }
    // The written type gives another alignment than the instruction.
    let ir = module_of(
        vec![
            k.clone(),
            ins(
                Some("o"),
                Some(Type::Own {
                    element: Box::new(Type::Int),
                    align: 16,
                }),
                Op::MemBlockAlloc {
                    value: v("k"),
                    align: BLOCK_ALIGN,
                },
            ),
        ],
        true,
    );
    let error = verify_module(&ir).expect_err("two alignments");
    assert_eq!(error.id, "V11");
    assert!(error.message.contains("aligns to 8"), "{error}");

    // An element type with a release at any depth: another owner.
    let ir = module_of(
        vec![k.clone(), alloc(Some(own(own(Type::Int))), BLOCK_ALIGN)],
        true,
    );
    let error = verify_module(&ir).expect_err("an owner of an owner");
    assert_eq!(error.id, "V11");
    assert!(error.message.contains("release at any depth"), "{error}");

    // A `str` block: not a scalar of 8 bytes.
    let ir = module_of(
        vec![k.clone(), alloc(Some(own(Type::Str)), BLOCK_ALIGN)],
        true,
    );
    let error = verify_module(&ir).expect_err("a str block");
    assert_eq!(error.id, "V11");

    // The operand is not of the element type.
    let ir = module_of(
        vec![k.clone(), alloc(Some(own(Type::Float)), BLOCK_ALIGN)],
        true,
    );
    let error = verify_module(&ir).expect_err("an int into a float block");
    assert_eq!(error.id, "V11");
    assert!(
        error
            .message
            .contains("needs float for operand 1 and got int"),
        "{error}"
    );

    // A borrow of a reference, a read through an int, a release of a reference.
    let owner = alloc(Some(own(Type::Int)), BLOCK_ALIGN);
    let first = ins(
        Some("r1"),
        Some(r#ref(Type::Int)),
        Op::MemBlockBorrow { owner: v("o") },
    );
    let borrow = ins(
        Some("r2"),
        Some(r#ref(Type::Int)),
        Op::MemBlockBorrow { owner: v("r1") },
    );
    let ir = module_of(vec![k.clone(), owner.clone(), first, borrow], true);
    let error = verify_module(&ir).expect_err("a borrow of a reference");
    assert_eq!(error.id, "V11");
    assert!(
        error.message.contains("needs own<int, A> for operand 1"),
        "{error}"
    );
    let ir = module_of(
        vec![
            k.clone(),
            ins(
                Some("x"),
                Some(Type::Int),
                Op::MemBlockRead { pointer: v("k") },
            ),
        ],
        // A read raises nothing: no `err` block (R6).
        false,
    );
    let error = verify_module(&ir).expect_err("a read through an int");
    assert_eq!(error.id, "V11");
    let ir = module_of(
        vec![
            k.clone(),
            owner.clone(),
            ins(
                Some("r"),
                Some(r#ref(Type::Int)),
                Op::MemBlockBorrow { owner: v("o") },
            ),
            ins(None, None, Op::MemBlockRelease { owner: v("r") }),
        ],
        true,
    );
    let error = verify_module(&ir).expect_err("a release of a reference");
    assert_eq!(error.id, "V11");
    assert!(error.message.contains("needs an own<T, A>"), "{error}");
}

/// A form whose result type is not written is refused by R1, as `box` and
/// `call` are; the allocation raises, so a function without an `err` block
/// is refused by V6.
#[test]
fn the_result_type_is_written_and_the_allocation_raises() {
    let ir = module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(21)),
            ins(
                Some("o"),
                None,
                Op::MemBlockAlloc {
                    value: v("k"),
                    align: BLOCK_ALIGN,
                },
            ),
        ],
        true,
    );
    let error = verify_module(&ir).expect_err("no result type");
    assert_eq!(error.id, "R1");
    assert!(error.message.contains("requires one after ->"), "{error}");

    let ir = module_of(
        vec![
            ins(Some("k"), None, Op::ConstInt(21)),
            ins(
                Some("o"),
                Some(own(Type::Int)),
                Op::MemBlockAlloc {
                    value: v("k"),
                    align: BLOCK_ALIGN,
                },
            ),
        ],
        false,
    );
    let error = verify_module(&ir).expect_err("no err block");
    assert_eq!(error.id, "V6");
    assert!(error.message.contains("mem.block.alloc"), "{error}");
}

/// The error code of an exhausted host memory is the code of the ABI row 15.
#[test]
fn the_out_of_memory_code_is_fifteen() {
    assert_eq!(
        azro_ir::ErrorCode::OutOfMemory.as_str(),
        "AZ_ERR_OUT_OF_MEMORY"
    );
    assert_eq!(BLOCK_ALIGN, 8);
    assert_eq!(azro_ir::ALLOCATOR_GLOBAL, 0);
}

#[test]
fn a_value_of_another_type_is_not_explicit() {
    assert!(own(Type::Int).is_explicit());
    assert!(r#ref(Type::Int).is_explicit());
    assert!(!Type::Int.is_explicit());
    assert!(!Type::Dynamic.is_explicit());
    assert_eq!(own(Type::Float).element(), Some(&Type::Float));
    assert_eq!(Type::Int.element(), None);
}
