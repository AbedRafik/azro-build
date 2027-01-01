//! The concatenation of two strings without LLVM (AZ-0099, slice 3): the
//! plan the lowering follows, [`abi::string_plan`], bound on Typed IR built
//! with the fixture builder in the shape the typed frontend gives `+` on two
//! `str` values (each operand boxed to `dynamic`, then `dyn.binop AZOP_ADD`
//! on the two boxes, 4.11). The lowering with LLVM reads the same plan; the
//! tests under the `llvm23-1` feature (`lowering_strings.rs`) read the IR it
//! emits and run the programs.

mod common;

use std::collections::BTreeSet;

use azro_codegen::abi::{self, string_plan};
use azro_ir::{OperatorCode, Type, verify};
use common::{FnBuilder, module};

fn plan_of(function: &azro_ir::Function) -> abi::StringPlan<'_> {
    string_plan(function)
}

/// `? "a" + "b"` at the top level: the shape passes the verifier of the
/// Typed IR, the plan makes the one `dyn.binop Add` a concatenation whose
/// result may carry a handle, and the two exits of the module body (its
/// return and the error edge) release it.
#[test]
fn the_plan_of_a_concatenation_names_its_handle_and_its_exits() {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let c = f.str_concat(&a, &b);
    f.print(&c);
    f.ret(None);
    let function = f.finish();
    let ir = module("plan_concat", vec![function]);
    verify::verify_module(&ir).expect("the shape of the concatenation is valid Typed IR");
    let plan = plan_of(&ir.functions[0]);
    assert_eq!(plan.concatenations, BTreeSet::from(["5"]));
    assert_eq!(plan.managed, BTreeSet::from(["5"]));
    assert_eq!(plan.strings, BTreeSet::from(["3", "4", "5"]));
    assert_eq!(plan.exits, BTreeSet::from(["entry", "err"]));
}

/// A result that concatenates again: three concatenations, three handles,
/// and every exit releases the three of them (the lowering emits one R19 per
/// handle and exit).
#[test]
fn the_plan_counts_every_concatenation_of_a_chain() {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let s = f.str_concat(&a, &b);
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let boxed_b = f.boxed(&b, Type::Dynamic);
    let _t = f.str_add(&s, &boxed_a);
    let _u = f.str_add(&boxed_b, &s);
    f.ret(None);
    let ir = module("plan_chain", vec![f.finish()]);
    verify::verify_module(&ir).expect("valid Typed IR");
    let plan = plan_of(&ir.functions[0]);
    assert_eq!(plan.concatenations.len(), 3);
    assert_eq!(plan.managed.len(), 3);
    assert_eq!(plan.exits, BTreeSet::from(["entry", "err"]));
}

/// What is not a concatenation: a `dyn.binop Add` on an operand that is not a
/// string box, and any other operator on two string boxes. Neither registers
/// a handle.
#[test]
fn the_plan_admits_only_an_addition_of_two_string_boxes() {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let boxed_one = f.boxed(&one, Type::Dynamic);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Add, &boxed_one, &boxed_a);
    f.print(&c);
    f.ret(None);
    let ir = module("plan_other", vec![f.finish()]);
    verify::verify_module(&ir).expect("valid Typed IR");
    let plan = plan_of(&ir.functions[0]);
    assert!(plan.concatenations.is_empty());
    assert!(plan.managed.is_empty());

    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let boxed_b = f.boxed(&b, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Sub, &boxed_a, &boxed_b);
    f.print(&c);
    f.ret(None);
    let ir = module("plan_sub", vec![f.finish()]);
    let plan = plan_of(&ir.functions[0]);
    assert!(plan.concatenations.is_empty());
    assert!(plan.managed.is_empty());
    assert_eq!(plan.strings, BTreeSet::from(["3", "4"]));
}

/// A managed string that crosses a block edge is the block parameter: it may
/// carry a handle, so it cannot leave the function; and a loop header that
/// receives its own parameter back resolves in the fixpoint.
#[test]
fn the_plan_follows_a_managed_string_through_block_parameters() {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let s = f.str_concat(&a, &a);
    f.jump("loop", &[&s]);
    let mut params = f.block("loop", &[("s", Type::Dynamic)]);
    let loop_s = params.pop().expect("one parameter");
    let t = f.str_add(&loop_s, &boxed_a);
    f.print(&t);
    f.jump("loop", &[&t]);
    let ir = module("plan_loop", vec![f.finish()]);
    verify::verify_module(&ir).expect("valid Typed IR");
    let plan = plan_of(&ir.functions[0]);
    assert_eq!(plan.concatenations, BTreeSet::from(["5", "6"]));
    assert!(plan.managed.contains("loop_s"));
    assert!(plan.strings.contains("loop_s"));
}

/// An early return in a branch: that block is an exit like the last one and
/// the error edge, and the branch that did not build the string releases the
/// empty slot of its frame.
#[test]
fn the_plan_names_an_early_return_as_an_exit() {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let s = f.str_concat(&a, &a);
    let cond = f.cbool(true);
    f.br(&cond, ("then", &[]), ("else", &[]));
    f.block("then", &[]);
    f.ret(None);
    f.block("else", &[]);
    f.print(&s);
    f.ret(None);
    let ir = module("plan_early", vec![f.finish()]);
    verify::verify_module(&ir).expect("valid Typed IR");
    let plan = plan_of(&ir.functions[0]);
    assert_eq!(plan.exits, BTreeSet::from(["then", "else", "err"]));
    assert_eq!(plan.concatenations, BTreeSet::from(["4"]));
}

/// The service names and declarations of the plan are the ones the runtime
/// exports and the lowering emits.
#[test]
fn the_string_services_are_the_ones_of_the_abi() {
    assert_eq!(abi::R18_STR_CONCAT, "azro_str_concat");
    assert_eq!(abi::R19_RELEASE_HANDLE, "azro_rt_release_handle");
    assert_eq!(
        abi::R18_DECLARE,
        "declare i32 @azro_str_concat(ptr, ptr, ptr, ptr)"
    );
    assert_eq!(
        abi::R19_DECLARE,
        "declare i32 @azro_rt_release_handle(ptr, i64)"
    );
    assert_eq!(abi::NO_HANDLE, 0);
    assert_eq!(abi::kind_code(azro_ir::Kind::Str), 17);
    assert!(abi::SLICE_SUBSET.contains("the concatenation of two strings with + and +="));
}

/// Rule 9 (AZ-0203, the decision (562)), read without LLVM where the
/// lowering reads it: a module-level slot that every store fills with a
/// string box is a string slot of the module, and the plan of a function
/// that loads it proves the value a string box that may be a built string,
/// which carries no handle for its reader. The module body keeps its rules:
/// the handle of a concatenation it stores into the binding is released
/// right after the store, the binding rooting the value (AZ-0177), so that
/// no exit of the module body releases what a binding holds.
#[test]
fn a_module_level_string_slot_is_proved_and_released_by_nobody() {
    use azro_codegen::release_plan;
    use azro_ir::strings::ModuleStrings;
    use azro_ir::{Instruction, SlotDecl, SlotId, ValueId};
    use std::collections::BTreeMap;

    let at = |result: Option<&str>, ty, op| Instruction {
        result: result.map(|name| ValueId::new(name.to_owned())),
        ty,
        op,
        loc: azro_ir::SourceLoc::new(1, 1),
    };
    // The module body: `s = "a" + "b"` — two literals boxed, concatenated,
    // the concatenation stored into the binding.
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let c = f.str_concat(&a, &b);
    f.ret(None);
    let mut module_body = f.finish();
    module_body.blocks[0].instrs.push(at(
        None,
        None,
        azro_ir::Op::StoreBox {
            slot: SlotId::new("s".to_owned()),
            operand: c,
        },
    ));
    // A reader of the binding.
    let mut reader = azro_ir::Function {
        name: azro_ir::FnName::new("read".to_owned()),
        params: Vec::new(),
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![azro_ir::Block {
            label: azro_ir::Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![at(
                Some("g"),
                Some(Type::Dynamic),
                azro_ir::Op::LoadGlobal {
                    slot: SlotId::new("s".to_owned()),
                },
            )],
            term: azro_ir::Terminator::Ret {
                value: None,
                loc: azro_ir::SourceLoc::new(1, 1),
            },
        }],
    };
    reader.blocks.push(azro_ir::Block {
        label: azro_ir::Label::new("err".to_owned()),
        params: Vec::new(),
        instrs: Vec::new(),
        term: azro_ir::Terminator::RetErr,
    });
    let mut ir = module("slot_string", vec![module_body, reader]);
    ir.slots.push(SlotDecl {
        name: SlotId::new("s".to_owned()),
        comment: None,
    });
    verify::verify_module(&ir).expect("valid Typed IR");
    let plans = ModuleStrings::new(&ir);
    let plan = plans.plan(&ir.functions[1]);
    assert!(
        plan.is_string_box(&ValueId::new("g".to_owned())),
        "{plan:?}"
    );
    assert!(plan.built.contains("g"), "{plan:?}");
    assert!(!plan.managed.contains("g"), "{plan:?}");
    // The analysis of the reader alone proves no load (a pin), and no form
    // hands the loaded box to a release.
    let alone = plan_of(&ir.functions[1]);
    assert!(alone.strings.is_empty(), "{alone:?}");
    assert!(release_plan::store_of_a_loaded_global(&ir.functions[1]).is_none());
    // The module body: the handle of the concatenation is released right
    // after its store into the binding, which roots the value.
    let releases = release_plan::binding_releases(&ir.functions[0]);
    assert_eq!(
        releases,
        BTreeMap::from([("@module/entry/5".to_owned(), vec!["5"])]),
        "{releases:?}"
    );
}
