//! The lowering refuses `ret_err` and `raise` outside the block of error
//! handling of a `mem explicit` function (AZ-0145; the item 3 of the brief of
//! BACKEND-70; V2 of the review VERIFY-57). The ladder of that block is built
//! from the error edges the translation records, and the translation emits
//! `ret_err` in the block of error handling alone and `raise` nowhere
//! (`explicit_division_edges.rs` of `azro-verify-pipeline` binds it on
//! translated programs). A translated program never meets the refusal; an
//! emitter that produced one of the two terminators elsewhere would reach the
//! ladder with a state the tables never considered, and an owner would be
//! released twice or never. Before the refusal, the lowering made the error
//! return there without releasing anything: the same leak as the division by
//! zero.
//!
//! The modules are built by hand with the structures of the Typed IR: no
//! translated program has the shape under test. Without LLVM, each module
//! passes the verifier of the Typed IR and its publication builds a plan;
//! with the `llvm23-1` feature, the lowering refuses the two terminators by
//! name at their point and admits the `ret_err` of the block of error
//! handling, the same module without the tables, and an explicit function
//! whose raising instruction enters that block.

use azro_codegen::release_plan;
use azro_ir::verify::verify_module;
use azro_ir::{
    Block, ErrorCode, FnName, Function, Instruction, Module as IrModule, Op, SourceLoc, Terminator,
    Type, ValueId,
};
use azro_ownership::{Analysis, Position};
use azro_verify_pipeline::{ExplicitFunction, IrPoint};

/// The two terminators that raise, as the printer of the IR writes them.
const TERMINATORS: [&str; 2] = ["ret_err", "raise"];

/// The location of the hand-built instructions and terminators.
fn loc() -> SourceLoc {
    SourceLoc::new(2, 5)
}

/// `fn @f() -> none` whose block `entry` ends with `term`, with the one
/// instruction `print` before it when `printing`: a raising instruction,
/// which gives the function its `err` block (V6) with `ret_err` when
/// `error_block`.
fn function(term: Terminator, printing: bool, error_block: bool) -> Function {
    let mut instrs = Vec::new();
    if printing {
        let one = ValueId::new("1".to_owned());
        instrs.push(Instruction {
            result: Some(one.clone()),
            ty: Some(Type::Int),
            op: Op::ConstInt(1),
            loc: loc(),
        });
        let boxed = ValueId::new("2".to_owned());
        instrs.push(Instruction {
            result: Some(boxed.clone()),
            ty: Some(Type::Dynamic),
            op: Op::Box { operand: one },
            loc: loc(),
        });
        instrs.push(Instruction {
            result: None,
            ty: None,
            op: Op::Print { operand: boxed },
            loc: loc(),
        });
    }
    let mut blocks = vec![Block {
        label: azro_ir::Label::new("entry".to_owned()),
        params: Vec::new(),
        instrs,
        term,
    }];
    if error_block {
        blocks.push(Block {
            label: azro_ir::Label::new("err".to_owned()),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Function {
        name: FnName::new("f".to_owned()),
        params: Vec::new(),
        result: Type::None,
        loc: Some(SourceLoc::new(1, 1)),
        slots: Vec::new(),
        blocks,
    }
}

/// The function whose block `entry` ends with the terminator `which`
/// (`ret_err` or `raise`): `ret_err` needs no `err` block, `raise` does.
fn raising(which: &str) -> Function {
    match which {
        "ret_err" => function(Terminator::RetErr, false, false),
        "raise" => function(
            Terminator::Raise {
                code: ErrorCode::DivByZero,
                loc: loc(),
            },
            false,
            true,
        ),
        other => panic!("no terminator {other:?}"),
    }
}

/// The function of the control: a `print` in `entry`, whose failure enters
/// the block of error handling, which ends with `ret_err`.
fn control() -> Function {
    function(
        Terminator::Ret {
            value: None,
            loc: loc(),
        },
        true,
        true,
    )
}

/// A module of `functions`, without slots.
fn module(functions: Vec<Function>) -> IrModule {
    IrModule {
        classes: Vec::new(),
        name: "hand".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The publication of `function` in the ownership tables, as the analysis
/// publishes a body that declares no owner: no site, no cleanup and no flag;
/// the end of the function is the entry of the terminator of its block.
fn publication(function: &Function) -> ExplicitFunction {
    ExplicitFunction {
        name: function.name.as_str().to_owned(),
        analysis: Analysis::default(),
        statements: Vec::new(),
        end: IrPoint {
            block: "entry".to_owned(),
            index: function.blocks[0].instrs.len(),
        },
        end_position: Position::new(3, 1),
        owners: Vec::new(),
    }
}

/// The fixtures are well formed without LLVM: each function passes the
/// verifier of the Typed IR, and its publication builds a plan that places no
/// release.
#[test]
fn the_hand_built_modules_pass_the_verifier_and_build_a_plan() {
    for which in TERMINATORS {
        let f = raising(which);
        assert_eq!(
            f.blocks[0].instrs.len(),
            0,
            "{which}: the block `entry` holds no instruction"
        );
        assert!(
            azro_ir::printer::print_terminator(&f.blocks[0].term).contains(which),
            "{which}: the printer writes the name of the terminator"
        );
        verify_module(&module(vec![f.clone()]))
            .unwrap_or_else(|report| panic!("{which}: the verifier refuses: {report}"));
        let plan = release_plan::plan(&f, &publication(&f))
            .unwrap_or_else(|error| panic!("{which}: no plan: {error}"));
        assert!(plan.is_empty(), "{which}: the plan places no release");
    }
    let f = control();
    verify_module(&module(vec![f.clone()]))
        .unwrap_or_else(|report| panic!("the verifier refuses the control: {report}"));
    assert!(
        release_plan::plan(&f, &publication(&f))
            .expect("the plan of the control")
            .is_empty()
    );
}

/// Under LLVM 23.1: the lowering refuses the two terminators and admits the
/// controls.
#[cfg(feature = "llvm23-1")]
mod under_llvm {
    use std::collections::BTreeMap;

    use super::*;
    use azro_codegen::LoweringError;
    use azro_codegen::lower::{lower_module, lower_module_with_releases};
    use inkwell::context::Context;

    /// The ownership tables that publish `function` and nothing else.
    fn tables(function: &Function) -> BTreeMap<String, ExplicitFunction> {
        let mut tables = BTreeMap::new();
        tables.insert(function.name.as_str().to_owned(), publication(function));
        tables
    }

    /// `ret_err` and `raise` in the block `entry` of a function the tables
    /// publish as explicit: an unsupported terminator at its point, whose
    /// text names the terminator and whose reason names the rule. The
    /// failures are collected, so that the red of one form does not hide the
    /// verdict on the other.
    #[test]
    fn a_raising_terminator_outside_the_error_block_of_an_explicit_function_is_refused() {
        let failures: Vec<String> = TERMINATORS
            .into_iter()
            .filter_map(|which| {
                checked_refusal(which)
                    .err()
                    .map(|why| format!("{which}: {why}"))
            })
            .collect();
        assert!(
            failures.is_empty(),
            "{} of {} terminators are not refused as expected:\n{}",
            failures.len(),
            TERMINATORS.len(),
            failures.join("\n")
        );
    }

    fn checked_refusal(which: &str) -> Result<(), String> {
        let f = raising(which);
        let context = Context::create();
        let error =
            match lower_module_with_releases(&context, &module(vec![f.clone()]), &tables(&f)) {
                Err(error) => error,
                Ok(module) => {
                    let text = module.print_to_string();
                    return Err(format!(
                        "the lowering admits {which} outside the block of error handling of a \
                     published explicit function:\n{}",
                        text.to_string_lossy()
                    ));
                }
            };
        let LoweringError::Unsupported {
            position,
            instruction,
            reason,
        } = &error
        else {
            return Err(format!("not an unsupported terminator: {error:?}"));
        };
        let expected = "@f/entry/0";
        if position != expected {
            return Err(format!("the position is {position:?}, not {expected:?}"));
        }
        if !instruction.contains(which) {
            return Err(format!(
                "the instruction {instruction:?} does not name {which:?}"
            ));
        }
        if !reason.contains("block of error handling alone") {
            return Err(format!("the reason {reason:?} does not name the rule"));
        }
        Ok(())
    }

    /// The refusal is that of the explicit domain alone: the same functions
    /// lower without the tables, and an explicit function whose raising
    /// instruction enters the block of error handling lowers with its
    /// publication, `ret_err` in that block included.
    #[test]
    fn the_terminators_of_an_ordinary_function_and_the_error_block_are_admitted() {
        for which in TERMINATORS {
            let context = Context::create();
            let f = raising(which);
            lower_module(&context, &module(vec![f]))
                .unwrap_or_else(|error| panic!("{which}: an ordinary function lowers: {error}"));
        }
        let context = Context::create();
        let f = control();
        let lowered = lower_module_with_releases(&context, &module(vec![f.clone()]), &tables(&f))
            .unwrap_or_else(|error| panic!("the control lowers with its publication: {error}"));
        // The failure of the print enters the block of error handling, which
        // ends with the error return.
        let text = lowered.print_to_string();
        let text = text.to_string_lossy();
        assert!(text.contains("br i1"), "{text}");
        assert!(text.contains("label %b_err"), "{text}");
        assert!(text.contains("\nb_err:"), "{text}");
        assert!(text.contains("ret void"), "{text}");
    }
}
