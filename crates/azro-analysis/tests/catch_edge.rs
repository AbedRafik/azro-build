//! The catch target of a guarded call in the control-flow graph of the
//! analysis (AZ-0162): the target is a successor of the block of the call,
//! so the path summary walks it and a call inside a catch block is an
//! obligation like any other.

use azro_analysis::cfg::Cfg;
use azro_analysis::contract::{Clause, Contract, ContractExpr};
use azro_analysis::edition::Edition;
use azro_analysis::verified::{FunctionInput, Profile, VerifiedFile, verify_file};
use azro_analysis::vocabulary::{Limit, Outcome};
use azro_ir::{
    BinaryOp, Block, FnName, Function, Instruction, Label, Op, Param, SourceLoc, Terminator, Type,
    ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::new(name.to_owned())
}

fn at(line: u32) -> SourceLoc {
    SourceLoc::new(line, 1)
}

fn instr(result: Option<&str>, op: Op, line: u32) -> Instruction {
    Instruction {
        result: result.map(v),
        ty: None,
        op,
        loc: at(line),
    }
}

fn call(
    result: &str,
    callee: &str,
    args: Vec<ValueId>,
    catch: Option<&str>,
    line: u32,
) -> Instruction {
    instr(
        Some(result),
        Op::Call {
            callee: FnName::new(callee.to_owned()),
            args,
            catch: catch.map(|name| Label::new(name.to_owned())),
        },
        line,
    )
}

fn block(name: &str, instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::new(name.to_owned()),
        params: Vec::new(),
        instrs,
        term,
    }
}

fn ret(value: Option<&str>, line: u32) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(line),
    }
}

fn function(name: &str, params: Vec<Param>, blocks: Vec<Block>) -> Function {
    Function {
        name: FnName::new(name.to_owned()),
        params,
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

fn int_param(name: &str) -> Param {
    Param {
        name: v(name),
        ty: Type::Int,
    }
}

fn contract(requires: Vec<ContractExpr>) -> Contract {
    Contract {
        requires: requires
            .into_iter()
            .enumerate()
            .map(|(i, expr)| Clause {
                position: at(100 + i as u32),
                expr,
            })
            .collect(),
        ensures: Vec::new(),
    }
}

/// `@inc(x)` requires `x < 100`; `@caller(x)` requires `x < 50`, calls `@inc`
/// under a guard, and its catch block calls `@inc` with `1000`.
fn functions() -> (Function, Function) {
    let inc = function(
        "inc",
        vec![int_param("x")],
        vec![block(
            "entry",
            vec![
                instr(Some("one"), Op::ConstInt(1), 1),
                instr(
                    Some("y"),
                    Op::Binary {
                        op: BinaryOp::IAdd,
                        lhs: v("x"),
                        rhs: v("one"),
                    },
                    2,
                ),
            ],
            ret(Some("y"), 3),
        )],
    );
    let caller = function(
        "caller",
        vec![int_param("x")],
        vec![
            block(
                "entry",
                vec![call("r", "inc", vec![v("x")], Some("c"), 1)],
                ret(Some("r"), 2),
            ),
            block(
                "c",
                vec![
                    instr(Some("e"), Op::ErrTake, 3),
                    instr(Some("bad"), Op::ConstInt(1000), 4),
                    call("r2", "inc", vec![v("bad")], None, 5),
                ],
                ret(Some("r2"), 6),
            ),
            block("err", Vec::new(), Terminator::RetErr),
        ],
    );
    (inc, caller)
}

#[test]
fn the_catch_target_of_a_guarded_call_is_a_successor_of_the_block_of_the_call() {
    let (_, caller) = functions();
    let cfg = Cfg::of(&caller);
    let c = caller
        .blocks
        .iter()
        .position(|b| b.label.as_str() == "c")
        .expect("the catch block");
    assert_eq!(cfg.catch[0], vec![Some(c)]);
    assert_eq!(cfg.catch[c], vec![None, None, None]);
    assert_eq!(cfg.succ[0], vec![c]);
    assert_eq!(cfg.pred[c], vec![0]);
}

/// The call inside the catch block is an obligation. Whether the guarded
/// call raised is a decision outside the fragment, so the path is
/// undetermined: the obligation is UNKNOWN, never PROVEN and never a
/// VIOLATION without a witness.
#[test]
fn a_call_inside_a_catch_block_is_an_obligation_at_its_call() {
    let edition = Edition::default();
    let (inc, caller) = functions();
    let file = VerifiedFile::new(
        vec![
            FunctionInput::new(
                &inc,
                contract(vec![ContractExpr::lt(
                    ContractExpr::param(0),
                    ContractExpr::int(100),
                )]),
            ),
            FunctionInput::new(
                &caller,
                contract(vec![ContractExpr::lt(
                    ContractExpr::param(0),
                    ContractExpr::int(50),
                )]),
            ),
        ],
        &edition,
    )
    .with_profile(Profile::Contracts);
    let verdict = verify_file(&file);
    assert!(!verdict.is_pass(), "{}", verdict.describe());
    let inside: Vec<_> = verdict
        .failed()
        .iter()
        .filter(|f| f.position == Some(at(5)))
        .collect();
    assert_eq!(inside.len(), 1, "{}", verdict.describe());
    assert!(
        matches!(
            inside[0].outcome,
            Outcome::Unknown {
                limit: Limit::Reachability
            }
        ),
        "{}",
        inside[0].outcome.describe()
    );
}
