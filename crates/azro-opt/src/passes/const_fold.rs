//! The first transaction of the Verified Optimization Layer: exact constant
//! folding on the Typed IR (card AZ-0061).
//!
//! The pass folds an integer or boolean operation whose operands are all
//! constants of the same function into one constant instruction. The fold is
//! exact: the integer operations are computed modulo 2^64, as TYPED_IR 4.5
//! defines them, and nothing that can raise is folded (no shift, no
//! division, no modulo, no conversion to float). `ipow` is folded only on
//! its `-> int` row, where the verifier already demands a constant exponent
//! that is not negative (V10); on its `-> union(int, float)` row the result
//! may be a float, and the pass leaves it alone.
//!
//! Every fold is one step of the certificate: the checker replays the steps
//! on the input with its own evaluator and accepts the candidate only when
//! the replay reproduces it byte for byte.

use std::collections::HashMap;

use azro_ir::{BinaryOp, Module, Op, Type, UnaryOp, ValueId};

use crate::checker::CERTIFICATE_VERSION;
use crate::contract::{Context, Limits};
use crate::json::Json;
use crate::passes::{Pass, PassOutput};

/// The pass `azro.const-fold`.
#[derive(Clone, Copy, Debug, Default)]
pub struct ConstFold;

impl ConstFold {
    /// The bytes of the contract of the pass.
    pub const CONTRACT: &'static str = include_str!("../../contracts/const-fold.json");

    /// The pass.
    #[must_use]
    pub const fn new() -> Self {
        Self
    }
}

/// A constant the pass works with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Const {
    /// An integer, its 64 bits.
    Int(i64),
    /// A boolean.
    Bool(bool),
}

type Constants = HashMap<String, Const>;

fn const_of(op: &Op) -> Option<Const> {
    match op {
        Op::ConstInt(number) => Some(Const::Int(*number)),
        Op::ConstBool(boolean) => Some(Const::Bool(*boolean)),
        _ => None,
    }
}

fn int_of(constants: &Constants, id: &ValueId) -> Option<i64> {
    match constants.get(id.as_str()) {
        Some(Const::Int(number)) => Some(*number),
        _ => None,
    }
}

fn bool_of(constants: &Constants, id: &ValueId) -> Option<bool> {
    match constants.get(id.as_str()) {
        Some(Const::Bool(boolean)) => Some(*boolean),
        _ => None,
    }
}

/// `base` to the `exponent`, modulo 2^64, by squaring: exact for every
/// exponent, as the checker computes it.
fn wrapping_pow(mut base: i64, mut exponent: u64) -> i64 {
    let mut result: i64 = 1;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(base);
        }
        base = base.wrapping_mul(base);
        exponent >>= 1;
    }
    result
}

/// The constant an operation evaluates to, or `None` when the operation is
/// outside the subset of the pass or an operand is not a constant.
fn fold(op: &Op, ty: Option<&Type>, constants: &Constants) -> Option<Const> {
    let int_binary = |lhs: &ValueId, rhs: &ValueId, f: fn(i64, i64) -> i64| -> Option<Const> {
        Some(Const::Int(f(
            int_of(constants, lhs)?,
            int_of(constants, rhs)?,
        )))
    };
    let int_compare = |lhs: &ValueId, rhs: &ValueId, f: fn(i64, i64) -> bool| -> Option<Const> {
        Some(Const::Bool(f(
            int_of(constants, lhs)?,
            int_of(constants, rhs)?,
        )))
    };
    let bool_binary = |lhs: &ValueId, rhs: &ValueId, f: fn(bool, bool) -> bool| -> Option<Const> {
        Some(Const::Bool(f(
            bool_of(constants, lhs)?,
            bool_of(constants, rhs)?,
        )))
    };
    Some(match op {
        Op::Unary {
            op: UnaryOp::INeg,
            operand,
        } => Const::Int(int_of(constants, operand)?.wrapping_neg()),
        Op::Unary {
            op: UnaryOp::BNot,
            operand,
        } => Const::Int(!int_of(constants, operand)?),
        Op::Unary {
            op: UnaryOp::B2I,
            operand,
        } => Const::Int(i64::from(bool_of(constants, operand)?)),
        Op::Binary {
            op: BinaryOp::IAdd,
            lhs,
            rhs,
        } => int_binary(lhs, rhs, i64::wrapping_add)?,
        Op::Binary {
            op: BinaryOp::ISub,
            lhs,
            rhs,
        } => int_binary(lhs, rhs, i64::wrapping_sub)?,
        Op::Binary {
            op: BinaryOp::IMul,
            lhs,
            rhs,
        } => int_binary(lhs, rhs, i64::wrapping_mul)?,
        // `band`, `bor` and `bxor` on two ints (4.5) or on two bools (4.6).
        Op::Binary {
            op: BinaryOp::BAnd,
            lhs,
            rhs,
        } => {
            if ty == Some(&Type::Int) {
                int_binary(lhs, rhs, |a, b| a & b)?
            } else {
                bool_binary(lhs, rhs, |a, b| a & b)?
            }
        }
        Op::Binary {
            op: BinaryOp::BOr,
            lhs,
            rhs,
        } => {
            if ty == Some(&Type::Int) {
                int_binary(lhs, rhs, |a, b| a | b)?
            } else {
                bool_binary(lhs, rhs, |a, b| a | b)?
            }
        }
        Op::Binary {
            op: BinaryOp::BXor,
            lhs,
            rhs,
        } => {
            if ty == Some(&Type::Int) {
                int_binary(lhs, rhs, |a, b| a ^ b)?
            } else {
                bool_binary(lhs, rhs, |a, b| a ^ b)?
            }
        }
        Op::Binary {
            op: BinaryOp::IEq,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a == b)?,
        Op::Binary {
            op: BinaryOp::INe,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a != b)?,
        Op::Binary {
            op: BinaryOp::ILt,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a < b)?,
        Op::Binary {
            op: BinaryOp::ILe,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a <= b)?,
        Op::Binary {
            op: BinaryOp::IGt,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a > b)?,
        Op::Binary {
            op: BinaryOp::IGe,
            lhs,
            rhs,
        } => int_compare(lhs, rhs, |a, b| a >= b)?,
        Op::Binary {
            op: BinaryOp::BEq,
            lhs,
            rhs,
        } => bool_binary(lhs, rhs, |a, b| a == b)?,
        Op::Binary {
            op: BinaryOp::BNe,
            lhs,
            rhs,
        } => bool_binary(lhs, rhs, |a, b| a != b)?,
        Op::Binary {
            op: BinaryOp::IPow,
            lhs,
            rhs,
        } => {
            if ty != Some(&Type::Int) {
                return None;
            }
            let base = int_of(constants, lhs)?;
            let exponent = int_of(constants, rhs)?;
            if exponent < 0 {
                return None;
            }
            Const::Int(wrapping_pow(base, exponent as u64))
        }
        _ => return None,
    })
}

fn step(function: &str, block: &str, index: usize, value: Const) -> Json {
    let (kind, number) = match value {
        Const::Int(number) => ("const.int", Json::Int(number)),
        Const::Bool(boolean) => ("const.bool", Json::Bool(boolean)),
    };
    Json::object(vec![
        ("function", Json::string(function)),
        ("block", Json::string(block)),
        ("index", Json::Int(index as i64)),
        ("kind", Json::string(kind)),
        ("value", number),
    ])
}

impl Pass for ConstFold {
    fn run(&self, input: &Module, context: &Context, _limits: &Limits) -> PassOutput {
        let mut candidate = input.clone();
        let mut steps = Vec::new();
        for function in &mut candidate.functions {
            let function_name = function.name.as_str().to_owned();
            let mut constants: Constants = HashMap::new();
            // The constants the function already defines. A name keeps its
            // first definition, the rule the checker follows too.
            for instruction in function.blocks.iter().flat_map(|block| block.instrs.iter()) {
                let Some(result) = &instruction.result else {
                    continue;
                };
                if let Some(value) = const_of(&instruction.op) {
                    constants.entry(result.as_str().to_owned()).or_insert(value);
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for block in &mut function.blocks {
                    let block_label = block.label.as_str().to_owned();
                    for index in 0..block.instrs.len() {
                        let folded = block.instrs.get(index).and_then(|instruction| {
                            let result = instruction.result.as_ref()?;
                            let value = fold(&instruction.op, instruction.ty.as_ref(), &constants)?;
                            Some((result.as_str().to_owned(), value))
                        });
                        let Some((name, value)) = folded else {
                            continue;
                        };
                        let instruction = &mut block.instrs[index];
                        instruction.op = match value {
                            Const::Int(number) => Op::ConstInt(number),
                            Const::Bool(boolean) => Op::ConstBool(boolean),
                        };
                        // A constant row writes no `-> T`.
                        instruction.ty = None;
                        constants.insert(name, value);
                        steps.push(step(&function_name, &block_label, index, value));
                        changed = true;
                    }
                }
            }
        }
        let claims = Json::object(vec![
            ("strategy", Json::string(context_strategy_name())),
            ("context_digest", Json::string(context.digest())),
            ("required_facts", Json::Array(Vec::new())),
            ("assumptions", Json::Array(Vec::new())),
            (
                "witness",
                Json::object(vec![
                    ("version", Json::string(CERTIFICATE_VERSION)),
                    ("steps", Json::Array(steps)),
                ]),
            ),
        ]);
        PassOutput { candidate, claims }
    }

    fn contract_bytes(&self) -> &[u8] {
        Self::CONTRACT.as_bytes()
    }
}

/// The name of the strategy of the contract: the claims must name it.
fn context_strategy_name() -> &'static str {
    crate::contract::Strategy::Certificate.as_str()
}

#[cfg(test)]
mod tests {
    use azro_ir::SourceLoc;

    use super::{ConstFold, wrapping_pow};
    use crate::contract::{Context, Limits};
    use crate::json::Json;
    use crate::passes::Pass;
    use crate::test_support;

    fn context() -> Context {
        Context::new(
            "x86_64-unknown-linux-gnu".to_owned(),
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
                .to_owned(),
            "none".to_owned(),
            "azro_abi_version_1".to_owned(),
            "azro-object-model/1".to_owned(),
            [
                "not-linked".to_owned(),
                "none".to_owned(),
                "none".to_owned(),
            ],
        )
        .expect("a context")
    }

    fn limits() -> Limits {
        ConstFold::new().contract().limits()
    }

    /// A function of three instructions: two constants and one operation.
    fn with_operation(
        op: azro_ir::Op,
        ty: Option<azro_ir::Type>,
        lhs: i64,
        rhs: i64,
    ) -> azro_ir::Module {
        let mut module = test_support::sum_module();
        let entry = &mut module.functions[0].blocks[0];
        entry.instrs[0].op = azro_ir::Op::ConstInt(lhs);
        entry.instrs[1].op = azro_ir::Op::ConstInt(rhs);
        entry.instrs[2].op = op;
        entry.instrs[2].ty = ty;
        module
    }

    fn binary(
        op: azro_ir::BinaryOp,
        ty: Option<azro_ir::Type>,
        lhs: i64,
        rhs: i64,
    ) -> azro_ir::Module {
        with_operation(
            azro_ir::Op::Binary {
                op,
                lhs: test_support::value("1"),
                rhs: test_support::value("2"),
            },
            ty,
            lhs,
            rhs,
        )
    }

    fn folded(module: &azro_ir::Module) -> azro_ir::Op {
        ConstFold::new()
            .run(module, &context(), &limits())
            .candidate
            .functions
            .remove(0)
            .blocks
            .remove(0)
            .instrs
            .remove(2)
            .op
    }

    #[test]
    fn the_sum_is_folded_and_recorded_as_one_step() {
        let output = ConstFold::new().run(&test_support::sum_module(), &context(), &limits());
        let instruction = &output.candidate.functions[0].blocks[0].instrs[2];
        assert!(matches!(instruction.op, azro_ir::Op::ConstInt(3)));
        assert_eq!(instruction.ty, None);
        assert_eq!(instruction.loc, SourceLoc::new(1, 1));
        let steps = output
            .claims
            .get("witness")
            .and_then(|witness| witness.get("steps"))
            .and_then(Json::as_array)
            .expect("the steps");
        assert_eq!(steps.len(), 1);
        assert_eq!(steps[0].get("index"), Some(&Json::Int(2)));
        assert_eq!(steps[0].get("value"), Some(&Json::Int(3)));
    }

    #[test]
    fn integer_operations_wrap_modulo_2_to_the_64() {
        use azro_ir::BinaryOp as B;
        assert!(
            matches!(folded(&binary(B::IAdd, Some(azro_ir::Type::Int), i64::MAX, 1)), azro_ir::Op::ConstInt(n) if n == i64::MIN)
        );
        assert!(
            matches!(folded(&binary(B::ISub, Some(azro_ir::Type::Int), i64::MIN, 1)), azro_ir::Op::ConstInt(n) if n == i64::MAX)
        );
        assert!(matches!(
            folded(&binary(B::IMul, Some(azro_ir::Type::Int), 1 << 62, 4)),
            azro_ir::Op::ConstInt(0)
        ));
        assert!(matches!(
            folded(&binary(B::BAnd, Some(azro_ir::Type::Int), 12, 10)),
            azro_ir::Op::ConstInt(8)
        ));
        assert!(matches!(
            folded(&binary(B::BOr, Some(azro_ir::Type::Int), 12, 10)),
            azro_ir::Op::ConstInt(14)
        ));
        assert!(matches!(
            folded(&binary(B::BXor, Some(azro_ir::Type::Int), 12, 10)),
            azro_ir::Op::ConstInt(6)
        ));
    }

    #[test]
    fn comparisons_and_booleans_fold_to_const_bool() {
        use azro_ir::BinaryOp as B;
        assert!(matches!(
            folded(&binary(B::ILt, Some(azro_ir::Type::Bool), 1, 2)),
            azro_ir::Op::ConstBool(true)
        ));
        assert!(matches!(
            folded(&binary(B::IGe, Some(azro_ir::Type::Bool), 1, 2)),
            azro_ir::Op::ConstBool(false)
        ));
        assert!(matches!(
            folded(&binary(B::IEq, Some(azro_ir::Type::Bool), 2, 2)),
            azro_ir::Op::ConstBool(true)
        ));
        assert!(matches!(
            folded(&binary(B::INe, Some(azro_ir::Type::Bool), 2, 2)),
            azro_ir::Op::ConstBool(false)
        ));
        assert!(matches!(
            folded(&binary(B::IPow, Some(azro_ir::Type::Int), 2, 64)),
            azro_ir::Op::ConstInt(0)
        ));
        assert!(matches!(
            folded(&binary(B::IPow, Some(azro_ir::Type::Int), 3, 5)),
            azro_ir::Op::ConstInt(243)
        ));
        assert_eq!(wrapping_pow(-2, 63), i64::MIN);
    }

    #[test]
    fn what_can_raise_or_change_type_is_left_alone() {
        use azro_ir::BinaryOp as B;
        let union = Some(azro_ir::Type::Union(vec![
            azro_ir::Type::Int,
            azro_ir::Type::Float,
        ]));
        for op in [
            B::IShl,
            B::IShr,
            B::ITrueDiv,
            B::IFloorDiv,
            B::IMod,
            B::FAdd,
        ] {
            let module = binary(op, Some(azro_ir::Type::Int), 1, 2);
            let before = azro_ir::printer::print_module(&module);
            let output = ConstFold::new().run(&module, &context(), &limits());
            assert_eq!(
                azro_ir::printer::print_module(&output.candidate),
                before,
                "{op:?}"
            );
        }
        // `ipow` on its `-> union(int, float)` row may produce a float.
        let output = ConstFold::new().run(&binary(B::IPow, union, 2, 3), &context(), &limits());
        assert!(matches!(
            output.candidate.functions[0].blocks[0].instrs[2].op,
            azro_ir::Op::Binary { op: B::IPow, .. }
        ));
        // A negative exponent is refused by V10; the pass does not fold it.
        assert!(matches!(
            folded(&binary(B::IPow, Some(azro_ir::Type::Int), 2, -1)),
            azro_ir::Op::Binary { op: B::IPow, .. }
        ));
    }

    #[test]
    fn an_operand_that_is_not_a_constant_blocks_the_fold() {
        let mut module = test_support::sum_module();
        module.functions[0].blocks[0].instrs[1].op = azro_ir::Op::LoadGlobal {
            slot: azro_ir::SlotId::new("g".to_owned()),
        };
        let output = ConstFold::new().run(&module, &context(), &limits());
        assert!(matches!(
            output.candidate.functions[0].blocks[0].instrs[2].op,
            azro_ir::Op::Binary {
                op: azro_ir::BinaryOp::IAdd,
                ..
            }
        ));
        assert!(
            output
                .claims
                .get("witness")
                .and_then(|w| w.get("steps"))
                .and_then(Json::as_array)
                .expect("steps")
                .is_empty()
        );
    }

    #[test]
    fn a_chain_folds_in_one_run_and_the_pass_is_deterministic() {
        let mut module = test_support::sum_module();
        let entry = &mut module.functions[0].blocks[0];
        entry.instrs[0].op = azro_ir::Op::ConstInt(2);
        entry.instrs[1].op = azro_ir::Op::ConstInt(3);
        entry.instrs[2].op = azro_ir::Op::Binary {
            op: azro_ir::BinaryOp::IMul,
            lhs: test_support::value("1"),
            rhs: test_support::value("2"),
        };
        entry.instrs.push(azro_ir::Instruction {
            result: Some(test_support::value("4")),
            ty: Some(azro_ir::Type::Int),
            op: azro_ir::Op::Binary {
                op: azro_ir::BinaryOp::IAdd,
                lhs: test_support::value("3"),
                rhs: test_support::value("1"),
            },
            loc: SourceLoc::new(1, 1),
        });
        let first = ConstFold::new().run(&module, &context(), &limits());
        let second = ConstFold::new().run(&module, &context(), &limits());
        assert_eq!(
            azro_ir::printer::print_module(&first.candidate),
            azro_ir::printer::print_module(&second.candidate)
        );
        assert!(matches!(
            first.candidate.functions[0].blocks[0].instrs[2].op,
            azro_ir::Op::ConstInt(6)
        ));
        assert!(matches!(
            first.candidate.functions[0].blocks[0].instrs[3].op,
            azro_ir::Op::ConstInt(8)
        ));
        let steps = first
            .claims
            .get("witness")
            .and_then(|w| w.get("steps"))
            .and_then(Json::as_array)
            .expect("steps");
        assert_eq!(steps.len(), 2);
        assert_eq!(steps[1].get("index"), Some(&Json::Int(3)));
    }

    #[test]
    fn the_contract_of_the_pass_is_valid() {
        let contract = ConstFold::new().contract();
        assert_eq!(contract.id(), "azro.const-fold");
        assert_eq!(contract.version(), "1.0.0");
        assert_eq!(contract.supported_families().len(), 12);
        assert!(contract.preconditions().is_empty());
        assert_eq!(contract.postconditions().len(), 1);
    }
}
