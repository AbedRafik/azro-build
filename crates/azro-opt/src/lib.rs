//! The Verified Optimization Layer (VOL) of the Azro compiler
//! (`docs/architecture/VERIFIED_OPTIMIZATION_LAYER_SPEC.md`, card AZ-0061).
//!
//! The layer turns one optimization into a transaction on the Typed IR:
//!
//! * [`snapshot`] holds the accepted module, its canonical form and the
//!   SHA-256 digest of that form; a candidate becomes the accepted module
//!   only behind the acceptance token of the checker.
//! * [`contract`] is the contract of a pass (the versioned statement of
//!   what it supports, requires and preserves) and the context of the
//!   compilation.
//! * [`passes`] are the transactions; the first is [`passes::ConstFold`].
//! * [`gate`] runs a pass on the accepted module, hands the candidate and
//!   the claims of the pass to [`checker`], writes the [`evidence`] record
//!   and applies the verdict: PASS installs the candidate, FAIL or
//!   INCONCLUSIVE keeps the last verified module.
//!
//! The passes depend on the crates that hold their transformations
//! (`azro-egraph`, `azro-loopnest`). The SHA-256, the JSON parser and
//! writer, the validator of the records and the replays of the checker are
//! written here (section 6.5 of the specification) and read `azro-ir` alone,
//! with one exception: the replay of the loop-nest certificate
//! ([`passes::loop_nest`]) is written here too but recomputes the nest, its
//! dependences and the rewriting with `recognize`, `analyze`, `interchange`
//! and `emit` of `azro-loopnest`, the pure functions the pass calls as well.
//! It is not a second implementation of them; whether that shared base is
//! trusted is a decision of the owner (D-13, card AZ-0117), not taken here.

pub mod checker;
pub mod contract;
pub mod evidence;
pub mod gate;
pub mod json;
mod loop_nest_replay;
pub mod passes;
pub mod sha256;
pub mod snapshot;
pub mod vocabulary;

#[cfg(test)]
pub(crate) mod test_support {
    use azro_ir::{
        Block, FnName, Instruction, Label, Module, Op, SourceLoc, Terminator, Type, ValueId,
    };

    pub fn value(name: &str) -> ValueId {
        ValueId::new(name.to_owned())
    }

    pub fn loc() -> SourceLoc {
        SourceLoc::new(1, 1)
    }

    pub fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: result.map(value),
            ty,
            op,
            loc: loc(),
        }
    }

    /// A valid module: `fn @f() -> int { %1 = const.int 1; %2 = const.int
    /// 2; %3 = iadd %1, %2 -> int; ret %3 }`.
    pub fn sum_module() -> Module {
        let entry = Block {
            label: Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![
                instruction(Some("1"), None, Op::ConstInt(1)),
                instruction(Some("2"), None, Op::ConstInt(2)),
                instruction(
                    Some("3"),
                    Some(Type::Int),
                    Op::Binary {
                        op: azro_ir::BinaryOp::IAdd,
                        lhs: value("1"),
                        rhs: value("2"),
                    },
                ),
            ],
            term: Terminator::Ret {
                value: Some(value("3")),
                loc: loc(),
            },
        };
        let function = azro_ir::Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::Int,
            loc: Some(loc()),
            slots: Vec::new(),
            blocks: vec![entry],
        };
        Module {
            name: "sum".to_owned(),
            slots: Vec::new(),
            functions: vec![function],
        }
    }
}
