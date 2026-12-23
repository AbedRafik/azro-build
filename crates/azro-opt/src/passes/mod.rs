//! The transactions: a pass is an untrusted component the gate runs.
//!
//! Everything a pass returns (the candidate and the claims) is data the
//! checker validates before the gate applies anything of it.

use azro_ir::Module;

use crate::contract::{Context, Contract, Limits};
use crate::json::Json;

pub mod const_fold;
pub mod egraph;
pub mod loop_nest;

pub use const_fold::ConstFold;
pub use egraph::Egraph;
pub use loop_nest::LoopNest;

/// What a pass returns.
pub struct PassOutput {
    /// The candidate module.
    pub candidate: Module,
    /// The claims of the pass: the certificate the checker replays, and the
    /// names the claims are bound to.
    pub claims: Json,
}

/// A pass of the Verified Optimization Layer.
pub trait Pass {
    /// Runs the pass on the input module.
    fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput;
    /// The bytes of the contract of the pass; the digest of these bytes is
    /// the `contract_digest` of every record of the pass (CT-09).
    fn contract_bytes(&self) -> &[u8];
    /// The contract of the pass.
    ///
    /// # Panics
    ///
    /// Panics when the bytes of the contract are not a valid contract.
    fn contract(&self) -> Contract {
        Contract::from_bytes(self.contract_bytes()).expect("the contract of the pass is valid")
    }
}
