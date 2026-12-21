//! The registry of the axioms of the kernel (decision D-13 of the owner).
//!
//! No axiom is selected by the author of a file. An axiom exists only when a
//! decision of the owner admits it, and it is then written in this table by a
//! change of the code of the kernel. No input of a check can extend the table:
//! the public interface of the kernel has no parameter for it. Every result of
//! a check lists the table and the axioms that the proof used.

use crate::decode::encode_prop;
use crate::digest::{Digest, sha256};
use crate::syntax::Prop;

/// An axiom approved by a decision of the owner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Axiom {
    /// The identifier of the axiom in a proof term.
    pub id: u16,
    /// The name printed in the results.
    pub name: &'static str,
    /// The decision of the owner that admitted the axiom.
    pub decision: &'static str,
    /// The closed proposition that the axiom states.
    pub statement: Prop,
}

/// The registry of the kernel. It is empty: no axiom has been admitted by a
/// decision of the owner at the version of this kernel.
pub static REGISTRY: &[Axiom] = &[];

/// The axiom of a registry with the identifier.
pub fn find(registry: &[Axiom], id: u16) -> Option<&Axiom> {
    registry.iter().find(|a| a.id == id)
}

/// The digest of the content of a registry: it changes when an axiom is
/// added, removed or changed.
pub fn registry_digest(registry: &[Axiom]) -> Digest {
    let mut out = Vec::new();
    out.extend_from_slice(b"AZREG1");
    for a in registry {
        out.extend_from_slice(&a.id.to_le_bytes());
        out.extend_from_slice(&(a.name.len() as u64).to_le_bytes());
        out.extend_from_slice(a.name.as_bytes());
        out.extend_from_slice(&(a.decision.len() as u64).to_le_bytes());
        out.extend_from_slice(a.decision.as_bytes());
        encode_prop(&a.statement, &mut out);
    }
    sha256(&out)
}

impl Axiom {
    /// Whether the statement of the axiom mentions no declaration of any
    /// context: an axiom is a closed proposition.
    pub fn is_closed(&self) -> bool {
        closed_prop(&self.statement)
    }
}

fn closed_expr(e: &crate::syntax::Expr) -> bool {
    use crate::syntax::Expr;
    match e {
        Expr::Var(_) => false,
        Expr::Int(_) | Expr::Bool(_) => true,
        Expr::Neg(a) | Expr::Not(a) => closed_expr(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::And(a, b) | Expr::Or(a, b) => {
            closed_expr(a) && closed_expr(b)
        }
    }
}

fn closed_prop(p: &Prop) -> bool {
    match p {
        Prop::True | Prop::False => true,
        Prop::Eq(a, b) | Prop::Le(a, b) | Prop::Lt(a, b) => closed_expr(a) && closed_expr(b),
        Prop::And(a, b) | Prop::Implies(a, b) => closed_prop(a) && closed_prop(b),
        Prop::Own(_, _) => false,
    }
}
