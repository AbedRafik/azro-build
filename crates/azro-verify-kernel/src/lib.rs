//! The independent proof kernel of Azro.
//!
//! This crate is the only authority that returns PASS for a proof. It holds
//! a small proposition language, the proof terms of that language, a decoder
//! that refuses every malformed, truncated or unknown input, a checker that
//! verifies that a proof term proves the exact proposition in the exact
//! context, a registry of axioms fixed in the code, and a cache whose entries
//! are never trusted. It has no dependency outside the standard library, no
//! unsafe code, no tactic, no solver and no proof search.
//!
//! # Verdicts
//!
//! A check ends with one of three verdicts:
//!
//! * `PASS`: the proof term is complete, well-formed, and proves the
//!   proposition in the context, under the axioms of the registry that it
//!   names.
//! * `FAIL`: the evidence is wrong: a malformed or truncated artifact, a
//!   hole, a node that does not prove its proposition, an unknown axiom, an
//!   invalid certificate, or no proof at all.
//! * `INCONCLUSIVE`: the kernel could not decide: a bound was reached, an
//!   arithmetic value left the bound of the kernel, or a construct is
//!   outside the fragment that the kernel decides.
//!
//! There is no default verdict: PASS is produced in one function only, and
//! only when the checker returned success for the whole proof term.
//!
//! # How to check a proof
//!
//! ```
//! use azro_verify_kernel::{Context, Evidence, Kernel, Prop};
//!
//! let kernel = Kernel::new();
//! let context = Context::new();
//! let goal = Prop::True;
//! // The proof term is encoded by the producer of the proof.
//! let bytes = Kernel::encode(&azro_verify_kernel::Term::TrueI);
//! let report = kernel.check(&goal, &context, Evidence::Encoded(&bytes));
//! assert!(report.is_pass());
//! ```
//!
//! The digests of the proposition, of the context and of the registry are in
//! the report, so that a consumer can tie a PASS to the exact inputs it was
//! given.

#![forbid(unsafe_code)]
#![deny(clippy::arithmetic_side_effects)]

mod arith;
mod axioms;
mod cache;
mod check;
mod decode;
mod digest;
mod limits;
mod syntax;

#[cfg(test)]
mod tests;

pub use axioms::Axiom;
pub use cache::{CacheError, Lookup, ProofCache};
pub use check::{InputDigest, Outcome, Reason, Report, Verdict};
pub use decode::DecodeError;
pub use digest::{Digest, hex};
pub use limits::Limits;
pub use syntax::{
    Context, Decl, Expr, Level, OwnRule, OwnState, Prop, Term, Type, Weight, add, and_, bool_, eq,
    implies, int, le, lt, mul, neg, not, or_, own, p_and, sub, var,
};

/// The version of the kernel. It is part of the key of every entry of the
/// cache: an entry written by another version is never used.
pub const KERNEL_VERSION: &str = "0.1.0";

/// The evidence given to a check.
pub enum Evidence<'a> {
    /// No proof term.
    Missing,
    /// A proof term already in memory.
    Term(&'a Term),
    /// The bytes of an artifact.
    Encoded(&'a [u8]),
}

/// The kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Kernel {
    limits: Limits,
}

impl Kernel {
    /// A kernel with the default bounds.
    pub fn new() -> Self {
        Kernel::default()
    }

    /// A kernel with other bounds.
    pub fn with_limits(limits: Limits) -> Self {
        Kernel { limits }
    }

    /// The bounds of the kernel.
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// The registry of axioms of the kernel. It is fixed in the code: no
    /// input of a check can extend it.
    pub fn registry() -> &'static [Axiom] {
        axioms::REGISTRY
    }

    /// Reads the bytes of an artifact. Every input that is not exactly one
    /// term of the current version of the format is refused.
    pub fn decode(&self, bytes: &[u8]) -> Result<Term, DecodeError> {
        if bytes.len() > self.limits.max_input_bytes {
            return Err(DecodeError::TooLarge);
        }
        decode::decode_term(bytes, self.limits.max_depth)
    }

    /// Writes an artifact from a proof term in memory.
    pub fn encode(term: &Term) -> Vec<u8> {
        let mut out = Vec::new();
        decode::encode_artifact(term, &mut out);
        out
    }

    /// The digests of the inputs of a check. They are computed only for a
    /// well-formed context and a well-formed proposition.
    pub fn input_digests(
        &self,
        goal: &Prop,
        context: &Context,
    ) -> Result<InputDigest, Box<Report>> {
        self.digests_in(axioms::REGISTRY, goal, context)
    }

    /// Checks that the evidence proves the proposition in the context.
    pub fn check(&self, goal: &Prop, context: &Context, evidence: Evidence<'_>) -> Report {
        self.run(axioms::REGISTRY, goal, context, evidence)
    }

    /// The digests for another registry. Only the tests of the kernel use
    /// it, to exercise the mechanism of the axioms without adding an axiom
    /// to the registry of the kernel.
    #[cfg(test)]
    pub(crate) fn digests_in_test(
        &self,
        registry: &'static [Axiom],
        goal: &Prop,
        context: &Context,
    ) -> InputDigest {
        check::digests(registry, goal, context)
    }

    /// A check against another registry. Only the tests of the kernel use
    /// it: the public interface of the kernel has no registry parameter, so
    /// no input can extend the registry.
    #[cfg(test)]
    pub(crate) fn check_in_test(
        &self,
        registry: &'static [Axiom],
        goal: &Prop,
        context: &Context,
        evidence: Evidence<'_>,
    ) -> Report {
        self.run(registry, goal, context, evidence)
    }

    fn digests_in(
        &self,
        registry: &'static [Axiom],
        goal: &Prop,
        context: &Context,
    ) -> Result<InputDigest, Box<Report>> {
        let mut checker = check::Checker::new(registry, self.limits);
        let setup = self.setup(&mut checker, context, goal);
        match setup {
            Err(o) => Err(Box::new(check::finish(
                Err(o),
                registry,
                axioms::registry_digest(registry),
                None,
                &checker,
            ))),
            Ok(()) => Ok(check::digests(registry, goal, context)),
        }
    }

    fn setup<'a>(
        &self,
        checker: &mut check::Checker<'a>,
        context: &'a Context,
        goal: &Prop,
    ) -> Result<(), check::Outcome> {
        checker
            .push_context(context)
            .map_err(|o| check::setup_outcome(o, Reason::IllFormedContext))
            .and_then(|_| {
                checker
                    .wf_prop(goal)
                    .map_err(|o| check::setup_outcome(o, Reason::IllFormedGoal))
            })
    }

    fn run(
        &self,
        registry: &'static [Axiom],
        goal: &Prop,
        context: &Context,
        evidence: Evidence<'_>,
    ) -> Report {
        // The bytes are decoded before the checker exists, so that a decoded
        // term outlives the checker that reads it.
        let decoded: Result<Option<Term>, check::Outcome> = match evidence {
            Evidence::Encoded(bytes) => {
                if bytes.len() > self.limits.max_input_bytes {
                    Err(check::Outcome::Inconclusive(Reason::InputSizeLimit))
                } else {
                    match self.decode(bytes) {
                        Ok(term) => Ok(Some(term)),
                        Err(e) => Err(check::decode_outcome(e)),
                    }
                }
            }
            Evidence::Missing | Evidence::Term(_) => Ok(None),
        };
        let mut checker = check::Checker::new(registry, self.limits);
        let registry_digest = axioms::registry_digest(registry);
        let setup = self.setup(&mut checker, context, goal);
        let inputs = match &setup {
            Ok(()) => Some(check::digests(registry, goal, context)),
            Err(_) => None,
        };
        let result = match setup {
            Err(o) => Err(o),
            Ok(()) => match (&evidence, &decoded) {
                (Evidence::Missing, _) => Err(check::Outcome::Fail(Reason::MissingProof)),
                (Evidence::Term(term), _) => checker.check_term(term, goal),
                (Evidence::Encoded(_), Ok(Some(term))) => checker.check_term(term, goal),
                (Evidence::Encoded(_), Ok(None)) => {
                    Err(check::Outcome::Inconclusive(Reason::InternalError))
                }
                (_, Err(o)) => Err(*o),
            },
        };
        check::finish(result, registry, registry_digest, inputs, &checker)
    }
}
