//! Equality saturation over a bounded subset of the Azro Typed IR (card
//! AZ-0093, the decision D0017 on the research AZ-0052).
//!
//! The crate rewrites a region of one block inside bounds it states: the
//! rules it applies, the size of the graph, the memory it accounts for, the
//! rounds it runs and, when the caller sets one, the time it spends. A
//! region it cannot rewrite inside those bounds, or for which it finds
//! nothing better, is returned as it came.
//!
//! # The subset
//!
//! [`term`] defines the subset: the typed integer and boolean instructions
//! of the Typed IR that never raise and touch no state (`const.int`,
//! `const.bool`, `iadd`, `isub`, `imul`, `ineg`, `bnot`, `band`, `bor`,
//! `bxor`, `ipow` with a constant exponent, `b2i`, `beq`, `bne`, `ieq`,
//! `ine`, `ilt`, `ile`, `igt`, `ige` and `truthy` on an `int`), evaluated
//! with the exact semantics of Azro. The instructions that can raise, the
//! float instructions and every instruction that touches a slot, a box or a
//! service are outside the subset.
//!
//! # The pass
//!
//! [`pass::rewrite`] builds an [`egraph::EGraph`] from the region, runs
//! rounds of rewriting ([`rules`]) and extracts one e-node per class with
//! the comparison order of section 8 of the research ([`extract`]). The
//! pass is deterministic and has no dependency outside the standard library
//! and no unsafe code.
//!
//! # The trust boundary
//!
//! The pass never certifies its own result. The candidate it returns is
//! untrusted until the independent Verified Optimization Layer accepts it;
//! [`rules::RuleInstance`] is the form of one entry of the witness it hands
//! to that checker, and [`rules::validate`] is the validator of an entry.
//! The checker belongs to another crate and is not part of this one.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod egraph;
pub mod extract;
pub mod pass;
pub mod rules;
pub mod term;

pub use pass::{Limits, Outcome, PassError, Policy, Statistics, StopReason, rewrite};
pub use rules::{RULE_TABLE_VERSION, RuleId, RuleInstance};
