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
//! [`term`] defines the subset: the typed integer, boolean and float
//! instructions of the Typed IR that never raise and touch no state
//! (`const.int`, `const.bool`, `const.float`, `iadd`, `isub`, `imul`, `ineg`,
//! `bnot`, `band`, `bor`, `bxor`, `ipow` with a constant exponent, `b2i`,
//! `beq`, `bne`, `ieq`, `ine`, `ilt`, `ile`, `igt`, `ige`, `truthy` on an
//! `int`, the shifts with a count of at most 63 kept in the node, the floor
//! division and the remainder with a constant divisor other than 0 and -1,
//! `fadd`, `fsub`, `fmul`, `fneg`, `fdiv` with a constant divisor other than
//! the zeros, and the six comparisons on floats), evaluated with the exact
//! semantics of Azro. The other forms of these instructions, `itrue_div`,
//! `ffloor_div`, `fmod`, `fpow` with a value exponent, and every instruction
//! that touches a slot, a box or a service are outside the subset.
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
//! The checker belongs to another crate and is not part of this one: the
//! kernel `crates/azro-verify-kernel` is the only authority. [`gate`]
//! installs a candidate only behind the validation record of that authority
//! ([`gate::apply`]); on any other verdict the last verified region stays.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod egraph;
pub mod extract;
pub mod gate;
pub mod pass;
pub mod rules;
pub mod term;

pub use gate::{AUTHORITY, Decision, PASS_NAME, PASS_VERSION, Refusal, ValidationRecord, Verdict};
pub use pass::{Limits, Outcome, PassError, Policy, Statistics, StopReason, rewrite};
pub use rules::{RULE_TABLE_VERSION, RuleId, RuleInstance};
