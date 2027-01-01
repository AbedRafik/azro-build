//! Shared automatic analysis and the optional verified-file contract
//! pipeline of Azro.
//!
//! The crate depends on the Typed IR ([`azro_ir`]), on the kernel
//! ([`azro_verify_kernel`]) and on the ownership analysis
//! ([`azro_ownership`]) only. It is independent of the front end and of the
//! CLI. Every analysis returns the vocabulary of [`vocabulary`]: a property,
//! an outcome with four constructors (PROVEN with its evidence, VIOLATION
//! with its diagnostic, UNKNOWN with its limit, NOT APPLICABLE with its
//! reason) and never a boolean.
//!
//! The two policies are separate:
//!
//! * [`ordinary::analyze_ordinary`] inspects an ordinary function: at every
//!   division the divisor is nonzero, at every sum, difference and product
//!   the result does not wrap. It emits findings and never blocks.
//! * [`verified::verify_file`] verifies a file of functions with contracts
//!   under a profile and an edition: PASS if and only if every required
//!   obligation is PROVEN.
//!
//! The trusted base is the kernel alone. A certificate is produced outside
//! it, by [`synth::Prover`], and becomes evidence only when
//! `Kernel::check` returns PASS for exactly the goal in exactly the context.
//! An UNKNOWN is never a PASS.

#![forbid(unsafe_code)]

pub mod arithmetic;
pub mod cfg;
pub mod contract;
pub mod corpus;
pub mod dataflow;
pub mod edition;
pub mod ordinary;
pub mod paths;
pub mod sha256;
pub mod synth;
pub mod verified;
pub mod vocabulary;

pub use contract::{BinKind, Clause, Contract, ContractExpr};
pub use edition::Edition;
pub use ordinary::analyze_ordinary;
pub use verified::{
    FileVerdict, FunctionInput, ParameterFacts, Profile, VerifiedFile, verify_file,
};
pub use vocabulary::{Diagnostic, Evidence, Finding, Limit, Outcome, Property};
