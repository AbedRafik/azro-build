//! Ownership, borrowing and initialization of Azro.
//!
//! This crate analyses the ownership of a function body as side tables over
//! the facts of the body (decision D0017 and decision D-04 of
//! `docs/architecture/HYBRID_MEMORY_AND_VERIFICATION_PROPOSAL.md`): the
//! analysis never changes the body it describes and takes no part in the
//! formation of types. It depends on no other crate of Azro.
//!
//! The facts are built with [`BodyBuilder`] (see [`facts`] for the statements,
//! the terminators, the blocks and the scopes); [`analyze`] returns the
//! [`Analysis`]: the diagnostics and the side tables of initialization, of
//! moves, of loans, of cleanup on the four exits of the function, and of the
//! origins of the result at each return.
//!
//! The first subset covers: definite initialization on every path, no use of a
//! moved-from local before a new initialization, the release of every
//! initialized owner on each of the four exits with drop flags, shared and
//! exclusive borrows as loans that end after the last use of their reference,
//! reborrows that extend a loan, and the conflicts between a live loan and an
//! access or a move.

#![forbid(unsafe_code)]
// The style lints below are allowed for this first subset and reported in
// the handoff; no lint of correctness is allowed.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::len_without_is_empty,
    clippy::needless_ifs,
    clippy::needless_range_loop,
    clippy::redundant_closure,
    clippy::redundant_else,
    clippy::too_many_arguments
)]

pub mod access;
pub mod analysis;
pub mod borrows;
pub mod builder;
pub mod cfg;
pub mod cleanup;
pub mod dataflow;
pub mod diagnostics;
pub mod facts;
pub mod move_paths;
pub mod moves;

pub use analysis::{Analysis, analyze};
pub use borrows::{Loan, LoanId, LoansAtPoint, ResultOrigins};
pub use builder::BodyBuilder;
pub use cfg::{ALL_EXITS, ExitKind, Point};
pub use cleanup::{Cleanup, CleanupAction, DropFlag, ImplicitRelease, LastUseRelease, ReleaseMode};
pub use diagnostics::{Diagnostic, DiagnosticKind, Label};
pub use facts::{
    Argument, Block, BlockId, Body, BorrowKind, Local, LocalId, LocalKind, Operand, Place,
    Position, Projection, ReleaseEffect, Scope, ScopeId, Statement, StatementKind, Terminator,
    TerminatorKind,
};
