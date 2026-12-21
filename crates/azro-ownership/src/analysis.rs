//! The entry point of the analysis: the side tables and the diagnostics of a
//! function body.

use crate::borrows::{Conflict, Loan, LoansAtPoint, analyze_borrows};
use crate::cfg::Cfg;
use crate::cleanup::{Cleanup, DropFlag, analyze_cleanup};
use crate::dataflow::{
    EverInitialized, Liveness, MaybeInitialized, MaybeUninit, backward_fixpoint, forward_fixpoint,
};
use crate::diagnostics::Diagnostic;
use crate::facts::Body;
use crate::move_paths::MovePaths;
use crate::moves::{InitState, MoveOut, check_moves};

/// The side tables of ownership of a function body and its diagnostics.
///
/// The analysis changes nothing in the body: it takes a shared reference and
/// returns tables that describe it (decision D-04 of the proposal).
#[derive(Debug, Default)]
pub struct Analysis {
    /// The diagnostics, in the order of the positions.
    pub diagnostics: Vec<Diagnostic>,
    /// The state of initialization at the entry of each reachable point.
    pub init_states: Vec<InitState>,
    /// The moves out of a place.
    pub moves: Vec<MoveOut>,
    /// The loans: one per borrow statement.
    pub loans: Vec<Loan>,
    /// The loans in scope at the entry of each reachable point.
    pub loans_in_scope: Vec<LoansAtPoint>,
    /// The conflicts between an access and a loan in scope.
    pub conflicts: Vec<Conflict>,
    /// The cleanup of each of the four exits.
    pub cleanup: Vec<Cleanup>,
    /// The drop flags of the cleanup.
    pub drop_flags: Vec<DropFlag>,
}

/// Analyses the body: the dataflows, the checks on moves and initialization,
/// the loans and their conflicts, the cleanup on the four exits and the
/// escapes.
pub fn analyze(body: &Body) -> Analysis {
    let cfg = Cfg::new(body);
    let paths = MovePaths::new(body);
    let uninit = forward_fixpoint(&cfg, &MaybeUninit::new(body, &paths));
    let ever = forward_fixpoint(&cfg, &EverInitialized::new(body, &paths));
    let maybe_init = forward_fixpoint(&cfg, &MaybeInitialized::new(body, &paths));
    let live = backward_fixpoint(&cfg, &Liveness::new(body));
    let moves = check_moves(body, &cfg, &paths, &uninit, &ever, &maybe_init);
    let borrows = analyze_borrows(body, &cfg, &live, &moves.implicit_releases);
    let cleanup = analyze_cleanup(body, &cfg, &paths, &uninit, &maybe_init, &live, &borrows);
    let mut diagnostics = moves.diagnostics;
    diagnostics.extend(borrows.diagnostics);
    diagnostics.extend(cleanup.diagnostics);
    diagnostics.sort_by_key(|diagnostic| (diagnostic.position, diagnostic.kind));
    Analysis {
        diagnostics,
        init_states: moves.init_states,
        moves: moves.moves,
        loans: borrows.loans,
        loans_in_scope: borrows.loans_in_scope,
        conflicts: borrows.conflicts,
        cleanup: cleanup.cleanups,
        drop_flags: cleanup.drop_flags,
    }
}

impl Analysis {
    /// Whether the body has no diagnostic.
    pub fn is_accepted(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The identifiers of the diagnostics, in order.
    pub fn identifiers(&self) -> Vec<&'static str> {
        self.diagnostics
            .iter()
            .map(|diagnostic| diagnostic.kind.identifier())
            .collect()
    }

    /// The diagnostics rendered in the form of the proposal (section 7),
    /// separated by blank lines.
    pub fn render(&self, file: &str) -> String {
        self.diagnostics
            .iter()
            .map(|diagnostic| diagnostic.render(file))
            .collect::<Vec<_>>()
            .join("\n\n")
    }

    /// The cleanup of one kind of exit.
    pub fn cleanup_of(&self, exit: crate::cfg::ExitKind) -> Vec<&Cleanup> {
        self.cleanup
            .iter()
            .filter(|cleanup| cleanup.exit == exit)
            .collect()
    }
}
