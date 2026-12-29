//! The entry point of the analysis: the side tables and the diagnostics of a
//! function body.

use crate::borrows::{
    Conflict, Loan, LoansAtPoint, ParameterConflict, ResultOrigins, analyze_borrows, result_origins,
};
use crate::cfg::{Cfg, Point};
use crate::cleanup::{
    Cleanup, DropFlag, ImplicitRelease, LastUseRelease, analyze_cleanup, last_use_sites,
};
use crate::dataflow::{
    EverInitialized, Liveness, MaybeInitialized, MaybeUninit, OwnerLiveness, ReleasedAfter,
    backward_fixpoint, forward_fixpoint,
};
use crate::diagnostics::Diagnostic;
use crate::facts::{Body, LocalId, Place};
use crate::move_paths::MovePaths;
use crate::moves::{InitState, MoveOut, check_moves, init_states};
use std::collections::HashMap;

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
    /// The reference parameters of the body: each holds the reference the
    /// caller passed, the root of the loans that borrow through it.
    pub parameters: Vec<LocalId>,
    /// The locals that may hold the reference of each reference parameter.
    pub parameter_holders: Vec<Vec<LocalId>>,
    /// The loans in scope at the entry of each reachable point.
    pub loans_in_scope: Vec<LoansAtPoint>,
    /// The conflicts between an access and a loan in scope.
    pub conflicts: Vec<Conflict>,
    /// The conflicts between an access that writes and the shared reference
    /// of a caller: a write through a shared reference parameter (AZ-0147).
    /// An entry of `conflicts` names a loan, and the reference of a caller
    /// is none, so these conflicts are recorded apart.
    pub parameter_conflicts: Vec<ParameterConflict>,
    /// The cleanup of each of the four exits: an owner of pure memory is
    /// listed only when it still holds a value at the exit.
    pub cleanup: Vec<Cleanup>,
    /// The drop flags of the release points.
    pub drop_flags: Vec<DropFlag>,
    /// The drop flags set on entry to the function, by their index in
    /// `drop_flags`: those of the owner parameters, which hold their block
    /// from the entry and are initialized by no statement of the body
    /// (AZ-0147). The lowering sets them before the first statement of the
    /// function, where it clears every other flag.
    pub flags_on_entry: Vec<usize>,
    /// The release of an owner of pure memory at its last use (decision
    /// D-AZ-0142-1), in the order of the points.
    pub last_use_releases: Vec<LastUseRelease>,
    /// The assignments that release the old value of their target, with the
    /// mode of that release.
    pub implicit_releases: Vec<ImplicitRelease>,
    /// The places the value of each return may borrow (decision
    /// D-AZ-0143-1), one entry per exit of kind `Return`, in the order of the
    /// points.
    pub result_origins: Vec<ResultOrigins>,
}

/// Analyses the body in two passes (rule R7 of decision D-AZ-0142-1).
///
/// The first pass computes the three initialization problems, the liveness
/// of the locals, the checks on moves and initialization, and the loans. The
/// liveness of the owners through the loans places the last-use sites of the
/// owners of pure memory, each with the condition of its release read from
/// the tables of the first pass, which are exact at a site (D5m). The second
/// pass recomputes the two initialization problems with every site as a move
/// out, so that the cleanup of the exits releases nothing a site released and
/// an assignment releases no old value a site released. Nothing of the second
/// pass feeds a site: the two passes do not iterate.
pub fn analyze(body: &Body) -> Analysis {
    let cfg = Cfg::new(body);
    let paths = MovePaths::new(body);
    // The first pass.
    let uninit = forward_fixpoint(&cfg, &MaybeUninit::new(body, &paths));
    let ever = forward_fixpoint(&cfg, &EverInitialized::new(body, &paths));
    let maybe_init = forward_fixpoint(&cfg, &MaybeInitialized::new(body, &paths));
    let live = backward_fixpoint(&cfg, &Liveness::new(body));
    let moves = check_moves(body, &cfg, &paths, &uninit, &ever, &maybe_init);
    let borrows = analyze_borrows(body, &cfg, &live, &moves.implicit_releases);
    // The origins of the result at each return: a projection of the loans.
    let origins = result_origins(body, &cfg, &borrows);
    // The last-use sites.
    let owner_live = backward_fixpoint(&cfg, &OwnerLiveness::new(body, &cfg, &borrows, &live));
    let sites = last_use_sites(body, &cfg, &paths, &owner_live, &uninit, &maybe_init);
    // Every site releases the block of its owner after the statement that
    // precedes it: the owner itself moves out, with every leaf (rule R4),
    // whatever leaves the site names. An exit then releases nothing a site
    // released, and an owner whose every named leaf moved out is not
    // released twice (AZ-0147).
    let mut released_after: ReleasedAfter = HashMap::new();
    for site in &sites {
        let after = Point {
            block: site.point.block,
            index: site.point.index - 1,
        };
        released_after
            .entry(after)
            .or_default()
            .push(paths.root[site.local.0]);
    }
    // The second pass.
    let uninit = forward_fixpoint(
        &cfg,
        &MaybeUninit::with_last_use_releases(body, &paths, &released_after),
    );
    let maybe_init = forward_fixpoint(
        &cfg,
        &MaybeInitialized::with_last_use_releases(body, &paths, &released_after),
    );
    let cleanup = analyze_cleanup(
        body,
        &cfg,
        &paths,
        &uninit,
        &maybe_init,
        &live,
        &borrows,
        &sites,
        &moves.implicit_releases,
    );
    let mut diagnostics = moves.diagnostics;
    diagnostics.extend(borrows.diagnostics);
    diagnostics.extend(cleanup.diagnostics);
    diagnostics.sort_by_key(|diagnostic| (diagnostic.position, diagnostic.kind));
    Analysis {
        diagnostics,
        init_states: init_states(body, &cfg, &paths, &uninit, &ever),
        moves: moves.moves,
        loans: borrows.loans,
        parameters: borrows.parameters,
        parameter_holders: borrows.parameter_holders,
        loans_in_scope: borrows.loans_in_scope,
        conflicts: borrows.conflicts,
        parameter_conflicts: borrows.parameter_conflicts,
        cleanup: cleanup.cleanups,
        drop_flags: cleanup.drop_flags,
        flags_on_entry: cleanup.flags_on_entry,
        last_use_releases: cleanup.last_use_releases,
        implicit_releases: cleanup.implicit_releases,
        result_origins: origins,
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

    /// The places the value returned at `point` may borrow: empty when
    /// `point` is not the terminator of a return, or when the value borrows
    /// nothing.
    pub fn origins_of(&self, point: Point) -> &[Place] {
        self.result_origins
            .iter()
            .find(|origins| origins.point == point)
            .map_or(&[], |origins| origins.origins.as_slice())
    }
}
