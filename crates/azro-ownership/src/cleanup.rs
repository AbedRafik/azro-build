//! The cleanup on the four exits and the drop flags (research document 03,
//! sections 3, 6 and 7).
//!
//! Every owner initialized on a path is released on each exit of its scope:
//! before a return, before the return of an error, in the block of error
//! handling and on each jump that leaves the scope. The release is
//! unconditional when the owner is initialized on every path that reaches the
//! exit, and guarded by a drop flag when some paths initialize it and others
//! do not. The analysis records the releases in a side table; it never
//! changes the body. The same walk reports the borrows that escape their
//! owner: a reference that survives the release of the place it borrows.

use crate::access::{definition, moves_on_read, place_name, statement_accesses};
use crate::borrows::{BorrowAnalysis, LoanId};
use crate::cfg::{Cfg, Edge, ExitKind};
use crate::dataflow::BitSet;
use crate::diagnostics::{Diagnostic, DiagnosticKind, borrow_name};
use crate::facts::{Body, LocalId, Operand, Place, Position, ScopeId, TerminatorKind};
use crate::move_paths::{MovePathId, MovePaths};
use std::collections::HashMap;

/// How a release is done on an exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseMode {
    /// The owner is initialized on every path that reaches the exit.
    Always,
    /// The owner is initialized on some paths only: the release runs when the
    /// drop flag with this index is set.
    IfFlag(usize),
}

/// One release of the cleanup of an exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CleanupAction {
    /// The leaf place released, by its name in the source.
    pub place: String,
    pub mode: ReleaseMode,
}

/// The cleanup of one exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cleanup {
    pub exit: ExitKind,
    /// The point of the exit: the terminator, or the call that may fail.
    pub point: crate::cfg::Point,
    pub position: Position,
    pub actions: Vec<CleanupAction>,
}

/// A drop flag: whether a place holds a value on the path that reached a
/// cleanup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DropFlag {
    pub id: usize,
    pub place: String,
    /// The positions where the flag is set: the initializations of the
    /// place or of a place that contains it.
    pub set_at: Vec<Position>,
    /// The positions where the flag is cleared: the moves and the releases
    /// of the place or of a place that contains it.
    pub clear_at: Vec<Position>,
}

/// The result of the analysis of the cleanup.
#[derive(Debug, Default)]
pub struct CleanupAnalysis {
    pub cleanups: Vec<Cleanup>,
    pub drop_flags: Vec<DropFlag>,
    pub diagnostics: Vec<Diagnostic>,
}

/// The state of initialization at an exit, after the value of a return has
/// left its place.
fn edge_state(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    edge: &Edge,
    uninit: &[BitSet],
    maybe_init: &[BitSet],
) -> (BitSet, BitSet) {
    let from = cfg.index_of(edge.from);
    let mut uninit_at = uninit[from].clone();
    let mut maybe_at = maybe_init[from].clone();
    if edge.exit == Some(ExitKind::Return) {
        let block = &body.blocks[edge.from.block.0];
        if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind {
            if moves_on_read(body, place) {
                if let Some(path) = paths.get(place) {
                    for below in paths.descendants_or_self(path) {
                        uninit_at.set(below.0);
                        maybe_at.clear(below.0);
                    }
                }
            }
        }
    }
    (uninit_at, maybe_at)
}

/// The leaf places of the owners declared in the scopes an exit leaves, in
/// the order of the cleanup: innermost scope first, reverse order of
/// declaration, with the mode of their release.
fn releases(
    body: &Body,
    paths: &MovePaths,
    left: &[ScopeId],
    uninit_at: &BitSet,
    maybe_at: &BitSet,
    flags: &mut HashMap<MovePathId, usize>,
) -> Vec<(MovePathId, ReleaseMode)> {
    let mut releases = Vec::new();
    for scope in left {
        for local in body.locals_of_scope_rev(*scope) {
            if !body.locals[local.0].kind.needs_release() {
                continue;
            }
            for leaf in paths.leaves(paths.root[local.0]) {
                if !uninit_at.contains(leaf.0) {
                    releases.push((leaf, ReleaseMode::Always));
                } else if maybe_at.contains(leaf.0) {
                    let next = flags.len();
                    let flag = *flags.entry(leaf).or_insert(next);
                    releases.push((leaf, ReleaseMode::IfFlag(flag)));
                }
            }
        }
    }
    releases
}

/// Analyses the cleanup of each exit, the drop flags and the escapes.
#[allow(clippy::too_many_arguments)]
pub fn analyze_cleanup(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    uninit: &[BitSet],
    maybe_init: &[BitSet],
    live: &[BitSet],
    borrows: &BorrowAnalysis,
) -> CleanupAnalysis {
    let mut result = CleanupAnalysis::default();
    let mut flags: HashMap<MovePathId, usize> = HashMap::new();
    let mut cleanups: Vec<Cleanup> = Vec::new();
    let mut ladder: Vec<(MovePathId, Vec<ReleaseMode>)> = Vec::new();
    let mut ladder_position: Option<Position> = None;
    for edge in &cfg.edges {
        let Some(exit) = edge.exit else { continue };
        // The block of error handling ends with the return of an error whose
        // cleanup is the ladder recorded for the block itself.
        if body.error_block == Some(edge.from.block) {
            continue;
        }
        let (uninit_at, maybe_at) = edge_state(body, cfg, paths, edge, uninit, maybe_init);
        let releases = releases(
            body,
            paths,
            &edge.left_scopes,
            &uninit_at,
            &maybe_at,
            &mut flags,
        );
        if exit == ExitKind::ErrorBlock {
            // The cleanup of the block of error handling is the union of the
            // cleanup of every call that may fail.
            ladder_position = Some(edge.position);
            for (leaf, mode) in releases {
                match ladder.iter_mut().find(|(place, _)| *place == leaf) {
                    Some((_, modes)) => modes.push(mode),
                    None => ladder.push((leaf, vec![mode])),
                }
            }
            continue;
        }
        if releases.is_empty() {
            continue;
        }
        cleanups.push(Cleanup {
            exit,
            point: edge.from,
            position: edge.position,
            actions: actions(body, paths, &releases),
        });
    }
    if !ladder.is_empty() {
        let actions = ladder
            .iter()
            .filter_map(|(leaf, modes)| {
                let always = modes.iter().all(|mode| *mode == ReleaseMode::Always);
                let flag = modes.iter().find_map(|mode| match mode {
                    ReleaseMode::IfFlag(flag) => Some(*flag),
                    ReleaseMode::Always => None,
                });
                let mode = if always {
                    ReleaseMode::Always
                } else {
                    ReleaseMode::IfFlag(flag?)
                };
                Some(CleanupAction {
                    place: place_name(body, &paths.paths[leaf.0].place),
                    mode,
                })
            })
            .collect();
        cleanups.push(Cleanup {
            exit: ExitKind::ErrorBlock,
            point: cfg.error_entry().unwrap_or(cfg.entry),
            position: ladder_position.unwrap_or_else(|| {
                let block = &body.blocks[cfg.entry.block.0];
                block
                    .statements
                    .first()
                    .map_or(block.terminator.position, |s| s.position)
            }),
            actions,
        });
    }
    cleanups.sort_by_key(|cleanup| cleanup.position);
    result.cleanups = cleanups;
    result.drop_flags = drop_flags(body, cfg, paths, &flags);
    result.diagnostics = check_escapes(body, cfg, live, borrows);
    result
}

fn actions(
    body: &Body,
    paths: &MovePaths,
    releases: &[(MovePathId, ReleaseMode)],
) -> Vec<CleanupAction> {
    releases
        .iter()
        .map(|(leaf, mode)| CleanupAction {
            place: place_name(body, &paths.paths[leaf.0].place),
            mode: *mode,
        })
        .collect()
}

fn drop_flags(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    flags: &HashMap<MovePathId, usize>,
) -> Vec<DropFlag> {
    let mut sorted: Vec<(MovePathId, usize)> =
        flags.iter().map(|(path, id)| (*path, *id)).collect();
    sorted.sort_by_key(|(_, id)| *id);
    sorted
        .into_iter()
        .map(|(leaf, id)| {
            let mut set_at = Vec::new();
            let mut clear_at = Vec::new();
            for &point in &cfg.points {
                let block = &body.blocks[point.block.0];
                if point.index == block.statements.len() {
                    if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind {
                        if moves_on_read(body, place) && is_at_or_above(paths, place, leaf) {
                            clear_at.push(block.terminator.position);
                        }
                    }
                    continue;
                }
                let statement = &block.statements[point.index];
                if let Some(target) = definition(&statement.kind) {
                    if is_at_or_above(paths, &target, leaf) {
                        set_at.push(statement.position);
                    }
                }
                for access in statement_accesses(&statement.kind) {
                    if access.is_move_of(body) && is_at_or_above(paths, &access.place, leaf) {
                        clear_at.push(statement.position);
                    }
                }
            }
            DropFlag {
                id,
                place: place_name(body, &paths.paths[leaf.0].place),
                set_at,
                clear_at,
            }
        })
        .collect()
}

fn is_at_or_above(paths: &MovePaths, place: &Place, leaf: MovePathId) -> bool {
    paths
        .get(place)
        .is_some_and(|path| paths.is_at_or_below(leaf, path))
}

/// Reports the borrows that escape the release of the place they borrow.
fn check_escapes(
    body: &Body,
    cfg: &Cfg,
    live: &[BitSet],
    borrows: &BorrowAnalysis,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for edge in &cfg.edges {
        let Some(exit) = edge.exit else { continue };
        let from = cfg.index_of(edge.from);
        let target = cfg.index_of(edge.to);
        let block = &body.blocks[edge.from.block.0];
        let returned_holder = match (&block.terminator.kind, exit) {
            (TerminatorKind::Return(Operand::Place(place)), ExitKind::Return)
                if place.is_plain_local() =>
            {
                Some(place.base)
            }
            _ => None,
        };
        let left = &edge.left_scopes;
        for loan in borrows.scope_at[from].clone() {
            let borrowed = &borrows.loans[loan.0];
            let released = borrowed.resolved.iter().any(|place| {
                body.locals[place.base.0].kind.needs_release()
                    && left.contains(&body.locals[place.base.0].scope)
            });
            if !released {
                continue;
            }
            let survives = |holder: LocalId| {
                if returned_holder == Some(holder) {
                    return true;
                }
                !left.contains(&body.locals[holder.0].scope)
                    && matches!(exit, ExitKind::ScopeExit | ExitKind::ErrorBlock)
                    && live[target].contains(holder.0)
            };
            if !borrows.holders[loan.0]
                .iter()
                .any(|holder| survives(*holder))
            {
                continue;
            }
            let name = place_name(body, &borrowed.place);
            let mut diagnostic = Diagnostic::new(
                DiagnosticKind::Escape,
                edge.position,
                name.clone(),
                format!("borrow of `{name}` escapes its owner"),
            );
            diagnostic = diagnostic.with_label(
                borrowed.position,
                format!("{} of `{name}` here", borrow_name(borrowed.kind)),
            );
            diagnostic = diagnostic.with_label(edge.position, "owner released here");
            if let Some(use_position) =
                crate::borrows::later_use_from(body, cfg, &borrows.holders[loan.0], target)
            {
                diagnostic = diagnostic.with_label(use_position, "borrow later used here");
            }
            diagnostics.push(diagnostic);
        }
        if exit == ExitKind::Return {
            if let TerminatorKind::Return(Operand::Borrow { place, kind }) = &block.terminator.kind
            {
                let escapes = if place.through_reference() {
                    (0..borrows.loans.len()).any(|loan| {
                        borrows.scope_at[from].contains(&LoanId(loan))
                            && borrows.loans[loan]
                                .resolved
                                .iter()
                                .any(|resolved| !body.locals[resolved.base.0].is_parameter)
                    })
                } else {
                    true
                };
                if escapes {
                    let name = place_name(body, place);
                    let mut diagnostic = Diagnostic::new(
                        DiagnosticKind::Escape,
                        edge.position,
                        name.clone(),
                        format!("borrow of `{name}` escapes its owner"),
                    );
                    diagnostic = diagnostic.with_label(
                        edge.position,
                        format!("{} of `{name}` returned here", borrow_name(*kind)),
                    );
                    diagnostics.push(diagnostic);
                }
            }
        }
    }
    diagnostics
}
