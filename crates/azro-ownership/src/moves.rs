//! Moves and definite initialization (research document 01, sections 5 and 7).
//!
//! A place is used only when it is initialized on every path that reaches the
//! use, and a place that was moved from or released is not used before a new
//! initialization. The target of an assignment receives a value and is not a
//! use, with one exception: a write into a part of an owner (`o.f = g()`,
//! `write(o.f)`) is a use of the block of the owner, which must hold a value
//! there, since the part has no storage of its own (rule D2 of decision
//! D-AZ-0142-1). A release takes a block away, and only an owner holds one,
//! released as a whole: a release of a part of an owner (`release(o.f)`) is
//! refused, and so is a release of a place that holds no block (a place
//! through a reference, a copied local, a reference) (AZ-0147). The checks
//! read the three initialization dataflows at the entry of each point; they
//! change nothing in the body.

use crate::access::{
    definition, holds_a_block, place_name, statement_accesses, terminator_accesses,
};
use crate::cfg::{Cfg, Point};
use crate::dataflow::BitSet;
use crate::diagnostics::{Diagnostic, DiagnosticKind};
use crate::facts::{Body, Place, Position, StatementKind, TerminatorKind};
use crate::move_paths::{MovePathId, MovePaths};
use std::collections::VecDeque;

/// A move out of a place, as the side table of moves records it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MoveOut {
    /// The place moved from, by its name in the source.
    pub place: String,
    pub point: Point,
    pub position: Position,
    /// What the statement does: `move`, `release`, `call argument`, ...
    pub role: &'static str,
}

/// The state of initialization at the entry of a point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitState {
    pub point: Point,
    /// The places that may be uninitialized there.
    pub maybe_uninitialized: Vec<String>,
    /// The places that were initialized and then moved or released.
    pub moved: Vec<String>,
}

/// The result of the checks on moves and initialization.
#[derive(Debug, Default)]
pub struct MoveAnalysis {
    pub diagnostics: Vec<Diagnostic>,
    pub moves: Vec<MoveOut>,
    pub init_states: Vec<InitState>,
    /// The assignments to a place that may still hold a value: the old value
    /// is released first, which is a move out for the loans.
    pub implicit_releases: Vec<(Point, Place)>,
}

/// The points from which each point is reachable, as booleans per point.
pub fn point_reachability(cfg: &Cfg) -> Vec<Vec<bool>> {
    let count = cfg.points.len();
    let mut reaches = vec![vec![false; count]; count];
    for start in 0..count {
        let mut stack = vec![start];
        reaches[start][start] = true;
        while let Some(current) = stack.pop() {
            for &edge in &cfg.out_edges[current] {
                let next = cfg.index_of(cfg.edges[edge].to);
                if !reaches[start][next] {
                    reaches[start][next] = true;
                    stack.push(next);
                }
            }
        }
    }
    reaches
}

#[derive(Clone)]
struct MoveAt {
    index: usize,
    position: Position,
    role: &'static str,
}

/// Checks the moves and the initialization of every reachable point.
pub fn check_moves(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    uninit: &[BitSet],
    ever: &[BitSet],
    maybe_init: &[BitSet],
) -> MoveAnalysis {
    let reaches = point_reachability(cfg);
    let mut moves_at: Vec<Vec<MoveAt>> = vec![Vec::new(); paths.paths.len()];
    let mut init_points: Vec<Vec<Point>> = vec![Vec::new(); paths.paths.len()];
    let mut result = MoveAnalysis::default();
    for (index, &point) in cfg.points.iter().enumerate() {
        let block = &body.blocks[point.block.0];
        let terminator = point.index == block.statements.len();
        let kind = (!terminator).then(|| &block.statements[point.index].kind);
        let position = if terminator {
            block.terminator.position
        } else {
            block.statements[point.index].position
        };
        let accesses = match kind {
            Some(kind) => statement_accesses(kind),
            None => terminator_accesses(&block.terminator.kind),
        };
        // A release takes a block away, and only an owner holds one, released
        // as a whole. A place that holds no block is refused with the cause
        // named: a place through a reference (the storage belongs to the
        // borrowed place), a copied local or a reference. A release of a part
        // of an owner is refused too (AZ-0147): a part has no storage of its
        // own outside the block of its owner, so there is nothing to release;
        // the statement records no move and no release.
        if let Some(StatementKind::Release { place }) = kind {
            let name = place_name(body, place);
            if !holds_a_block(body, place) {
                let cause = if place.through_reference() {
                    "a place reached through a reference holds no block of its own".to_string()
                } else {
                    format!("`{name}` holds no block, only an owner is released")
                };
                result.diagnostics.push(Diagnostic::new(
                    DiagnosticKind::Access,
                    position,
                    name.clone(),
                    format!("release of `{name}`: {cause}"),
                ));
                continue;
            }
            if !place.is_plain_local() {
                let owner = place_name(body, &Place::local(place.base));
                result.diagnostics.push(Diagnostic::new(
                    DiagnosticKind::Access,
                    position,
                    name.clone(),
                    format!("release of a part of `{owner}`: `{name}` is released with `{owner}`"),
                ));
                continue;
            }
        }
        if let Some(target) = kind.and_then(|kind| definition(kind)) {
            if let Some(path) = paths.get(&target) {
                for below in paths.descendants_or_self(path) {
                    init_points[below.0].push(point);
                }
            }
        }
        for access in &accesses {
            if access.is_move_of(body) {
                if let Some(path) = paths.get(&access.place) {
                    moves_at[path.0].push(MoveAt {
                        index,
                        position,
                        role: access.role,
                    });
                }
                result.moves.push(MoveOut {
                    place: place_name(body, &access.place),
                    point,
                    position,
                    role: access.role,
                });
            }
        }

        // The old value of a place that receives a new value is released first.
        if let Some(target) = kind.and_then(|kind| definition(kind)) {
            if let Some(path) = paths.get(&target) {
                if body.locals[target.base.0].kind.needs_release()
                    && maybe_init[index].contains(path.0)
                {
                    result.implicit_releases.push((point, target.clone()));
                }
            }
        }

        for access in &accesses {
            let assigned = kind
                .and_then(definition)
                .is_some_and(|target| target == access.place);
            // A write into a part of an owner (`o.f = g()`, by `Init`, `Copy`,
            // `Move` or `Write`) is a use of the block of the owner (rule D2
            // of decision D-AZ-0142-1), as the model of the release at the
            // last use reads it: the block must hold a value, and the check
            // names the owner. Otherwise the owner would be written through
            // a block never allocated, or released already.
            let owner_block = access.kind == crate::access::AccessKind::Write
                && !access.place.through_reference()
                && !access.place.is_plain_local()
                && body.locals[access.place.base.0].kind.needs_release();
            // The target of an assignment receives a value; it is not a use.
            if assigned && !owner_block {
                continue;
            }
            let name = place_name(body, &access.place);
            let root = if access.place.through_reference() {
                // The reference itself must hold a value.
                Some(paths.root[access.place.base.0])
            } else {
                paths.get(&access.place)
            };
            let Some(path) = root else { continue };
            // The owner of the block a write goes into, checked first: its
            // name, its path, and the part written.
            let block = owner_block.then(|| {
                (
                    place_name(body, &Place::local(access.place.base)),
                    paths.root[access.place.base.0],
                    name.clone(),
                )
            });
            // A plain write then checks the part itself, as a read would.
            let part = (!assigned).then_some((name.clone(), path, name.clone()));
            let mut reported = false;
            for (name, path, written) in block.into_iter().chain(part) {
                // A place that may be uninitialized was moved or released
                // when it was initialized once and holds no value on any
                // path; it was never initialized, or not on every path,
                // otherwise.
                let moved = ever[index].contains(path.0) && !maybe_init[index].contains(path.0);
                if !uninit[index].contains(path.0) {
                    continue;
                }
                reported = true;
                if moved {
                    let moved = last_move_reaching(paths, &moves_at, &reaches, path, index);
                    let role = access.role;
                    let released =
                        role == "release" || moved.as_ref().is_some_and(|m| m.role == "release");
                    let diagnostic = match (access.kind, role) {
                        (crate::access::AccessKind::MoveOut, "release") => {
                            let mut diagnostic = Diagnostic::new(
                                DiagnosticKind::MoveTwice,
                                position,
                                name.clone(),
                                format!("second release of `{name}`"),
                            );
                            if let Some(moved) = &moved {
                                diagnostic = diagnostic
                                    .with_label(moved.position, format!("`{name}` released here"));
                            }
                            diagnostic
                        }
                        (crate::access::AccessKind::MoveOut, _) if !released => {
                            let mut diagnostic = Diagnostic::new(
                                DiagnosticKind::MoveTwice,
                                position,
                                name.clone(),
                                format!("second move of `{name}`"),
                            );
                            if let Some(moved) = &moved {
                                diagnostic =
                                    diagnostic.with_label(moved.position, "first move here");
                            }
                            diagnostic
                        }
                        _ => {
                            // A write into a part of an owner uses the owner.
                            let message = if written == name {
                                format!("use of moved value `{name}`")
                            } else {
                                format!("write into `{written}` uses moved value `{name}`")
                            };
                            let mut diagnostic = Diagnostic::new(
                                DiagnosticKind::Moved,
                                position,
                                name.clone(),
                                message,
                            );
                            if let Some(moved) = &moved {
                                let text = if released {
                                    format!("`{name}` released here")
                                } else {
                                    "value moved here".to_string()
                                };
                                diagnostic = diagnostic.with_label(moved.position, text);
                            }
                            diagnostic
                        }
                    };
                    result.diagnostics.push(diagnostic);
                } else {
                    let message = if written == name {
                        format!("`{name}` is not initialized on every path")
                    } else {
                        format!("write into `{written}`: `{name}` is not initialized on every path")
                    };
                    let mut diagnostic = Diagnostic::new(
                        DiagnosticKind::Uninitialized,
                        position,
                        name.clone(),
                        message,
                    );
                    if let Some(branch) = skipping_branch(
                        body,
                        cfg,
                        paths,
                        uninit,
                        ever,
                        &init_points,
                        &reaches,
                        path,
                        index,
                    ) {
                        diagnostic =
                            diagnostic.with_label(branch, "path that skips the initialization");
                    }
                    result.diagnostics.push(diagnostic);
                }
                break;
            }
            if reported {
                continue;
            }
            if access.kind == crate::access::AccessKind::Write {
                continue;
            }
            // A use of the whole place needs every part of it.
            for below in paths.strict_descendants(path) {
                if !uninit[index].contains(below.0) {
                    continue;
                }
                let part = place_name(body, &paths.paths[below.0].place);
                if ever[index].contains(below.0) && !maybe_init[index].contains(below.0) {
                    let moved = last_move_reaching(paths, &moves_at, &reaches, below, index);
                    let mut diagnostic = Diagnostic::new(
                        DiagnosticKind::Moved,
                        position,
                        name.clone(),
                        format!("use of `{name}` whose part `{part}` was moved"),
                    );
                    if let Some(moved) = &moved {
                        diagnostic = diagnostic.with_label(moved.position, "value moved here");
                    }
                    result.diagnostics.push(diagnostic);
                } else {
                    let mut diagnostic = Diagnostic::new(
                        DiagnosticKind::Uninitialized,
                        position,
                        name.clone(),
                        format!(
                            "`{name}` is not initialized on every path: its part `{part}` is not initialized"
                        ),
                    );
                    if let Some(branch) = skipping_branch(
                        body,
                        cfg,
                        paths,
                        uninit,
                        ever,
                        &init_points,
                        &reaches,
                        below,
                        index,
                    ) {
                        diagnostic =
                            diagnostic.with_label(branch, "path that skips the initialization");
                    }
                    result.diagnostics.push(diagnostic);
                }
                break;
            }
        }
    }
    result
}

/// The state of initialization at the entry of each reachable point, as the
/// side table of the analysis publishes it: the places that may be
/// uninitialized and the places that were initialized and then moved or
/// released. With the tables of the second pass, a leaf is "moved" after its
/// last-use site.
pub fn init_states(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    uninit: &[BitSet],
    ever: &[BitSet],
) -> Vec<InitState> {
    let mut states = Vec::with_capacity(cfg.points.len());
    for (index, &point) in cfg.points.iter().enumerate() {
        let mut state = InitState {
            point,
            maybe_uninitialized: Vec::new(),
            moved: Vec::new(),
        };
        for (path_index, path) in paths.paths.iter().enumerate() {
            if uninit[index].contains(path_index) {
                let name = place_name(body, &path.place);
                if ever[index].contains(path_index) {
                    state.moved.push(name);
                } else {
                    state.maybe_uninitialized.push(name);
                }
            }
        }
        states.push(state);
    }
    states
}

/// The move of `path` or of one of its ancestors that reaches the use, the
/// closest one in the order of the points.
fn last_move_reaching(
    paths: &MovePaths,
    moves_at: &[Vec<MoveAt>],
    reaches: &[Vec<bool>],
    path: MovePathId,
    use_index: usize,
) -> Option<MoveAt> {
    let mut best: Option<(usize, MoveAt)> = None;
    for ancestor in paths.ancestors_or_self(path) {
        for moved in &moves_at[ancestor.0] {
            let index = moved.index;
            if index != use_index
                && reaches[index][use_index]
                && best
                    .as_ref()
                    .is_none_or(|(best_index, _)| index > *best_index)
            {
                best = Some((index, moved.clone()));
            }
        }
    }
    best.map(|(_, moved)| moved)
}

/// The position of the branch whose one path skips the initialization of
/// `path` and whose other path initializes it, the closest one to the use.
fn skipping_branch(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    uninit: &[BitSet],
    ever: &[BitSet],
    init_points: &[Vec<Point>],
    reaches: &[Vec<bool>],
    path: MovePathId,
    use_index: usize,
) -> Option<Position> {
    let mut queue = VecDeque::from([use_index]);
    let mut visited = vec![false; cfg.points.len()];
    visited[use_index] = true;
    while let Some(index) = queue.pop_front() {
        let point = cfg.points[index];
        let block = &body.blocks[point.block.0];
        let assigns = if point.index == block.statements.len() {
            false
        } else {
            definition(&block.statements[point.index].kind)
                .is_some_and(|target| paths.get(&target) == Some(path))
        };
        if index != use_index && assigns {
            continue;
        }
        let is_branch = point.index == block.statements.len()
            && matches!(block.terminator.kind, TerminatorKind::Branch { .. });
        if is_branch {
            let initializes = paths.ancestors_or_self(path).iter().any(|ancestor| {
                init_points[ancestor.0]
                    .iter()
                    .any(|init| reaches[index][cfg.index_of(*init)])
            });
            if initializes {
                return Some(block.terminator.position);
            }
        }
        for &(edge, _) in &cfg.predecessors[index] {
            let from = cfg.index_of(cfg.edges[edge].from);
            if visited[from] {
                continue;
            }
            let never_initialized = uninit[from].contains(path.0) && !ever[from].contains(path.0);
            if never_initialized {
                visited[from] = true;
                queue.push_back(from);
            }
        }
    }
    None
}
