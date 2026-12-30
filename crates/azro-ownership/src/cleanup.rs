//! The releases and the drop flags (research document 03, sections 3, 6 and
//! 7; decision D-AZ-0142-1 for the release at the last use).
//!
//! Every owner is released exactly once per initialization on each path. An
//! owner of a handle is released on each exit of its scope: before a return,
//! before the return of an error, in the block of error handling and on each
//! jump that leaves the scope. An owner of pure memory is released after its
//! last use on each path ([`LastUseRelease`]), and on an exit only when it
//! still holds a value there: the cleanup of the exits reads the
//! initialization tables of a second pass in which every site is a move out.
//! At every release point the mode is read from the two initialization tables
//! by the same three cases ([`release_condition`]): unconditional when the
//! owner holds a value on every path that reaches the point, guarded by a
//! drop flag when some paths hold a value and others do not, and no release
//! when no path does. The analysis records the releases in side tables; it
//! never changes the body. The walk of the exits reports the borrows that
//! escape their owner, and the walk of the sites reports none: it is the
//! invariant that binds the liveness through the loans to the sites.
//!
//! One release per owner per release point. The tables name leaves, since a
//! leaf is initialized, moved and flagged on its own; the entries of one
//! table that name leaves of one owner at one point form one release of the
//! block of that owner, which every reader of the tables executes as one:
//! unconditional when one of the entries is [`ReleaseMode::Always`],
//! otherwise under the drop flags of those leaves, the first that is set,
//! and the release clears every one of them. A leaf holds a value only
//! inside the block of its owner, so the block exists on a path exactly
//! when one of its leaves does (the counterexample X4 of the review
//! VERIFY-19), or when the owner itself does: a leaf that moves out empties
//! that leaf alone, and an owner whose every named leaf moved out still
//! holds its block, which a release point then names by the owner itself
//! (AZ-0147, [`released_paths`]). The owner itself is named as well when
//! its leaves hold a value on some paths and not on others because they
//! moved out: on the paths where none does the block still exists, and no
//! flag of a leaf is set there (O2 of the review VERIFY-35). The entry of
//! the owner makes the release unconditional when the block exists on every
//! path, and otherwise guards it by the drop flag of the owner, which the
//! moves of its leaves do not clear.
//!
//! The block of error handling releases the owners of every call that may
//! fail with one table, its ladder. A path the ladder names is released
//! unconditionally only when every error edge that reaches the block
//! releases it so, since the table runs on each of them; a path that some
//! edge does not hold is released under its drop flag, clear on that edge
//! ([`ladder_mode`]).
//!
//! The drop flag of a path of an owner parameter is set on entry to the
//! function ([`CleanupAnalysis::flags_on_entry`]): a parameter holds its
//! block from the entry, as an initialization as a whole marks every path of
//! it, and no statement of the body initializes it. A flag that no definition
//! sets would never be set, and a release guarded by it would release nothing
//! on the paths that keep the block: an owner parameter dead on one arm of a
//! branch leaked on the other arm (AZ-0147).

use crate::access::{definition, moves_on_read, place_name, statement_accesses};
use crate::borrows::{BorrowAnalysis, LoanId};
use crate::cfg::{Cfg, Edge, ExitKind, Point};
use crate::dataflow::BitSet;
use crate::diagnostics::{Diagnostic, DiagnosticKind, borrow_name};
use crate::facts::{
    BlockId, Body, BorrowKind, LocalId, Operand, Place, Position, ReleaseEffect, ScopeId,
    Statement, StatementKind, TerminatorKind,
};
use crate::move_paths::{MovePathId, MovePaths};
use std::collections::HashMap;

/// How a release is done at a release point: an exit, a last-use site of an
/// owner of pure memory, or an assignment that releases the old value of its
/// target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseMode {
    /// The owner holds a value on every path that reaches the release point.
    Always,
    /// The owner holds a value on some paths only: the release runs when the
    /// drop flag with this index is set; on a path without an allocation the
    /// flag is clear and nothing is released.
    IfFlag(usize),
}

/// One release of the cleanup of an exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CleanupAction {
    /// The owner released.
    pub local: LocalId,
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

/// One release of an owner of pure memory at its last use (rule D5 of
/// decision D-AZ-0142-1): the release runs at `point`, the entry of the
/// point that follows the last use, before the statement or the terminator
/// of that point. The lowering emits the release of today (one call to the
/// service that releases the block) with the mode: nothing guarded for
/// [`ReleaseMode::Always`], a test of the drop flag for
/// [`ReleaseMode::IfFlag`], which clears the flag. Several leaves of one
/// owner at one point form one release of that owner, as the actions of a
/// cleanup do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LastUseRelease {
    /// The owner released.
    pub local: LocalId,
    /// The leaf place released, by its name in the source, as the cleanup of
    /// an exit names it.
    pub place: String,
    /// The point of the site: the entry of the point after the last use.
    pub point: crate::cfg::Point,
    /// The position of the statement after which the release runs.
    pub position: Position,
    /// The position of the statement that may fail whose entry is the point
    /// of the site (AZ-0145, A8): the owner is dead entering it, so the
    /// release runs before that statement, before its error edge leaves, and
    /// never after the operation that may fail. `None` at every other site.
    pub before_raise: Option<Position>,
    /// The release runs at the entry of the terminator of the block of
    /// `point` (AZ-0145, A8; C1 of the review VERIFY-64): the block of the
    /// site holds no statement that may fail after it and no new definition
    /// of the owner, and one of the blocks it reaches holds a statement that
    /// may fail before one defines the owner. The owner is dead on every
    /// outgoing path, so the release precedes the error edge of each of
    /// them; a site after the join would follow the operation that may
    /// fail. `point` is that entry of the terminator, and `position` stays
    /// the one of the last use.
    pub at_terminator: bool,
    pub mode: ReleaseMode,
}

/// An assignment that releases the old value of its target before it stores
/// the new one (`a = alloc` while `a` holds a value on some path). The
/// tables of the analysis are read after the last-use sites, so an owner
/// released at a site is not released again by the assignment that follows
/// the site. The lowering emits the release under the mode, then stores the
/// new value and sets the flag when the leaf has one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplicitRelease {
    /// The owner released.
    pub local: LocalId,
    /// The leaf place released, by its name in the source.
    pub place: String,
    /// The point of the assignment.
    pub point: crate::cfg::Point,
    /// The position of the assignment.
    pub position: Position,
    pub mode: ReleaseMode,
}

/// A drop flag: whether a place holds a value on the path that reached a
/// release point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DropFlag {
    pub id: usize,
    /// The owner whose leaf the flag tracks.
    pub local: LocalId,
    pub place: String,
    /// The positions where the flag is set: the initializations of the
    /// place or of a place that contains it. A flag of an owner parameter is
    /// set on entry to the function as well, which no position names:
    /// [`crate::Analysis::flags_on_entry`] lists it.
    pub set_at: Vec<Position>,
    /// The positions where the flag is cleared: the moves, the releases and
    /// the last-use releases of the place or of a place that contains it,
    /// and the cleanup of every exit other than the block of error handling
    /// that names the place.
    pub clear_at: Vec<Position>,
}

/// Whether an owner holds a value at a release point on every path or on
/// some paths only: the mode of a release before its drop flag is known.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseCondition {
    /// The owner holds a value on every path that reaches the point.
    Always,
    /// The owner holds a value on some paths only: the release runs under
    /// the drop flag of the leaf.
    IfFlag,
}

/// A last-use site of an owner of pure memory before its drop flag is
/// known (rule R2): the leaf released, the owner, the point of the site, the
/// position of the last use and the condition of the release.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Site {
    pub leaf: MovePathId,
    pub local: LocalId,
    /// The point of the site: the entry of the point after the last use.
    pub point: Point,
    /// The position of the statement after which the release runs.
    pub position: Position,
    /// The position of the statement that may fail at whose entry the site
    /// lies ([`LastUseRelease::before_raise`]).
    pub before_raise: Option<Position>,
    /// Whether the release runs at the entry of the terminator of the block
    /// of the site ([`LastUseRelease::at_terminator`]).
    pub at_terminator: bool,
    pub condition: ReleaseCondition,
}

/// The three cases of a release point (rule D5m of decision D-AZ-0142-1),
/// applied to a leaf and the two initialization tables at the point: the
/// owner holds a value on every path ([`ReleaseCondition::Always`]), or on
/// some paths only ([`ReleaseCondition::IfFlag`], under the one drop flag of
/// the leaf), or on none, and then there is no release.
fn release_condition(
    uninit_at: &BitSet,
    maybe_at: &BitSet,
    leaf: MovePathId,
) -> Option<ReleaseCondition> {
    if !uninit_at.contains(leaf.0) {
        Some(ReleaseCondition::Always)
    } else if maybe_at.contains(leaf.0) {
        Some(ReleaseCondition::IfFlag)
    } else {
        None
    }
}

/// The owners a statement of `body` moves a leaf out of.
///
/// A leaf holds a value only after its owner was initialized as a whole (a
/// write into a part of an owner that holds no block is refused), and it
/// holds none while its owner still holds its block only after a move out of
/// that leaf: a leaf that moves out empties that leaf alone. So on a path
/// where the owner holds its block and no leaf holds a value, a leaf of the
/// owner moved out somewhere on that path. An owner no statement moves a
/// leaf out of has no such path, whatever its tables say at a point where
/// paths meet ([`released_paths`]).
fn owners_with_a_leaf_moved_out(body: &Body) -> Vec<bool> {
    let mut moved = vec![false; body.locals.len()];
    let mut record = |place: &Place| {
        if !place.is_plain_local() && body.locals[place.base.0].kind.needs_release() {
            moved[place.base.0] = true;
        }
    };
    for block in &body.blocks {
        for statement in &block.statements {
            for access in statement_accesses(&statement.kind) {
                if access.is_move_of(body) {
                    record(&access.place);
                }
            }
        }
        if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind
            && moves_on_read(body, place)
        {
            record(place);
        }
    }
    moved
}

/// The paths a release point names for an owner, each with the condition of
/// its release: the leaves of the owner that may hold a value there, and the
/// owner itself when no leaf holds a value on every path while its block may
/// exist (AZ-0147; O2 of the review VERIFY-35).
///
/// The block of an owner exists on a path as long as the owner was
/// initialized as a whole and was not moved or released as a whole: a leaf
/// that moves out (`x = move rec.a`) empties that leaf alone, and an owner
/// whose every named leaf moved out still holds its block. The tables of the
/// analysis say so at the path of the owner itself, which an initialization
/// as a whole marks and a move or a release as a whole clears, while its
/// leaves are marked and cleared one by one. The tables name leaves, since a
/// leaf is initialized, moved and flagged on its own. An owner without a
/// part is its own leaf, and the two cases coincide.
///
/// The leaves release the block on a path exactly when one of them holds a
/// value there. The owner itself is named when that leaves a path on which
/// its block may exist: when no leaf may hold a value there, and when no leaf
/// holds one on every path although a leaf of the owner moves out in the
/// body (`leaf_moved_out`). The second case is the one the tables cannot
/// tell apart at a point where paths meet: a leaf that holds a value on some
/// paths and not on others was moved out on some of them, where the owner
/// still holds its block, or the owner was never initialized on some of them.
/// Only a move out of a leaf makes the first (AZ-0147,
/// [`owners_with_a_leaf_moved_out`]). An owner whose leaves moved out on one
/// arm of a branch leaked its block on that arm: no leaf held a value there,
/// so no flag of a leaf was set, while the block still existed (O2, for an
/// owner of a handle, which has no last-use site; and for an owner of pure
/// memory when a later branch keeps the owner live past its last move). The
/// entry of the owner itself releases the block unconditionally when it
/// exists on every path, and otherwise under the drop flag of the owner,
/// which its initialization as a whole sets, a move or a release as a whole
/// clears and the moves of its leaves do not clear.
fn released_paths(
    paths: &MovePaths,
    local: LocalId,
    leaf_moved_out: bool,
    uninit_at: &BitSet,
    maybe_at: &BitSet,
) -> Vec<(MovePathId, ReleaseCondition)> {
    let root = paths.root[local.0];
    let mut released: Vec<(MovePathId, ReleaseCondition)> = paths
        .leaves(root)
        .into_iter()
        .filter_map(|leaf| release_condition(uninit_at, maybe_at, leaf).map(|c| (leaf, c)))
        .collect();
    let Some(condition) = release_condition(uninit_at, maybe_at, root) else {
        return released;
    };
    let named = released.iter().any(|(path, _)| *path == root);
    let no_leaf_on_every_path = released
        .iter()
        .all(|(_, condition)| *condition == ReleaseCondition::IfFlag);
    // An owner without a part is its own leaf: it is named already.
    if !named && (released.is_empty() || (leaf_moved_out && no_leaf_on_every_path)) {
        released.push((root, condition));
    }
    released
}

/// The position of the statement of `point`, or of its terminator.
fn position_at(body: &Body, point: Point) -> Position {
    let block = &body.blocks[point.block.0];
    block
        .statements
        .get(point.index)
        .map_or(block.terminator.position, |statement| statement.position)
}

/// The last-use sites of the owners of pure memory (rules D5 and D5m): a
/// point `Q` is a site of an owner `o` when `Q` follows a statement `P` of
/// the same block, `o` is live-in at `P` or `P` defines `o`, `o` is not
/// live-in at `Q`, and the block of `o` may exist at `Q`. The condition of
/// each site is read from the tables of the first pass at `Q`, which are
/// exact there: an owner is dead at every point after a site, so a later use
/// on the same path needs a new initialization, which is later than the
/// site. A site names a leaf of its owner that may hold a value at `Q`, or
/// the owner itself when none does while its block may exist
/// ([`released_paths`]): an owner whose last leaf moved out is released right
/// after that move, unconditionally, since the move needs the block on every
/// path that reaches it. The sites are in the order of the points, then of
/// the owners.
///
/// A site precedes every statement that may fail that follows it (A8,
/// AZ-0145): the first one in the rest of its block, before a new definition
/// of the owner, is the one its release precedes ([`LastUseRelease::before_raise`]);
/// when the rest of the block holds none, a statement that may fail in a
/// block the block of the site reaches moves the release to the entry of its
/// terminator ([`LastUseRelease::at_terminator`]; C1 of the review VERIFY-64:
/// a conditional expression or a short-circuit operand of the statement of
/// the last use raised after the join, and the owner was released after
/// it). A new definition of the owner in the rest of the block keeps the
/// site where it is: it releases the value the definition replaces.
pub fn last_use_sites(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    owner_live: &[BitSet],
    uninit: &[BitSet],
    maybe_init: &[BitSet],
) -> Vec<Site> {
    let moved_out = owners_with_a_leaf_moved_out(body);
    let mut sites = Vec::new();
    for (index, &point) in cfg.points.iter().enumerate() {
        // A site lies at `P + 1` inside a block, never at the entry of a
        // block: a passage from live to dead that crosses an edge into a
        // block without a statement is released by the next exit.
        if point.index == 0 {
            continue;
        }
        let block = &body.blocks[point.block.0];
        let previous = Point {
            block: point.block,
            index: point.index - 1,
        };
        let defines = definition(&block.statements[previous.index].kind)
            .filter(Place::is_plain_local)
            .map(|target| target.base);
        let live_before = &owner_live[cfg.index_of(previous)];
        for (local, owner) in body.locals.iter().enumerate() {
            if !(owner.kind.needs_release() && owner.release == ReleaseEffect::Free) {
                continue;
            }
            let local = LocalId(local);
            if !(live_before.contains(local.0) || defines == Some(local)) {
                continue;
            }
            if owner_live[index].contains(local.0) {
                continue;
            }
            for (leaf, condition) in released_paths(
                paths,
                local,
                moved_out[local.0],
                &uninit[index],
                &maybe_init[index],
            ) {
                // The first statement at or after the point of the site, in
                // its block, that may fail: the owner is dead from the site to
                // it, so its release runs before that statement, ahead of its
                // error edge (A8; the leak of a last use before a division of
                // the same statement, TYPES-20). A definition of the owner
                // ends the search: it releases the old value itself.
                let statements = &block.statements;
                let defines_owner = |statement: &Statement| {
                    definition(&statement.kind).is_some_and(|target| target.base == local)
                };
                let before_raise = statements[point.index..]
                    .iter()
                    .take_while(|statement| !defines_owner(statement))
                    .find(|statement| statement.kind.can_fail())
                    .map(|statement| statement.position);
                // No statement that may fail in the rest of the block: the
                // release moves to the entry of the terminator when the block
                // continues and a statement that may fail lies in a block it
                // reaches, before a definition of the owner ends that path.
                let at_terminator = before_raise.is_none()
                    && !statements[point.index..].iter().any(defines_owner)
                    && raises_ahead(body, point.block, local);
                sites.push(Site {
                    leaf,
                    local,
                    point: if at_terminator {
                        Point {
                            block: point.block,
                            index: statements.len(),
                        }
                    } else {
                        point
                    },
                    position: position_at(body, previous),
                    before_raise,
                    at_terminator,
                    condition,
                });
            }
        }
    }
    sites
}

/// Whether a statement that may fail lies in a block reachable from `block`
/// through its successors, before a path defines `owner`: the path that
/// defines it ends there, since the definition replaces the value the site
/// releases. The block of error handling is never a successor: an error edge
/// is not a path of the ordinary flow.
fn raises_ahead(body: &Body, block: BlockId, owner: LocalId) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut pending = body.successors(block);
    'walk: while let Some(current) = pending.pop() {
        if seen[current.0] {
            continue;
        }
        seen[current.0] = true;
        for statement in &body.blocks[current.0].statements {
            if definition(&statement.kind).is_some_and(|target| target.base == owner) {
                continue 'walk;
            }
            if statement.kind.can_fail() {
                return true;
            }
        }
        pending.extend(body.successors(current));
    }
    false
}

/// The result of the analysis of the cleanup.
#[derive(Debug, Default)]
pub struct CleanupAnalysis {
    pub cleanups: Vec<Cleanup>,
    pub drop_flags: Vec<DropFlag>,
    /// The drop flags set on entry to the function, by their index in
    /// `drop_flags`: those of the owner parameters.
    pub flags_on_entry: Vec<usize>,
    pub diagnostics: Vec<Diagnostic>,
    /// The last-use release sites of the owners of pure memory, in the order
    /// of the points, then of the owners.
    pub last_use_releases: Vec<LastUseRelease>,
    /// The assignments that release the old value of their target, with the
    /// mode of that release.
    pub implicit_releases: Vec<ImplicitRelease>,
}

/// Marks every path at or below `path` uninitialized: its value left the
/// place before the exit.
fn moved_out(paths: &MovePaths, path: MovePathId, uninit_at: &mut BitSet, maybe_at: &mut BitSet) {
    for below in paths.descendants_or_self(path) {
        uninit_at.set(below.0);
        maybe_at.clear(below.0);
    }
}

/// The state of initialization at an exit, after the value of a return has
/// left its place, and after the old value of the target of an allocation
/// that may fail was released.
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
    let block = &body.blocks[edge.from.block.0];
    if edge.exit == Some(ExitKind::Return) {
        if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind
            && moves_on_read(body, place)
            && let Some(path) = paths.get(place)
        {
            moved_out(paths, path, &mut uninit_at, &mut maybe_at);
        }
    }
    // The error edge of an allocation that may fail (AZ-0145, the error edges
    // of an allocation; F3 of the findings of BACKEND-66): the lowering
    // releases the old value of the target before it calls the service, and
    // the service writes the new address into the slot of the owner on
    // success alone. So on that edge the target holds no value, although the
    // tables at the point of the statement still say it does: its path is
    // marked uninitialized here, as a move out of it. The ladder then never
    // names the target for this edge, and releases it under its drop flag
    // when another edge does: the flag is clear on this edge, since the
    // release of the old value clears it ([`drop_flags`]). An unconditional
    // rung would release the slot of the owner, which names a block released
    // already, or no block.
    if edge.exit == Some(ExitKind::ErrorBlock)
        && let Some(statement) = block.statements.get(edge.from.index)
        && let StatementKind::Init {
            target,
            can_fail: true,
        } = &statement.kind
        && let Some(path) = paths.get(target)
    {
        moved_out(paths, path, &mut uninit_at, &mut maybe_at);
    }
    (uninit_at, maybe_at)
}

/// The leaf places of the owners declared in the scopes an exit leaves, in
/// the order of the cleanup: innermost scope first, reverse order of
/// declaration, with the mode of their release. An owner none of whose
/// leaves holds a value while its block may still exist is released by an
/// entry that names the owner itself ([`released_paths`]).
fn releases(
    body: &Body,
    paths: &MovePaths,
    left: &[ScopeId],
    moved_out: &[bool],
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
            for (path, condition) in
                released_paths(paths, local, moved_out[local.0], uninit_at, maybe_at)
            {
                let Some((_, mode)) = mode_of(condition, path, flags) else {
                    continue;
                };
                releases.push((path, mode));
            }
        }
    }
    releases
}

/// The mode of the release of a path at a release point: the drop flag of
/// the path created on the first release that needs it, so that a path has
/// at most one flag whether it is read at an exit, at a site, at an
/// assignment or at several of them.
fn mode_of(
    condition: ReleaseCondition,
    path: MovePathId,
    flags: &mut HashMap<MovePathId, usize>,
) -> Option<(MovePathId, ReleaseMode)> {
    let mode = match condition {
        ReleaseCondition::Always => ReleaseMode::Always,
        ReleaseCondition::IfFlag => {
            let next = flags.len();
            ReleaseMode::IfFlag(*flags.entry(path).or_insert(next))
        }
    };
    Some((path, mode))
}

/// Analyses the releases: the last-use sites and their drop flags first
/// (rule R2), then the assignments that release the old value of their
/// target, then the cleanup of each exit, and the escapes.
///
/// `uninit` and `maybe_init` are the tables of the second pass, where every
/// site of `sites` is a move out; `assignments` are the assignments that may
/// release the old value of their target in the first pass, as
/// [`crate::moves::check_moves`] records them.
#[allow(clippy::too_many_arguments)]
pub fn analyze_cleanup(
    body: &Body,
    cfg: &Cfg,
    paths: &MovePaths,
    uninit: &[BitSet],
    maybe_init: &[BitSet],
    live: &[BitSet],
    borrows: &BorrowAnalysis,
    sites: &[Site],
    assignments: &[(Point, Place)],
) -> CleanupAnalysis {
    let mut result = CleanupAnalysis::default();
    let mut flags: HashMap<MovePathId, usize> = HashMap::new();
    // The sites create the drop flags they read; their condition is the one
    // the first pass decided (rule D5m), not one read from the tables of the
    // second pass, where every site has moved its leaf out.
    for site in sites {
        let mode = match site.condition {
            ReleaseCondition::Always => ReleaseMode::Always,
            ReleaseCondition::IfFlag => {
                let next = flags.len();
                ReleaseMode::IfFlag(*flags.entry(site.leaf).or_insert(next))
            }
        };
        result.last_use_releases.push(LastUseRelease {
            local: site.local,
            place: place_name(body, &paths.paths[site.leaf.0].place),
            point: site.point,
            position: site.position,
            before_raise: site.before_raise,
            at_terminator: site.at_terminator,
            mode,
        });
    }
    // Whether a leaf of each owner moves out in the body: the second case
    // of the owner itself at a release point ([`released_paths`]).
    let moved_out = owners_with_a_leaf_moved_out(body);
    // An assignment releases the old value of its target when the target
    // still holds one after the sites (the tables of the second pass). The
    // element type of an owner of pure memory has no release (rule D1): an
    // assignment into a part of such an owner releases no old value, the
    // block is released as a whole by a whole assignment, a site or an exit.
    // A whole assignment names the paths of the owner that may hold a value
    // there, the owner itself when none of its leaves does while its block
    // may still exist ([`released_paths`]), as a site does: an owner whose
    // named leaf moved out may stay live after the move (another path still
    // uses it), so no site follows the move, and the assignment that then
    // overwrites it is the only release of its block (VERIFY-23, F1). A part
    // of a handle owner releases the old value of that part alone: the leaves
    // of the part.
    for &(point, ref target) in assignments {
        let index = cfg.index_of(point);
        let Some(path) = paths.get(target) else {
            continue;
        };
        if body.locals[target.base.0].release == ReleaseEffect::Free && !target.is_plain_local() {
            continue;
        }
        let released = if target.is_plain_local() {
            released_paths(
                paths,
                target.base,
                moved_out[target.base.0],
                &uninit[index],
                &maybe_init[index],
            )
        } else {
            paths
                .leaves(path)
                .into_iter()
                .filter_map(|leaf| {
                    release_condition(&uninit[index], &maybe_init[index], leaf)
                        .map(|condition| (leaf, condition))
                })
                .collect()
        };
        for (leaf, condition) in released {
            let Some((_, mode)) = mode_of(condition, leaf, &mut flags) else {
                continue;
            };
            result.implicit_releases.push(ImplicitRelease {
                local: paths.paths[leaf.0].place.base,
                place: place_name(body, &paths.paths[leaf.0].place),
                point,
                position: position_at(body, point),
                mode,
            });
        }
    }
    let mut cleanups: Vec<Cleanup> = Vec::new();
    // The paths the cleanup of an exit releases, with the position of the
    // release: it clears the drop flag of the path ([`drop_flags`]). The
    // ladder is not among them: its position is the one of the last call
    // that may fail, a point of the ordinary path where nothing is released.
    let mut released_at: Vec<(MovePathId, Position)> = Vec::new();
    let mut ladder: Vec<Rung> = Vec::new();
    let mut error_edges = 0usize;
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
            &moved_out,
            &uninit_at,
            &maybe_at,
            &mut flags,
        );
        if exit == ExitKind::ErrorBlock {
            // The cleanup of the block of error handling is the union of the
            // cleanup of every call that may fail, one rung per path.
            ladder_position = Some(edge.position);
            error_edges += 1;
            for (path, mode) in releases {
                let rung = match ladder.iter_mut().find(|rung| rung.path == path) {
                    Some(rung) => rung,
                    None => {
                        ladder.push(Rung {
                            path,
                            unconditional_on: 0,
                        });
                        ladder.last_mut().expect("the rung just pushed")
                    }
                };
                rung.unconditional_on += usize::from(mode == ReleaseMode::Always);
            }
            continue;
        }
        if releases.is_empty() {
            continue;
        }
        released_at.extend(releases.iter().map(|(path, _)| (*path, edge.position)));
        cleanups.push(Cleanup {
            exit,
            point: edge.from,
            position: edge.position,
            actions: actions(body, paths, &releases),
        });
    }
    let ladder_actions = ladder
        .iter()
        .map(|rung| CleanupAction {
            local: paths.paths[rung.path.0].place.base,
            place: place_name(body, &paths.paths[rung.path.0].place),
            mode: ladder_mode(rung, error_edges, &mut flags),
        })
        .collect::<Vec<_>>();
    if !ladder_actions.is_empty() {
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
            actions: ladder_actions,
        });
    }
    cleanups.sort_by_key(|cleanup| cleanup.position);
    result.cleanups = cleanups;
    result.drop_flags = drop_flags(
        body,
        cfg,
        paths,
        &flags,
        sites,
        &released_at,
        &result.implicit_releases,
    );
    result.flags_on_entry = flags_on_entry(body, &result.drop_flags);
    result.diagnostics = ladder_flags_never_set(
        result
            .cleanups
            .iter()
            .find(|cleanup| cleanup.exit == ExitKind::ErrorBlock),
        &result.drop_flags,
        &result.flags_on_entry,
    );
    result
        .diagnostics
        .extend(check_escapes(body, cfg, live, borrows, sites));
    result
}

/// One path named by the ladder of the block of error handling: a leaf of an
/// owner, or the owner itself when none of its leaves holds a value
/// ([`released_paths`]).
struct Rung {
    path: MovePathId,
    /// The number of error edges that release the path unconditionally.
    unconditional_on: usize,
}

/// The mode of a rung of the ladder (X6 of the review VERIFY-25).
///
/// The block of error handling releases the owners of every error edge
/// with one table. A path released unconditionally on every error edge
/// holds a value on every path that reaches the block:
/// [`ReleaseMode::Always`]. A path that another edge does not name was
/// never initialized there, or was moved, released or released at its
/// last use before it: it is released under its drop flag, the one every
/// other release point of the path reads (created here when none needed
/// it). That flag is set by the definitions of the path and cleared by
/// its moves, its releases, the last-use sites of its owner and the
/// cleanup of every other exit that names the path ([`DropFlag`]), or on
/// entry for a path of an owner parameter
/// ([`CleanupAnalysis::flags_on_entry`]), so it is clear on every path
/// that reaches an edge which does not name the path, and the release
/// runs on the edges that hold it alone. Several paths of one owner form
/// one release of its block, as the entries of every table do.
fn ladder_mode(
    rung: &Rung,
    error_edges: usize,
    flags: &mut HashMap<MovePathId, usize>,
) -> ReleaseMode {
    if rung.unconditional_on == error_edges {
        ReleaseMode::Always
    } else {
        let next = flags.len();
        ReleaseMode::IfFlag(*flags.entry(rung.path).or_insert(next))
    }
}

/// Whether a drop flag is set on some path: by a definition of its path or
/// of a place that contains it, or on entry to the function.
fn ever_set(flag: &DropFlag, flags_on_entry: &[usize]) -> bool {
    !flag.set_at.is_empty() || flags_on_entry.contains(&flag.id)
}

/// The rungs of the ladder released under a drop flag that nothing sets,
/// refused with `E-MEM-ACCESS` as a release that takes no block away: the
/// release would never run, and the owner would leak on every edge that
/// holds it. No body reaches it today: [`drop_flags`] lists in `set_at`
/// every definition at or above the path of a flag, a path holds a value
/// on a path only after one of them or as a parameter's, whose flag is set
/// on entry. It guards the day a statement initializes a path without
/// being a definition ([`definition`]).
fn ladder_flags_never_set(
    ladder: Option<&Cleanup>,
    drop_flags: &[DropFlag],
    flags_on_entry: &[usize],
) -> Vec<Diagnostic> {
    let Some(ladder) = ladder else {
        return Vec::new();
    };
    ladder
        .actions
        .iter()
        .filter_map(|action| match action.mode {
            ReleaseMode::Always => None,
            ReleaseMode::IfFlag(id) => drop_flags
                .iter()
                .find(|flag| flag.id == id)
                .filter(|flag| !ever_set(flag, flags_on_entry))
                .map(|_| action),
        })
        .map(|action| {
            Diagnostic::new(
                DiagnosticKind::Access,
                ladder.position,
                action.place.clone(),
                format!(
                    "release of `{}` in the block of error handling: nothing sets its drop flag",
                    action.place
                ),
            )
        })
        .collect()
}

/// The drop flags set on entry to the function, by their index: those of the
/// owner parameters (AZ-0147).
///
/// A parameter holds its value from the entry to the function, as an
/// initialization as a whole marks the owner and every path below it, and no
/// statement of the body initializes it. A flag of a path of an owner
/// parameter is therefore set on entry, wherever a definition in the body
/// sets it again ([`DropFlag::set_at`]). Left to the definitions alone, a
/// flag that none of them sets is never set: an owner parameter dead on one
/// arm of a branch, or released or rebound there, still holds its block on
/// the other arm, where the exit releases it under that flag alone, and the
/// block leaked.
///
/// The lowering sets these flags before the first statement of the function,
/// where it clears every other flag; each one is then cleared and set again
/// as [`DropFlag::clear_at`] and [`DropFlag::set_at`] say.
fn flags_on_entry(body: &Body, drop_flags: &[DropFlag]) -> Vec<usize> {
    drop_flags
        .iter()
        .filter(|flag| {
            let local = &body.locals[flag.local.0];
            local.is_parameter && local.kind.needs_release()
        })
        .map(|flag| flag.id)
        .collect()
}

fn actions(
    body: &Body,
    paths: &MovePaths,
    releases: &[(MovePathId, ReleaseMode)],
) -> Vec<CleanupAction> {
    releases
        .iter()
        .map(|(leaf, mode)| CleanupAction {
            local: paths.paths[leaf.0].place.base,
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
    sites: &[Site],
    released_at: &[(MovePathId, Position)],
    assignments: &[ImplicitRelease],
) -> Vec<DropFlag> {
    let mut sorted: Vec<(MovePathId, usize)> =
        flags.iter().map(|(path, id)| (*path, *id)).collect();
    sorted.sort_by_key(|(_, id)| *id);
    sorted
        .into_iter()
        .map(|(leaf, id)| {
            let mut set_at = Vec::new();
            let mut clear_at = Vec::new();
            // The cleanup of an exit releases the path at its position
            // (VERIFY-34, Q2), whatever the mode of the action, as a site
            // does: an unconditional release takes no flag of its own, so
            // this clear alone stops a later release of the path under its
            // flag (the ladder of the error block, on an edge that does not
            // name the path) from freeing the block a second time.
            for &(path, position) in released_at {
                if path == leaf {
                    clear_at.push(position);
                }
            }
            for &point in &cfg.points {
                // A last-use site of the owner at this point clears the flag
                // after its release (rule R5), whatever the mode of the site
                // and whatever path of the owner the site names: the site
                // releases the block, so no path of the owner holds a value
                // after it, and a release point that later names the owner
                // itself under its own flag must not release the block again
                // on the path of the site (the counterexample X5). The site
                // of a terminator entry is visited here too.
                for site in sites {
                    if site.point == point
                        && paths.paths[site.leaf.0].place.base == paths.paths[leaf.0].place.base
                    {
                        clear_at.push(site.position);
                    }
                }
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
            // The positions in the order of the source: a scope exit lies
            // between the statements around it. The sort is stable: the
            // order of the points is kept for equal positions.
            // An unconditional assignment release of the owner clears the
            // flag too (AZ-0145, the error edges of an allocation): the
            // lowering clears with a release the flags that guard it and
            // those its tables list here, and an unconditional release reads
            // none. The release of the old value of an owner runs before the
            // service that may fail, and the ladder reads the flag on that
            // error edge, where it must find it clear. A release under the
            // flag clears it itself; a clear the tables already place at the
            // position of the assignment, the statement of the release, is
            // not repeated. The position is compared as a whole, not its
            // line alone (V6 of the review VERIFY-57): two statements of a
            // body may stand on one line, and a clear of another statement
            // of that line must not hide the one of the release, or the
            // ladder would free the old block a second time. The entries of
            // the tables are kept as they are: two rules may clear one flag
            // at the same position (a site and the move it reads), and the
            // fixtures of TYPES-14 list both.
            for release in assignments {
                if paths.paths[leaf.0].place.base == release.local
                    && release.mode == ReleaseMode::Always
                    && !clear_at.contains(&release.position)
                {
                    clear_at.push(release.position);
                }
            }
            clear_at.sort();
            DropFlag {
                id,
                local: paths.paths[leaf.0].place.base,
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
///
/// The walk of the exits is the one of today. The walk of the last-use sites
/// (rule R6) is an invariant: at a site, a loan in scope whose resolved place
/// is based on the owner, with a holder live there, would be a reference that
/// survives the release of the place it borrows. By the rules D3 and D5 the
/// walk reports nothing: a live holder makes the owner live, and the owner of
/// a site is dead at the site. It binds the liveness through the loans to the
/// sites; the rule L1 (a reference is held by a plain local alone) is checked
/// here too: a copy or a move of a reference local into a place that is not
/// a plain local is refused, since no holder would follow it.
fn check_escapes(
    body: &Body,
    cfg: &Cfg,
    live: &[BitSet],
    borrows: &BorrowAnalysis,
    sites: &[Site],
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for site in sites {
        let index = cfg.index_of(site.point);
        for loan in borrows.scope_at[index].clone() {
            let borrowed = &borrows.loans[loan.0];
            let based = borrowed
                .resolved
                .iter()
                .any(|place| place.base == site.local);
            let held = borrows.holders[loan.0]
                .iter()
                .any(|holder| live[index].contains(holder.0));
            if !(based && held) {
                continue;
            }
            let name = place_name(body, &borrowed.place);
            let mut diagnostic = Diagnostic::new(
                DiagnosticKind::Escape,
                site.position,
                name.clone(),
                format!("borrow of `{name}` escapes its owner"),
            );
            diagnostic = diagnostic.with_label(
                borrowed.position,
                format!("{} of `{name}` here", borrow_name(borrowed.kind)),
            );
            diagnostic = diagnostic.with_label(site.position, "owner released here");
            if let Some(use_position) =
                crate::borrows::later_use_from(body, cfg, &borrows.holders[loan.0], index)
            {
                diagnostic = diagnostic.with_label(use_position, "borrow later used here");
            }
            diagnostics.push(diagnostic);
        }
    }
    diagnostics.extend(check_reference_copies(body, cfg, borrows));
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

/// The rule L1: a reference into an owner is held by a plain local alone. A
/// copy or a move of a reference local into a field, an element or a place
/// through a reference stores the reference where no holder follows it, and
/// the owner would be released at its last use while the place still refers
/// to it: refused with `E-MEM-ESCAPE`, the event of a borrow that escapes
/// its owner.
fn check_reference_copies(body: &Body, cfg: &Cfg, borrows: &BorrowAnalysis) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for (index, &point) in cfg.points.iter().enumerate() {
        let block = &body.blocks[point.block.0];
        if point.index == block.statements.len() {
            continue;
        }
        let statement: &Statement = &block.statements[point.index];
        let (target, source) = match &statement.kind {
            StatementKind::Move { target, source } | StatementKind::Copy { target, source } => {
                (target, source)
            }
            _ => continue,
        };
        if target.is_plain_local() || !source.is_plain_local() {
            continue;
        }
        if !body.locals[source.base.0].kind.is_reference() {
            continue;
        }
        let source_name = &body.locals[source.base.0].name;
        let target_name = place_name(body, target);
        // The borrows whose reference `source` may hold here name the place;
        // a reference parameter has none.
        let held: Vec<(Place, BorrowKind, Position)> = borrows.scope_at[index]
            .iter()
            .map(|loan| &borrows.loans[loan.0])
            .filter(|borrowed| borrows.holders[borrowed.id.0].contains(&source.base))
            .map(|borrowed| (borrowed.place.clone(), borrowed.kind, borrowed.position))
            .collect();
        let (place, message) = match held.first() {
            Some((place, ..)) => {
                let name = place_name(body, place);
                (
                    name.clone(),
                    format!("borrow of `{name}` escapes its owner"),
                )
            }
            None => (
                source_name.clone(),
                format!("reference of `{source_name}` escapes its local"),
            ),
        };
        let mut diagnostic =
            Diagnostic::new(DiagnosticKind::Escape, statement.position, place, message);
        for (place, kind, position) in &held {
            let name = place_name(body, place);
            diagnostic = diagnostic.with_label(
                *position,
                format!("{} of `{name}` here", borrow_name(*kind)),
            );
        }
        diagnostic = diagnostic.with_label(
            statement.position,
            format!("stored into `{target_name}`: a reference is held by a plain local alone"),
        );
        diagnostics.push(diagnostic);
    }
    diagnostics
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The refusal of [`ladder_flags_never_set`]: a rung under a flag that no
    /// definition sets and that the entry does not set either. No body
    /// reaches it (see the function); the tables are written by hand.
    #[test]
    fn a_rung_of_the_ladder_under_a_flag_that_nothing_sets_is_refused() {
        let flag = |id: usize, place: &str, set_at: Vec<Position>| DropFlag {
            id,
            local: LocalId(0),
            place: place.to_string(),
            set_at,
            clear_at: Vec::new(),
        };
        let action = |place: &str, mode: ReleaseMode| CleanupAction {
            local: LocalId(0),
            place: place.to_string(),
            mode,
        };
        let ladder = Cleanup {
            exit: ExitKind::ErrorBlock,
            point: Point {
                block: crate::facts::BlockId(1),
                index: 0,
            },
            position: Position::new(6, 5),
            actions: vec![
                action("k", ReleaseMode::Always),
                action("h", ReleaseMode::IfFlag(0)),
                action("p", ReleaseMode::IfFlag(1)),
                action("a", ReleaseMode::IfFlag(2)),
            ],
        };
        let drop_flags = vec![
            flag(0, "h", Vec::new()),
            flag(1, "p", Vec::new()),
            flag(2, "a", vec![Position::new(5, 5)]),
        ];
        // The flag of `h` is set nowhere; that of `p` on entry; that of `a`
        // by the definition of line 5.
        let diagnostics = ladder_flags_never_set(Some(&ladder), &drop_flags, &[1]);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].kind.identifier(), "E-MEM-ACCESS");
        assert_eq!(diagnostics[0].position, Position::new(6, 5));
        assert_eq!(
            diagnostics[0].message,
            "release of `h` in the block of error handling: nothing sets its drop flag"
        );
        assert!(ladder_flags_never_set(Some(&ladder), &drop_flags, &[0, 1]).is_empty());
        assert!(ladder_flags_never_set(None, &drop_flags, &[]).is_empty());
    }
}
