//! Bit sets, the two fixpoint engines and the five dataflow problems of the
//! ownership analysis.
//!
//! Three problems run forward on the move paths: the places that may be
//! uninitialized (`MaybeUninit`), the places that were initialized at least
//! once on a path (`EverInitialized`) and the places that may hold a value
//! (`MaybeInitialized`). A place is definitely initialized when it is not in
//! `MaybeUninit`; it needs a drop flag when it is in both `MaybeUninit` and
//! `MaybeInitialized`; it is never released when it is not in
//! `MaybeInitialized`. Two problems run backward on the locals: the liveness
//! that ends the loans after the last use of their reference, and the
//! liveness of the owners through the loans that places the release of an
//! owner of pure memory at its last use (decision D-AZ-0142-1).
//!
//! The analysis runs the two initialization problems twice: once without the
//! last-use sites (pass 1: the checks on moves and the sites themselves read
//! these tables), once with every site as a move out of the block of its
//! owner, the owner with every leaf (pass 2: the cleanup of the exits reads
//! these tables, so that an exit releases nothing a site released).

use crate::access::{
    definition, holds_a_block, moves_on_read, statement_accesses, terminator_accesses,
};
use crate::borrows::BorrowAnalysis;
use crate::cfg::{Cfg, Edge, EdgeKind, Point};
use crate::facts::{Argument, Body, LocalId, Operand, Place, StatementKind, TerminatorKind};
use crate::move_paths::{MovePathId, MovePaths};
use std::collections::{HashMap, VecDeque};

/// A set of indices stored as machine words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitSet {
    words: Vec<u64>,
    bits: usize,
}

impl BitSet {
    pub fn new(bits: usize) -> Self {
        Self {
            words: vec![0; bits.div_ceil(64)],
            bits,
        }
    }

    /// A set that holds exactly the given indices.
    pub fn with(bits: usize, indices: impl IntoIterator<Item = usize>) -> Self {
        let mut set = Self::new(bits);
        for index in indices {
            set.set(index);
        }
        set
    }

    pub fn len(&self) -> usize {
        self.bits
    }

    pub fn contains(&self, bit: usize) -> bool {
        self.words[bit / 64] & (1 << (bit % 64)) != 0
    }

    pub fn set(&mut self, bit: usize) {
        self.words[bit / 64] |= 1 << (bit % 64);
    }

    pub fn clear(&mut self, bit: usize) {
        self.words[bit / 64] &= !(1 << (bit % 64));
    }

    /// Adds every index of `other`; returns whether a index was new.
    pub fn union_with(&mut self, other: &BitSet) -> bool {
        let mut changed = false;
        for (word, other_word) in self.words.iter_mut().zip(&other.words) {
            let merged = *word | *other_word;
            changed |= merged != *word;
            *word = merged;
        }
        changed
    }

    /// The indices of the set, in increasing order.
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.words.iter().enumerate().flat_map(|(rank, word)| {
            (0..64)
                .filter_map(move |offset| ((word >> offset) & 1 == 1).then_some(rank * 64 + offset))
        })
    }
}

/// A dataflow problem that runs forward: the state that enters a point is
/// the union of the states that reach it.
pub trait ForwardProblem {
    fn bits(&self) -> usize;
    /// The state on entry to the function.
    fn initial(&self) -> BitSet;
    /// The effect of the statement of `point` (its terminator when the index
    /// is the number of its statements) on the state that enters it.
    fn statement(&self, point: Point, state: &mut BitSet);
    /// The effect of an edge that leaves scopes, on the state that leaves its
    /// source. Edges that leave no scope never call it.
    fn edge(&self, edge: &Edge, state: &mut BitSet);
}

/// Solves a forward problem: the state that enters each point.
pub fn forward_fixpoint(cfg: &Cfg, problem: &impl ForwardProblem) -> Vec<BitSet> {
    let count = cfg.points.len();
    let mut states: Vec<BitSet> = (0..count)
        .map(|index| {
            if cfg.points[index] == cfg.entry {
                problem.initial()
            } else {
                BitSet::new(problem.bits())
            }
        })
        .collect();
    let mut queued = vec![true; count];
    let mut queue: VecDeque<usize> = (0..count).collect();
    while let Some(index) = queue.pop_front() {
        queued[index] = false;
        let mut after = states[index].clone();
        problem.statement(cfg.points[index], &mut after);
        for &edge_index in &cfg.out_edges[index] {
            let edge = &cfg.edges[edge_index];
            let mut next = match edge.kind {
                EdgeKind::After => after.clone(),
                EdgeKind::Before => states[index].clone(),
            };
            if !edge.left_scopes.is_empty() {
                problem.edge(edge, &mut next);
            }
            let target = cfg.index_of(edge.to);
            if states[target].union_with(&next) && !queued[target] {
                queued[target] = true;
                queue.push_back(target);
            }
        }
    }
    states
}

/// A dataflow problem that runs backward: the state that leaves a point is
/// the union of the states that enter its successors.
pub trait BackwardProblem {
    fn bits(&self) -> usize;
    /// Transforms the state that leaves `point` into the state that enters it.
    fn statement(&self, point: Point, state: &mut BitSet);
}

/// Solves a backward problem: the state that enters each point.
pub fn backward_fixpoint(cfg: &Cfg, problem: &impl BackwardProblem) -> Vec<BitSet> {
    let count = cfg.points.len();
    let mut states: Vec<BitSet> = (0..count).map(|_| BitSet::new(problem.bits())).collect();
    let mut queued = vec![true; count];
    let mut queue: VecDeque<usize> = (0..count).rev().collect();
    while let Some(index) = queue.pop_front() {
        queued[index] = false;
        let mut before = BitSet::new(problem.bits());
        for &edge_index in &cfg.out_edges[index] {
            let target = cfg.index_of(cfg.edges[edge_index].to);
            before.union_with(&states[target]);
        }
        problem.statement(cfg.points[index], &mut before);
        if states[index].union_with(&before) {
            for &(edge_index, _) in &cfg.predecessors[index] {
                let from = cfg.index_of(cfg.edges[edge_index].from);
                if !queued[from] {
                    queued[from] = true;
                    queue.push_back(from);
                }
            }
        }
    }
    states
}

/// The places of each scope whose value starts anew when the scope is left:
/// a local declared in the scope is a fresh declaration on each entry.
fn locals_of_scopes(body: &Body, scopes: &[crate::facts::ScopeId]) -> Vec<LocalId> {
    let mut locals = Vec::new();
    for scope in scopes {
        locals.extend(body.locals_of_scope_rev(*scope));
    }
    locals
}

/// Marks every path below the locals declared in the scopes the edge leaves.
fn reset_paths(paths: &MovePaths, locals: &[LocalId], state: &mut BitSet) {
    for local in locals {
        for path in paths.descendants_or_self(paths.root[local.0]) {
            state.set(path.0);
        }
    }
}

/// Forgets every path below the locals declared in the scopes the edge leaves.
fn forget_paths(paths: &MovePaths, locals: &[LocalId], state: &mut BitSet) {
    for local in locals {
        for path in paths.descendants_or_self(paths.root[local.0]) {
            state.clear(path.0);
        }
    }
}

/// The owners whose block the last-use sites release after each statement,
/// by the point of that statement: the second pass of the initialization
/// problems treats each as a move out of the owner, with every leaf, at the
/// end of the statement, so that the state entering the next point, and
/// every edge that leaves it, carries the release.
pub type ReleasedAfter = HashMap<Point, Vec<MovePathId>>;

/// The places that may be uninitialized: a place is in the set when some
/// path to the point reaches it without initializing the place, or after a
/// move, a release or a last-use release of it.
pub struct MaybeUninit<'a> {
    body: &'a Body,
    paths: &'a MovePaths,
    /// The leaves the last-use sites move out after each statement; `None`
    /// in the first pass, which precedes the sites (rule R4).
    released_after: Option<&'a ReleasedAfter>,
}

impl<'a> MaybeUninit<'a> {
    /// The problem of the first pass, without the last-use sites.
    pub fn new(body: &'a Body, paths: &'a MovePaths) -> Self {
        Self {
            body,
            paths,
            released_after: None,
        }
    }

    /// The problem of the second pass: the sites move their leaf out at
    /// their point, whatever their mode, since after a site the owner holds
    /// nothing on every path: released, or never allocated (rule R4).
    pub fn with_last_use_releases(
        body: &'a Body,
        paths: &'a MovePaths,
        released_after: &'a ReleasedAfter,
    ) -> Self {
        Self {
            body,
            paths,
            released_after: Some(released_after),
        }
    }
}

/// The places initialized at least once on a path: a place that is in
/// `MaybeUninit` and in this set was moved or released, one that is in
/// `MaybeUninit` only was never initialized.
pub struct EverInitialized<'a> {
    body: &'a Body,
    paths: &'a MovePaths,
}

impl<'a> EverInitialized<'a> {
    pub fn new(body: &'a Body, paths: &'a MovePaths) -> Self {
        Self { body, paths }
    }
}

/// The places that may hold a value: initialized on some path and not moved,
/// released nor released at its last use since.
pub struct MaybeInitialized<'a> {
    body: &'a Body,
    paths: &'a MovePaths,
    /// The leaves the last-use sites move out at the entry of each point;
    /// `None` in the first pass (rule R4).
    released_after: Option<&'a ReleasedAfter>,
}

impl<'a> MaybeInitialized<'a> {
    /// The problem of the first pass, without the last-use sites.
    pub fn new(body: &'a Body, paths: &'a MovePaths) -> Self {
        Self {
            body,
            paths,
            released_after: None,
        }
    }

    /// The problem of the second pass, with the last-use sites as moves out.
    pub fn with_last_use_releases(
        body: &'a Body,
        paths: &'a MovePaths,
        released_after: &'a ReleasedAfter,
    ) -> Self {
        Self {
            body,
            paths,
            released_after: Some(released_after),
        }
    }
}

/// The locals live at a point: used there or later before a new definition.
pub struct Liveness<'a> {
    body: &'a Body,
}

impl<'a> Liveness<'a> {
    pub fn new(body: &'a Body) -> Self {
        Self { body }
    }
}

/// Whether the statement assigns a fresh value to its target.
fn assigns(kind: &StatementKind) -> Option<Place> {
    match kind {
        StatementKind::Init { target, .. }
        | StatementKind::Move { target, .. }
        | StatementKind::Copy { target, .. } => Some(target.clone()),
        StatementKind::SharedBorrow { result, .. }
        | StatementKind::ExclusiveBorrow { result, .. } => Some(Place::local(*result)),
        _ => None,
    }
}

/// Whether the statement takes the value of a place away. A release takes a
/// block away only when the place holds one ([`holds_a_block`]): the release
/// of a place that holds none is refused and marks nothing moved.
fn moves_out(body: &Body, kind: &StatementKind) -> Vec<Place> {
    let mut places = Vec::new();
    match kind {
        StatementKind::Move { source, .. } => places.push(source.clone()),
        StatementKind::Release { place } => {
            if holds_a_block(body, place) {
                places.push(place.clone());
            }
        }
        StatementKind::Call { arguments, .. } => {
            for argument in arguments {
                if let Argument::Move(place) = argument {
                    if moves_on_read(body, place) {
                        places.push(place.clone());
                    }
                }
            }
        }
        _ => {}
    }
    places
}

/// Marks a path and everything below it.
fn set_path(paths: &MovePaths, path: Option<MovePathId>, state: &mut BitSet) {
    if let Some(path) = path {
        for below in paths.descendants_or_self(path) {
            state.set(below.0);
        }
    }
}

/// Clears a path and everything below it.
fn clear_path(paths: &MovePaths, path: Option<MovePathId>, state: &mut BitSet) {
    if let Some(path) = path {
        for below in paths.descendants_or_self(path) {
            state.clear(below.0);
        }
    }
}

impl ForwardProblem for MaybeUninit<'_> {
    fn bits(&self) -> usize {
        self.paths.paths.len()
    }

    fn initial(&self) -> BitSet {
        let mut state = BitSet::new(self.bits());
        for (index, local) in self.body.locals.iter().enumerate() {
            if !local.is_parameter {
                set_path(self.paths, Some(self.paths.root[index]), &mut state);
            }
        }
        state
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let block = &self.body.blocks[point.block.0];
        if point.index == block.statements.len() {
            if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind {
                if moves_on_read(self.body, place) {
                    set_path(self.paths, self.paths.get(place), state);
                }
            }
            return;
        }
        let kind = &block.statements[point.index].kind;
        if let Some(target) = assigns(kind) {
            clear_path(self.paths, self.paths.get(&target), state);
        }
        for place in moves_out(self.body, kind) {
            set_path(self.paths, self.paths.get(&place), state);
        }
        // The last-use sites after the statement run last (rule R4).
        if let Some(released) = self.released_after.and_then(|m| m.get(&point)) {
            for leaf in released {
                set_path(self.paths, Some(*leaf), state);
            }
        }
    }

    fn edge(&self, edge: &Edge, state: &mut BitSet) {
        let locals = locals_of_scopes(self.body, &edge.left_scopes);
        reset_paths(self.paths, &locals, state);
    }
}

impl ForwardProblem for EverInitialized<'_> {
    fn bits(&self) -> usize {
        self.paths.paths.len()
    }

    fn initial(&self) -> BitSet {
        let mut state = BitSet::new(self.bits());
        for (index, local) in self.body.locals.iter().enumerate() {
            if local.is_parameter {
                set_path(self.paths, Some(self.paths.root[index]), &mut state);
            }
        }
        state
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let block = &self.body.blocks[point.block.0];
        if point.index == block.statements.len() {
            return;
        }
        let kind = &block.statements[point.index].kind;
        if let Some(target) = assigns(kind) {
            set_path(self.paths, self.paths.get(&target), state);
        }
    }

    fn edge(&self, edge: &Edge, state: &mut BitSet) {
        let locals = locals_of_scopes(self.body, &edge.left_scopes);
        forget_paths(self.paths, &locals, state);
    }
}

impl ForwardProblem for MaybeInitialized<'_> {
    fn bits(&self) -> usize {
        self.paths.paths.len()
    }

    fn initial(&self) -> BitSet {
        let mut state = BitSet::new(self.bits());
        for (index, local) in self.body.locals.iter().enumerate() {
            if local.is_parameter {
                set_path(self.paths, Some(self.paths.root[index]), &mut state);
            }
        }
        state
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let block = &self.body.blocks[point.block.0];
        if point.index == block.statements.len() {
            if let TerminatorKind::Return(Operand::Place(place)) = &block.terminator.kind {
                if moves_on_read(self.body, place) {
                    clear_path(self.paths, self.paths.get(place), state);
                }
            }
            return;
        }
        let kind = &block.statements[point.index].kind;
        if let Some(target) = assigns(kind) {
            set_path(self.paths, self.paths.get(&target), state);
        }
        for place in moves_out(self.body, kind) {
            clear_path(self.paths, self.paths.get(&place), state);
        }
        // The last-use sites after the statement run last (rule R4).
        if let Some(released) = self.released_after.and_then(|m| m.get(&point)) {
            for leaf in released {
                clear_path(self.paths, Some(*leaf), state);
            }
        }
    }

    fn edge(&self, edge: &Edge, state: &mut BitSet) {
        let locals = locals_of_scopes(self.body, &edge.left_scopes);
        forget_paths(self.paths, &locals, state);
    }
}

/// The locals a point uses: the base of each of its accesses. A place that
/// goes through a reference uses the local that holds the reference.
pub fn locals_used_at(body: &Body, point: Point) -> Vec<LocalId> {
    let block = &body.blocks[point.block.0];
    let accesses = if point.index == block.statements.len() {
        terminator_accesses(&block.terminator.kind)
    } else {
        statement_accesses(&block.statements[point.index].kind)
    };
    accesses.iter().map(|access| access.place.base).collect()
}

impl BackwardProblem for Liveness<'_> {
    fn bits(&self) -> usize {
        self.body.locals.len()
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let block = &self.body.blocks[point.block.0];
        let mut generated = BitSet::new(self.bits());
        for local in locals_used_at(self.body, point) {
            generated.set(local.0);
        }
        if point.index < block.statements.len() {
            if let Some(target) = definition(&block.statements[point.index].kind) {
                if !generated.contains(target.base.0) {
                    state.clear(target.base.0);
                }
            }
        }
        state.union_with(&generated);
    }
}

/// The owners live at a point through the loans: the liveness of decision
/// D-AZ-0142-1 (rules D2, D3 and D4 of
/// `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`), which places
/// the release of an owner of pure memory at its last use.
///
/// An owner is live-in at a point when it is used there directly (D2: an
/// access whose place has the owner as its base, other than the write that
/// defines it as a whole; a write into a part, a borrow, a move, a release
/// or a call argument are uses), or through a loan (D3: some loan whose
/// resolved place is based on the owner has a holder live there), or when it
/// is live-in at a successor (D4). A whole definition of the owner ends the
/// liveness of its previous value: the definition starts a new value, whose
/// liveness is its own, and the old value was released at its own last use
/// or is released by the definition. So an owner is dead at a point exactly
/// when no use of its current value, direct or through a loan, is reachable
/// from that point. Only the owners are ever live in this problem.
///
/// The soundness of a site placed before a definition (the fixtures F6b and
/// M1c of the decision) rests on the conflicts of the loans: a definition of
/// an owner while a loan on it has a live holder is `E-MEM-MOVED-LOAN`, and
/// a holder live at the definition itself makes the owner live there through
/// D3, so no site precedes a definition that a live reference would cross.
pub struct OwnerLiveness<'a> {
    body: &'a Body,
    cfg: &'a Cfg,
    /// The owners each loan may refer to: the bases of its resolved places.
    loan_owners: Vec<BitSet>,
    /// The locals that may hold the reference of each loan.
    holders: &'a [Vec<LocalId>],
    /// The liveness of the locals at the entry of each point.
    live: &'a [BitSet],
}

impl<'a> OwnerLiveness<'a> {
    /// The problem over the owners of `body`, with the loans of `borrows`
    /// and the liveness `live` of the locals.
    pub fn new(
        body: &'a Body,
        cfg: &'a Cfg,
        borrows: &'a BorrowAnalysis,
        live: &'a [BitSet],
    ) -> Self {
        let bits = body.locals.len();
        let loan_owners = borrows
            .loans
            .iter()
            .map(|loan| {
                let mut owners = BitSet::new(bits);
                for place in &loan.resolved {
                    if body.locals[place.base.0].kind.needs_release() {
                        owners.set(place.base.0);
                    }
                }
                owners
            })
            .collect();
        Self {
            body,
            cfg,
            loan_owners,
            holders: &borrows.holders,
            live,
        }
    }
}

impl BackwardProblem for OwnerLiveness<'_> {
    fn bits(&self) -> usize {
        self.body.locals.len()
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let block = &self.body.blocks[point.block.0];
        let kind =
            (point.index < block.statements.len()).then(|| &block.statements[point.index].kind);
        // A whole definition of an owner ends the liveness of its previous
        // value; the uses of the point are added afterwards.
        if let Some(target) = kind.and_then(definition).filter(Place::is_plain_local) {
            if self.body.locals[target.base.0].kind.needs_release() {
                state.clear(target.base.0);
            }
        }
        let accesses = match kind {
            Some(kind) => statement_accesses(kind),
            None => terminator_accesses(&block.terminator.kind),
        };
        // D2: the direct uses, other than the write that defines the owner
        // as a whole. A write into a part (`o.x = 3`, by `Init`, `Copy` or
        // `Move`) defines no owner: it uses the block of its base, which
        // must hold a value (the counterexample X2 of the review VERIFY-19:
        // skipped as a definition, it left the owner dead at its own write
        // and placed the release before it).
        let defining = kind.and_then(definition).filter(Place::is_plain_local);
        for access in accesses {
            let base = access.place.base;
            if !self.body.locals[base.0].kind.needs_release() {
                continue;
            }
            if defining.as_ref() == Some(&access.place) {
                continue;
            }
            state.set(base.0);
        }
        // D3: the owners the live holders of a loan may refer to.
        let index = self.cfg.index_of(point);
        for (loan, owners) in self.loan_owners.iter().enumerate() {
            if self.holders[loan]
                .iter()
                .any(|holder| self.live[index].contains(holder.0))
            {
                state.union_with(owners);
            }
        }
    }
}
