//! Loans: the shared and exclusive borrows, their lifetime and their
//! conflicts (research document 01, section 6; research document 02).
//!
//! A borrow creates a loan: it records the place it borrows and the local
//! that holds the reference. The loan is in scope at a point when the
//! reference, or a reference derived from it by a reborrow, is still live
//! there: it ends after the last use of the reference. An access or a move
//! that overlaps a loan in scope conflicts with it, unless both are shared.
//! A reference parameter is the holder of the reference the caller passed: a
//! loan that borrows through it is rooted at the parameter ([`Loan::resolved`]
//! names `p.x` for `(*p).x`), and an access through it, or through a local
//! that received its reference, resolves to the same places, so that a
//! reborrow through a parameter is protected like a reborrow through a local
//! owner. The loans in scope at a return give the origins of the value
//! returned there ([`result_origins`]): a projection of these tables, which a
//! caller will read (decision D-AZ-0143-1).
//!
//! Each diagnostic of a conflict has its entry in a table: [`Conflict`] in
//! [`BorrowAnalysis::conflicts`] names the loan of the access, and
//! [`ParameterConflict`] in [`BorrowAnalysis::parameter_conflicts`] names the
//! shared reference parameter of an access that writes through the reference
//! of a caller, which no loan of this function is.

use crate::access::{
    Access, AccessKind, definition, place_name, statement_accesses, terminator_accesses,
};
use crate::cfg::{Cfg, ExitKind, Point};
use crate::dataflow::{BitSet, ForwardProblem, forward_fixpoint};
use crate::diagnostics::{Diagnostic, DiagnosticKind, borrow_name};
use crate::facts::{
    Body, BorrowKind, LocalId, Operand, Place, Position, Projection, StatementKind, TerminatorKind,
};
use std::collections::VecDeque;

/// The index of a loan.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LoanId(pub usize);

/// A loan: a borrow and the places it borrows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loan {
    pub id: LoanId,
    pub kind: BorrowKind,
    /// The local that receives the reference.
    pub holder: LocalId,
    /// The borrowed place as the statement writes it.
    pub place: Place,
    /// The places the loan borrows once the dereferences are resolved: one
    /// per loan it is derived from, or the place itself. A loan that borrows
    /// through a reference parameter, or through a local that holds the
    /// reference of a parameter, is rooted at the parameter: `p.x` names the
    /// place `(*p).x` in the referent of the caller's reference.
    pub resolved: Vec<Place>,
    /// The loans a reborrow extends.
    pub parents: Vec<LoanId>,
    pub point: Point,
    pub position: Position,
    /// The position of the last use of the reference that keeps the loan in
    /// scope.
    pub last_use: Option<Position>,
}

/// The loans in scope at the entry of a point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoansAtPoint {
    pub point: Point,
    pub loans: Vec<LoanId>,
}

/// A conflict between an access and a loan in scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Conflict {
    pub loan: LoanId,
    pub point: Point,
    pub position: Position,
    pub kind: DiagnosticKind,
    /// The access, as the messages name it.
    pub access: String,
}

/// A conflict between an access that writes and the shared reference of a
/// caller: a write through a shared reference parameter (AZ-0147). The
/// reference the caller passed is no loan of this function, so
/// [`Conflict`] cannot name it; this entry does, one per diagnostic of the
/// access, as a [`Conflict`] is one per diagnostic of a loan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParameterConflict {
    /// The shared reference parameter whose reference the access goes
    /// through, directly or through a local that received it: the one the
    /// diagnostic names.
    pub parameter: LocalId,
    pub point: Point,
    pub position: Position,
    pub kind: DiagnosticKind,
    /// The access, as the messages name it.
    pub access: String,
}

/// The result of the analysis of the loans.
#[derive(Debug, Default)]
pub struct BorrowAnalysis {
    pub loans: Vec<Loan>,
    /// The locals that may hold the reference of each loan.
    pub holders: Vec<Vec<LocalId>>,
    /// The reference parameters of the body, in the order of the locals.
    pub parameters: Vec<LocalId>,
    /// The locals that may hold the reference of each reference parameter:
    /// the reference the caller passed, which no loan of this function
    /// created. A parameter holds its own; a copy or a move of a reference
    /// local adds holders, as for a loan. A reborrow through it is a loan of
    /// this function, rooted at the parameter.
    pub parameter_holders: Vec<Vec<LocalId>>,
    pub loans_in_scope: Vec<LoansAtPoint>,
    pub conflicts: Vec<Conflict>,
    /// The conflicts of the accesses with the shared references of the
    /// callers ([`ParameterConflict`]).
    pub parameter_conflicts: Vec<ParameterConflict>,
    pub diagnostics: Vec<Diagnostic>,
    /// The loans in scope at the entry of each point, before the loan a
    /// borrow creates there.
    pub scope_at: Vec<Vec<LoanId>>,
}

/// Whether `local` is a reference parameter: the reference the caller passed,
/// which no loan of this function created.
fn is_reference_parameter(body: &Body, local: LocalId) -> bool {
    let local = &body.locals[local.0];
    local.is_parameter && local.kind.is_reference()
}

/// The reference parameters of the body, in the order of the locals.
fn reference_parameters(body: &Body) -> Vec<LocalId> {
    (0..body.locals.len())
        .map(LocalId)
        .filter(|&local| is_reference_parameter(body, local))
        .collect()
}

/// The reference parameters whose reference `local` may hold at the point of
/// index `index`: the callers' references a loan through `local` borrows
/// through. Each row of the holder states after the rows of the loans is one
/// reference parameter.
fn callers_held(
    holder_states: &[BitSet],
    parameters: &[LocalId],
    loan_count: usize,
    locals: usize,
    index: usize,
    local: LocalId,
) -> Vec<LocalId> {
    parameters
        .iter()
        .enumerate()
        .filter(|(row, _)| holder_states[index].contains((loan_count + row) * locals + local.0))
        .map(|(_, parameter)| *parameter)
        .collect()
}

/// Adds `place` to `places` unless it is there already.
fn push_unique(places: &mut Vec<Place>, place: Place) {
    if !places.contains(&place) {
        places.push(place);
    }
}

/// The loans a point may create: one per borrow statement.
fn loan_issues(body: &Body, cfg: &Cfg) -> Vec<Option<LoanId>> {
    let mut issues = vec![None; cfg.points.len()];
    let mut next = 0;
    for (index, &point) in cfg.points.iter().enumerate() {
        let block = &body.blocks[point.block.0];
        if point.index < block.statements.len() {
            if let StatementKind::SharedBorrow { .. } | StatementKind::ExclusiveBorrow { .. } =
                block.statements[point.index].kind
            {
                issues[index] = Some(LoanId(next));
                next += 1;
            }
        }
    }
    issues
}

/// Whether two places without a leading dereference may design the same
/// storage (proposal, section 3.2, rule 9; research document 01, section 6).
pub fn places_overlap(a: &Place, b: &Place) -> bool {
    if a.base != b.base {
        return false;
    }
    for (x, y) in a.projections.iter().zip(&b.projections) {
        match (x, y) {
            (Projection::Field { index: i, .. }, Projection::Field { index: j, .. }) => {
                if i != j {
                    return false;
                }
            }
            (Projection::ConstIndex(i), Projection::ConstIndex(j)) => {
                if i != j {
                    return false;
                }
            }
            (Projection::Deref, _) | (_, Projection::Deref) => return true,
            (Projection::Field { .. }, _) | (_, Projection::Field { .. }) => return false,
            _ => {}
        }
    }
    true
}

/// The forward problem of the holders: the pairs (loan, local) such that the
/// local may hold the reference of the loan. A reborrow through a reference
/// and a copy or a move of a reference local add holders. A local that a
/// statement defines as a whole loses the reference it held: every row of
/// the state loses the local there, as the liveness of the local ends at a
/// definition, and the local then holds what the statement gives it alone
/// (the rows of the source of a copy or a move of a reference local, or the
/// loan a borrow creates; a reborrow through the local itself keeps the rows
/// it had, since the new reference derives from them). The rows a local
/// keeps between two definitions end with the liveness of the local. A
/// reference parameter is the holder of the reference the caller passed,
/// from the entry of the function: one row per reference parameter follows
/// the rows of the loans, spread by a copy or a move of a reference local as
/// a loan is. A reborrow through the caller's reference creates a loan of
/// this function, rooted at the parameter ([`Loan::resolved`]), and adds no
/// holder of the row.
struct Holders<'a> {
    body: &'a Body,
    cfg: &'a Cfg,
    issues: &'a [Option<LoanId>],
    loan_count: usize,
    parameters: &'a [LocalId],
}

impl ForwardProblem for Holders<'_> {
    fn bits(&self) -> usize {
        (self.loan_count + self.parameters.len()) * self.body.locals.len()
    }

    fn initial(&self) -> BitSet {
        let locals = self.body.locals.len();
        let mut state = BitSet::new(self.bits());
        for (row, parameter) in self.parameters.iter().enumerate() {
            state.set((self.loan_count + row) * locals + parameter.0);
        }
        state
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let locals = self.body.locals.len();
        let rows = self.loan_count + self.parameters.len();
        let block = &self.body.blocks[point.block.0];
        if point.index == block.statements.len() {
            return;
        }
        let index = self.cfg.index_of(point);
        let kind = &block.statements[point.index].kind;
        // The local the statement defines as a whole loses the reference it
        // held, unless the statement borrows through that local itself.
        let defined = definition(kind).filter(Place::is_plain_local);
        let borrows_through_itself = matches!(
            kind,
            StatementKind::SharedBorrow { place, .. } | StatementKind::ExclusiveBorrow { place, .. }
            if defined.as_ref() == Some(&Place::local(place.base))
        );
        if let Some(target) = defined
            && !borrows_through_itself
        {
            let from_source: Vec<usize> = match kind {
                StatementKind::Move { source, .. } | StatementKind::Copy { source, .. }
                    if source.is_plain_local()
                        && self.body.locals[source.base.0].kind.is_reference() =>
                {
                    (0..rows)
                        .filter(|row| state.contains(row * locals + source.base.0))
                        .collect()
                }
                _ => Vec::new(),
            };
            for row in 0..rows {
                state.clear(row * locals + target.base.0);
            }
            for row in from_source {
                state.set(row * locals + target.base.0);
            }
        }
        match kind {
            StatementKind::SharedBorrow { result, place }
            | StatementKind::ExclusiveBorrow { result, place } => {
                if place.through_reference() {
                    let base = place.base.0;
                    for loan in 0..self.loan_count {
                        if state.contains(loan * locals + base) {
                            state.set(loan * locals + result.0);
                        }
                    }
                }
                if let Some(loan) = self.issues[index] {
                    state.set(loan.0 * locals + result.0);
                }
            }
            StatementKind::Move { target, source } | StatementKind::Copy { target, source } => {
                if target.is_plain_local() && source.is_plain_local() {
                    for row in 0..rows {
                        if state.contains(row * locals + source.base.0) {
                            state.set(row * locals + target.base.0);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn edge(&self, _edge: &crate::cfg::Edge, _state: &mut BitSet) {}
}

/// The forward problem of the loans in scope: a borrow creates its loan, and
/// a loan ends where no local that holds its reference is live anymore.
struct LoansInScope<'a> {
    cfg: &'a Cfg,
    holders: &'a [Vec<LocalId>],
    live: &'a [BitSet],
    issues: &'a [Option<LoanId>],
}

impl ForwardProblem for LoansInScope<'_> {
    fn bits(&self) -> usize {
        self.holders.len()
    }

    fn initial(&self) -> BitSet {
        BitSet::new(self.bits())
    }

    fn statement(&self, point: Point, state: &mut BitSet) {
        let index = self.cfg.index_of(point);
        self.end_dead_loans(index, state);
        if let Some(loan) = self.issues[index] {
            state.set(loan.0);
        }
    }

    fn edge(&self, _edge: &crate::cfg::Edge, _state: &mut BitSet) {}
}

impl LoansInScope<'_> {
    fn end_dead_loans(&self, index: usize, state: &mut BitSet) {
        for loan in 0..self.holders.len() {
            if state.contains(loan)
                && self.holders[loan]
                    .iter()
                    .all(|holder| !self.live[index].contains(holder.0))
            {
                state.clear(loan);
            }
        }
    }
}

/// Analyses the loans of the body. `live` is the liveness at the entry of
/// each point and `implicit_releases` the assignments that release the old
/// value of their target first.
pub fn analyze_borrows(
    body: &Body,
    cfg: &Cfg,
    live: &[BitSet],
    implicit_releases: &[(Point, Place)],
) -> BorrowAnalysis {
    let issues = loan_issues(body, cfg);
    let loan_count = issues.iter().flatten().count();
    let parameters = reference_parameters(body);
    let holders_problem = Holders {
        body,
        cfg,
        issues: &issues,
        loan_count,
        parameters: &parameters,
    };
    let holder_states = forward_fixpoint(cfg, &holders_problem);
    let locals = body.locals.len();
    let mut holders: Vec<Vec<LocalId>> = vec![Vec::new(); loan_count];
    let mut parameter_holders: Vec<Vec<LocalId>> = vec![Vec::new(); parameters.len()];
    for state in &holder_states {
        for loan in 0..loan_count {
            for local in 0..locals {
                if state.contains(loan * locals + local) && !holders[loan].contains(&LocalId(local))
                {
                    holders[loan].push(LocalId(local));
                }
            }
        }
        for row in 0..parameters.len() {
            for local in 0..locals {
                if state.contains((loan_count + row) * locals + local)
                    && !parameter_holders[row].contains(&LocalId(local))
                {
                    parameter_holders[row].push(LocalId(local));
                }
            }
        }
    }
    let scope_problem = LoansInScope {
        cfg,
        holders: &holders,
        live,
        issues: &issues,
    };
    let mut loan_states = forward_fixpoint(cfg, &scope_problem);
    let mut scope_at: Vec<Vec<LoanId>> = Vec::with_capacity(cfg.points.len());
    let mut loans: Vec<Loan> = Vec::with_capacity(loan_count);
    for (index, &point) in cfg.points.iter().enumerate() {
        scope_problem.end_dead_loans(index, &mut loan_states[index]);
        scope_at.push(loan_states[index].iter().map(LoanId).collect());
        if let Some(loan) = issues[index] {
            let block = &body.blocks[point.block.0];
            let statement = &block.statements[point.index];
            let (kind, result, place) = match &statement.kind {
                StatementKind::SharedBorrow { result, place } => {
                    (BorrowKind::Shared, *result, place)
                }
                StatementKind::ExclusiveBorrow { result, place } => {
                    (BorrowKind::Exclusive, *result, place)
                }
                _ => unreachable!("a loan is created by a borrow"),
            };
            let mut parents = Vec::new();
            if place.through_reference() {
                for parent in 0..loan_count {
                    if holder_states[index].contains(parent * locals + place.base.0) {
                        parents.push(LoanId(parent));
                    }
                }
            }
            loans.push(Loan {
                id: loan,
                kind,
                holder: result,
                place: place.clone(),
                resolved: Vec::new(),
                parents,
                point,
                position: statement.position,
                last_use: None,
            });
        }
    }
    // The resolved places of a reborrow come from its parents; a loan that
    // borrows through the reference of a parameter, directly or through a
    // local that holds it, is rooted at the parameter; a loop may create a
    // parent after its derived loan in the order of the points.
    loop {
        let mut changed = false;
        for loan in 0..loan_count {
            let (place, parents) = (loans[loan].place.clone(), loans[loan].parents.clone());
            let index = cfg.index_of(loans[loan].point);
            let resolved = if place.through_reference() {
                let tail = &place.projections[1..];
                let mut resolved = Vec::new();
                for parent in &parents {
                    for borrowed in &loans[parent.0].resolved {
                        resolved.push(borrowed.clone().append(tail));
                    }
                }
                for parameter in callers_held(
                    &holder_states,
                    &parameters,
                    loan_count,
                    locals,
                    index,
                    place.base,
                ) {
                    push_unique(&mut resolved, Place::local(parameter).append(tail));
                }
                resolved
            } else {
                vec![place.clone()]
            };
            if resolved != loans[loan].resolved {
                loans[loan].resolved = resolved;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for loan in 0..loan_count {
        let mut last: Option<(usize, Position)> = None;
        for (index, &point) in cfg.points.iter().enumerate() {
            if !scope_at[index].contains(&LoanId(loan)) {
                continue;
            }
            let used = holders[loan].iter().any(|holder| {
                live[index].contains(holder.0) && uses_holder_at(body, point, *holder)
            });
            if used {
                last = Some((index, position_of(body, point)));
            }
        }
        loans[loan].last_use = last.map(|(_, position)| position);
    }
    let loans_in_scope = cfg
        .points
        .iter()
        .zip(&scope_at)
        .map(|(&point, loans)| LoansAtPoint {
            point,
            loans: loans.clone(),
        })
        .collect();

    let mut analysis = BorrowAnalysis {
        loans,
        holders,
        parameters,
        parameter_holders,
        loans_in_scope,
        conflicts: Vec::new(),
        parameter_conflicts: Vec::new(),
        diagnostics: Vec::new(),
        scope_at,
    };
    check_conflicts(body, cfg, implicit_releases, &holder_states, &mut analysis);
    analysis
}

fn position_of(body: &Body, point: Point) -> Position {
    let block = &body.blocks[point.block.0];
    if point.index == block.statements.len() {
        block.terminator.position
    } else {
        block.statements[point.index].position
    }
}

fn uses_holder_at(body: &Body, point: Point, holder: LocalId) -> bool {
    crate::dataflow::locals_used_at(body, point).contains(&holder)
}

/// The first use of a holder of `loan` from the point of index `from`, the
/// one closest to it; a definition of a holder ends the search for it.
fn first_later_use(
    body: &Body,
    cfg: &Cfg,
    holders: &[LocalId],
    from: usize,
    skip_self: bool,
) -> Option<Position> {
    let mut best: Option<(usize, Position)> = None;
    for holder in holders {
        let mut queue = VecDeque::from([(from, 0usize)]);
        let mut visited = vec![false; cfg.points.len()];
        visited[from] = true;
        while let Some((index, depth)) = queue.pop_front() {
            let point = cfg.points[index];
            if !(skip_self && index == from) && uses_holder_at(body, point, *holder) {
                if best
                    .as_ref()
                    .is_none_or(|(best_depth, _)| depth < *best_depth)
                {
                    best = Some((depth, position_of(body, point)));
                }
                break;
            }
            let defines = defines_local(body, point, *holder);
            if defines && index != from {
                continue;
            }
            for &edge in &cfg.out_edges[index] {
                let next = cfg.index_of(cfg.edges[edge].to);
                if !visited[next] {
                    visited[next] = true;
                    queue.push_back((next, depth + 1));
                }
            }
        }
    }
    best.map(|(_, position)| position)
}

/// The first use of a holder of a loan from the point of index `from`.
pub fn later_use_from(
    body: &Body,
    cfg: &Cfg,
    holders: &[LocalId],
    from: usize,
) -> Option<Position> {
    first_later_use(body, cfg, holders, from, false)
}

/// The origins of the value a return returns, at one exit of the function
/// (decision D-AZ-0143-1, rule S2a-1 of
/// `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`, section 2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResultOrigins {
    /// The exit, always [`ExitKind::Return`]: the other three exits carry no
    /// result and are not recorded.
    pub exit: ExitKind,
    /// The point of the exit: the terminator of the return.
    pub point: Point,
    /// The position of the return.
    pub position: Position,
    /// The places the returned value may borrow, each once, in the order of
    /// the loans in scope at the exit. An origin `p.q`, where `p` is a
    /// parameter, names the place `(*p).q`: a path into the referent of the
    /// reference the caller passed, which the caller can relate to its own
    /// loans (the part (b) of AZ-0143). An origin based on any other local
    /// is a borrow that escapes its owner: the walk of the exits refuses it
    /// with `E-MEM-ESCAPE`, and it is recorded here with its base so that a
    /// diagnostic can name it. No origin: the returned value is not a
    /// reference, or borrows nothing this function borrowed.
    pub origins: Vec<Place>,
}

/// The places the reference `local` may hold at the point of index `index`
/// points into: the resolved places of every loan in scope there whose
/// reference `local` may hold, and, for a local that may hold the reference
/// of a parameter, the parameter itself, since the reference the caller
/// passed points into its own referent.
fn reference_origins(borrows: &BorrowAnalysis, index: usize, local: LocalId) -> Vec<Place> {
    let mut origins = Vec::new();
    for loan in &borrows.scope_at[index] {
        if borrows.holders[loan.0].contains(&local) {
            for place in &borrows.loans[loan.0].resolved {
                push_unique(&mut origins, place.clone());
            }
        }
    }
    for (row, holders) in borrows.parameter_holders.iter().enumerate() {
        if holders.contains(&local) {
            push_unique(&mut origins, Place::local(borrows.parameters[row]));
        }
    }
    origins
}

/// The origins of the result at each exit of kind `Return` (rule S2a-1 of
/// decision D-AZ-0143-1): a projection of the loans in scope at each return.
/// It reads three tables the analysis computes and writes a fourth; it emits
/// nothing, refuses nothing and accepts nothing by itself.
///
/// - `return r`, `r` a plain local: the places the reference `r` may hold
///   points into.
/// - `return &p.q` where `p.q` goes through no reference: the place itself.
/// - `return &(*r).q`: the places the reference `r` may hold points into,
///   each followed by the projections `q`.
/// - A return of no value, or of a place that is not a plain local, which
///   holds no reference (a reference is held by a plain local alone, rule L1
///   of decision D-AZ-0142-1): no origin.
///
/// The entries are in the order of the points of the exits.
pub fn result_origins(body: &Body, cfg: &Cfg, borrows: &BorrowAnalysis) -> Vec<ResultOrigins> {
    let mut result = Vec::new();
    for edge in &cfg.edges {
        if edge.exit != Some(ExitKind::Return) {
            continue;
        }
        let index = cfg.index_of(edge.from);
        let block = &body.blocks[edge.from.block.0];
        let origins = match &block.terminator.kind {
            TerminatorKind::Return(Operand::Place(place)) if place.is_plain_local() => {
                reference_origins(borrows, index, place.base)
            }
            TerminatorKind::Return(Operand::Borrow { place, .. }) => {
                if place.through_reference() {
                    let tail = &place.projections[1..];
                    let mut origins = Vec::new();
                    for origin in reference_origins(borrows, index, place.base) {
                        push_unique(&mut origins, origin.append(tail));
                    }
                    origins
                } else {
                    vec![place.clone()]
                }
            }
            _ => Vec::new(),
        };
        result.push(ResultOrigins {
            exit: ExitKind::Return,
            point: edge.from,
            position: edge.position,
            origins,
        });
    }
    result
}

fn defines_local(body: &Body, point: Point, local: LocalId) -> bool {
    let block = &body.blocks[point.block.0];
    if point.index == block.statements.len() {
        return false;
    }
    crate::access::definition(&block.statements[point.index].kind)
        .is_some_and(|target| target.base == local && target.is_plain_local())
}

fn check_conflicts(
    body: &Body,
    cfg: &Cfg,
    implicit_releases: &[(Point, Place)],
    holder_states: &[BitSet],
    analysis: &mut BorrowAnalysis,
) {
    let locals = body.locals.len();
    let loan_count = analysis.loans.len();
    let parameters = reference_parameters(body);
    let mut reported: Vec<(usize, LoanId, String)> = Vec::new();
    for (index, &point) in cfg.points.iter().enumerate() {
        let block = &body.blocks[point.block.0];
        let (position, mut accesses) = if point.index == block.statements.len() {
            (
                block.terminator.position,
                terminator_accesses(&block.terminator.kind),
            )
        } else {
            (
                block.statements[point.index].position,
                statement_accesses(&block.statements[point.index].kind),
            )
        };
        for (release_point, target) in implicit_releases {
            if *release_point == point {
                accesses.push(crate::access::Access {
                    place: target.clone(),
                    kind: AccessKind::MoveOut,
                    role: "release of the old value",
                });
            }
        }
        for access in &accesses {
            let through = access.place.through_reference();
            // An access through a reference goes into the referent of the
            // reference its base holds: the places of the loans the base may
            // hold, and the referent of a reference parameter whose reference
            // the base may hold (the parameter itself, or a local that
            // received it by a copy, a move or a reborrow).
            let held =
                |row: usize| holder_states[index].contains(row * locals + access.place.base.0);
            let own: Vec<LoanId> = if through {
                (0..loan_count)
                    .filter(|loan| held(*loan) && analysis.scope_at[index].contains(&LoanId(*loan)))
                    .map(LoanId)
                    .collect()
            } else {
                Vec::new()
            };
            let callers: Vec<LocalId> = if through {
                parameters
                    .iter()
                    .enumerate()
                    .filter(|(row, _)| held(loan_count + row))
                    .map(|(_, parameter)| *parameter)
                    .collect()
            } else {
                Vec::new()
            };
            let mut resolved: Vec<Place> = if through {
                own.iter()
                    .flat_map(|loan| {
                        analysis.loans[loan.0]
                            .resolved
                            .iter()
                            .map(|place| place.clone().append(&access.place.projections[1..]))
                    })
                    .collect()
            } else {
                vec![access.place.clone()]
            };
            for parameter in &callers {
                push_unique(
                    &mut resolved,
                    Place::local(*parameter).append(&access.place.projections[1..]),
                );
            }
            let access_name = match access.role {
                "shared borrow" | "exclusive borrow" => {
                    borrow_name(access_kind_to_borrow(access.kind))
                }
                _ => access.role,
            };
            // A write through a shared reference of the caller: the rule of
            // a write through a shared borrow, for a reference no loan of
            // this function created. The message names the access; an
            // exclusive borrow is not a write. The reference of a caller is
            // no loan, so `conflicts` records nothing here: the entry of the
            // access is in the table of the conflicts of the callers
            // (AZ-0147, [`ParameterConflict`]).
            if access.kind == AccessKind::Write
                && let Some(parameter) = callers.iter().find(|parameter| {
                    body.locals[parameter.0].kind == crate::facts::LocalKind::SharedRef
                })
            {
                let reference = &body.locals[parameter.0];
                let mut diagnostic = Diagnostic::new(
                    DiagnosticKind::Access,
                    position,
                    place_name(body, &access.place),
                    format!("{} through a shared reference", write_name(body, access)),
                );
                diagnostic = diagnostic.with_label(
                    reference.position,
                    format!("`{}` is a shared reference of the caller", reference.name),
                );
                analysis.diagnostics.push(diagnostic);
                analysis.parameter_conflicts.push(ParameterConflict {
                    parameter: *parameter,
                    point,
                    position,
                    kind: DiagnosticKind::Access,
                    access: access_name.to_string(),
                });
                // One diagnostic per access.
                continue;
            }
            for loan in analysis.scope_at[index].clone() {
                let borrowed = &analysis.loans[loan.0];
                if own.contains(&loan) {
                    if access.kind == AccessKind::Write && borrowed.kind == BorrowKind::Shared {
                        let name = place_name(body, &borrowed.place);
                        let mut diagnostic = Diagnostic::new(
                            DiagnosticKind::Access,
                            position,
                            place_name(body, &access.place),
                            format!("{} through a shared borrow", write_name(body, access)),
                        );
                        diagnostic = diagnostic.with_label(
                            borrowed.position,
                            format!("shared borrow of `{name}` here"),
                        );
                        if let Some(use_position) =
                            first_later_use(body, cfg, &analysis.holders[loan.0], index, true)
                        {
                            diagnostic =
                                diagnostic.with_label(use_position, "the borrow later used here");
                        }
                        analysis.diagnostics.push(diagnostic);
                        analysis.conflicts.push(Conflict {
                            loan,
                            point,
                            position,
                            kind: DiagnosticKind::Access,
                            access: access_name.to_string(),
                        });
                        // One diagnostic per access.
                        break;
                    }
                    continue;
                }
                let compatible =
                    access.kind == AccessKind::Read && borrowed.kind == BorrowKind::Shared;
                let overlaps = resolved.iter().any(|place| {
                    borrowed
                        .resolved
                        .iter()
                        .any(|other| places_overlap(place, other))
                });
                if compatible || !overlaps {
                    continue;
                }
                let key = (index, loan, access_name.to_string());
                if reported.contains(&key) {
                    continue;
                }
                reported.push(key);
                // The message names the place of the access; the label names
                // the place of the first loan.
                let name = place_name(body, &access.place);
                let borrowed_name = place_name(body, &borrowed.place);
                let later_use = first_later_use(body, cfg, &analysis.holders[loan.0], index, false);
                let first = format!("{} of `{borrowed_name}` here", borrow_name(borrowed.kind));
                let is_borrow = matches!(access.role, "shared borrow" | "exclusive borrow");
                let diagnostic = match (access.kind, is_borrow) {
                    (_, true) => {
                        let mut diagnostic = Diagnostic::new(
                            DiagnosticKind::Conflict,
                            position,
                            name.clone(),
                            format!("conflicting {} of `{name}`", access_name),
                        );
                        diagnostic = diagnostic.with_label(borrowed.position, first);
                        if let Some(use_position) = later_use {
                            diagnostic =
                                diagnostic.with_label(use_position, "first borrow later used here");
                        }
                        diagnostic
                    }
                    (AccessKind::Read, false) => {
                        let mut diagnostic = Diagnostic::new(
                            DiagnosticKind::Access,
                            position,
                            name.clone(),
                            format!("use of `{name}` while it is exclusively borrowed"),
                        );
                        diagnostic = diagnostic.with_label(borrowed.position, first);
                        if let Some(use_position) = later_use {
                            diagnostic =
                                diagnostic.with_label(use_position, "the borrow later used here");
                        }
                        diagnostic
                    }
                    (AccessKind::MoveOut, false) => {
                        let mut diagnostic = Diagnostic::new(
                            DiagnosticKind::MovedWhileLoaned,
                            position,
                            name.clone(),
                            format!("move out of `{name}` because it is borrowed"),
                        );
                        diagnostic = diagnostic.with_label(borrowed.position, first);
                        if let Some(use_position) = later_use {
                            diagnostic =
                                diagnostic.with_label(use_position, "the borrow later used here");
                        }
                        diagnostic
                    }
                    (AccessKind::Write, false) => {
                        let mut diagnostic = Diagnostic::new(
                            DiagnosticKind::Access,
                            position,
                            name.clone(),
                            format!(
                                "assignment to `{name}` while it is {} borrowed",
                                borrowed.kind
                            ),
                        );
                        diagnostic = diagnostic.with_label(borrowed.position, first);
                        if let Some(use_position) = later_use {
                            diagnostic =
                                diagnostic.with_label(use_position, "the borrow later used here");
                        }
                        diagnostic
                    }
                };
                let kind = diagnostic.kind;
                analysis.diagnostics.push(diagnostic);
                analysis.conflicts.push(Conflict {
                    loan,
                    point,
                    position,
                    kind,
                    access: access_name.to_string(),
                });
                // One diagnostic per access.
                break;
            }
        }
    }
}

fn access_kind_to_borrow(kind: AccessKind) -> BorrowKind {
    match kind {
        AccessKind::Write => BorrowKind::Exclusive,
        _ => BorrowKind::Shared,
    }
}

/// How an access that writes is named in a message: what it does and the
/// place it does it to. An exclusive borrow is a write for the rules, and
/// the message says so (the review VERIFY-22).
fn write_name(body: &Body, access: &Access) -> String {
    let name = place_name(body, &access.place);
    match access.role {
        "exclusive borrow" => format!("exclusive borrow of `{name}`"),
        "assignment" => format!("assignment to `{name}`"),
        "returned borrow" => format!("returned exclusive borrow of `{name}`"),
        _ => format!("write of `{name}`"),
    }
}
