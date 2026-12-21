//! The dependence test.
//!
//! Two accesses conflict when they may touch the same list and one of them
//! writes. For a pair of conflicting accesses with the index functions
//! `f(x) = c_a + alpha.x + beta.n` and `g(y) = c_b + alpha.y + beta.n`, the
//! pairs of points that touch the same element are exactly the pairs with
//! `alpha.(y - x) = c_a - c_b`: the set of their differences is the lattice
//! `L = { d in Z^depth : alpha.d = delta }`.
//!
//! The test decides a pair only when the two index functions have the same
//! coefficients. A pair whose coefficients differ is *undecided* and the nest
//! is refused. That is the bound the research of
//! AZ-0053 recommends: "a computation owned by Azro limited to the dependences
//! with a constant difference" (section 11.2).
//!
//! A list whose every access is an update `x = x op e` of an integer, with
//! one operator and an `e` that never reads the list, is a *reduction*: the
//! additions, the subtractions and the multiplications of Azro integers wrap,
//! so the updates commute and their order may change (AZ-0053, section 3.2).
//! Its accesses are not dependences. A float accumulator is never a
//! reduction: the order of its additions changes the result.

use crate::nest::{Access, BaseId, Elem, Expr, IntOp, Kind, Nest};
use crate::{AliasPolicy, Limits, Refused, Undecided};

/// One pair of conflicting accesses and the lattice of their differences.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependence {
    /// The first access, in program order.
    pub from: usize,
    /// The second access, in program order.
    pub to: usize,
    /// The statement of the first access.
    pub from_stmt: usize,
    /// The statement of the second access.
    pub to_stmt: usize,
    /// The common coefficient of each counter in the two index functions.
    pub alpha: Vec<i64>,
    /// The constant of the first index minus the constant of the second.
    pub delta: i64,
}

impl Dependence {
    /// Whether `d` is a difference of the dependence.
    pub fn contains(&self, d: &[i64]) -> bool {
        if d.len() != self.alpha.len() {
            return false;
        }
        let mut sum = i128::from(self.delta);
        for (a, x) in self.alpha.iter().zip(d) {
            sum -= i128::from(*a) * i128::from(*x);
        }
        sum == 0
    }
}

/// The result of the test on one nest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Analysis {
    /// The lists whose every access is an update of an integer reduction.
    pub reductions: Vec<BaseId>,
    /// The pairs of conflicting accesses that are not reductions.
    pub dependences: Vec<Dependence>,
    /// The pairs of classes of names that the fast path must find distinct
    /// at run time, sorted and without repetition.
    pub guard_pairs: Vec<(usize, usize)>,
}

/// For each statement, the operator of its update `x = x op e` when its value
/// has that form and `e` does not read `x`; `None` otherwise.
fn updates(nest: &Nest) -> Vec<Option<IntOp>> {
    nest.body
        .iter()
        .map(|stmt| match &stmt.value {
            Expr::IntOp { op, lhs, rhs } => match &**lhs {
                Expr::Read { base, index }
                    if *base == stmt.target
                        && *index == stmt.index
                        && !rhs.reads_base(stmt.target) =>
                {
                    Some(*op)
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// Whether `base` is an integer reduction of the nest.
fn is_reduction(nest: &Nest, accesses: &[Access], updates: &[Option<IntOp>], base: BaseId) -> bool {
    let info = &nest.bases[base];
    if info.elem != Elem::Int {
        return false;
    }
    let mut operator: Option<IntOp> = None;
    let mut writes = 0;
    for a in accesses.iter().filter(|a| a.base == base) {
        if nest
            .bases
            .iter()
            .enumerate()
            .any(|(other, b)| other != base && b.class == info.class)
        {
            return false;
        }
        let stmt_op = updates[a.stmt];
        match a.kind {
            Kind::Write => {
                if stmt_op.is_none() {
                    return false;
                }
                writes += 1;
            }
            Kind::Read => {
                let Some(read_op) = a.update else {
                    return false;
                };
                if stmt_op != Some(read_op) {
                    return false;
                }
                match operator {
                    None => operator = Some(read_op),
                    Some(previous) if previous != read_op => return false,
                    Some(_) => {}
                }
            }
        }
    }
    writes > 0
}

/// Runs the dependence test on a nest inside the bounded subset.
pub fn analyze(nest: &Nest, limits: &Limits, policy: AliasPolicy) -> Result<Analysis, Refused> {
    nest.check(limits)?;
    let accesses = nest.accesses();
    let updates = updates(nest);
    let mut reductions = Vec::new();
    for base in 0..nest.bases.len() {
        if accesses.iter().any(|a| a.base == base) && is_reduction(nest, &accesses, &updates, base)
        {
            reductions.push(base);
        }
    }
    let mut dependences = Vec::new();
    let mut guard_pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..accesses.len() {
        for j in i..accesses.len() {
            let (a, b) = (&accesses[i], &accesses[j]);
            if i == j || (a.kind == Kind::Read && b.kind == Kind::Read) {
                continue;
            }
            if reductions.contains(&a.base) || reductions.contains(&b.base) {
                continue;
            }
            let (ca, cb) = (nest.bases[a.base].class, nest.bases[b.base].class);
            if ca != cb {
                let pair = (ca.min(cb), ca.max(cb));
                if nest.proven_distinct.contains(&pair) {
                    continue;
                }
                if policy == AliasPolicy::GuardIdentity {
                    if !guard_pairs.contains(&pair) {
                        guard_pairs.push(pair);
                    }
                    continue;
                }
            }
            let undecided = |reason| Refused::Undecided {
                reason,
                first: a.stmt,
                second: b.stmt,
            };
            if a.index.counters != b.index.counters || a.index.params != b.index.params {
                return Err(undecided(Undecided::UnequalCoefficients));
            }
            let Some(delta) = a.index.constant.checked_sub(b.index.constant) else {
                return Err(undecided(Undecided::UnequalCoefficients));
            };
            dependences.push(Dependence {
                from: i,
                to: j,
                from_stmt: a.stmt,
                to_stmt: b.stmt,
                alpha: a.index.counters.clone(),
                delta,
            });
        }
    }
    guard_pairs.sort_unstable();
    Ok(Analysis {
        reductions,
        dependences,
        guard_pairs,
    })
}
