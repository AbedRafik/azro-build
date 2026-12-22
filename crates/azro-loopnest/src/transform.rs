//! The recommended transformations, their legality and the guard of the fast
//! path.
//!
//! Every function takes a nest inside the bounded subset, runs the dependence
//! test, proves the transformation legal and returns the rewritten nest with
//! the claims a checker verifies: the transformation, the map from the
//! original counters to the counters of the new nest, the dependences of the
//! original nest and the guard.
//!
//! When the transformation cannot be proved legal, or when the nest is
//! outside the subset, the function returns [`Refused`] and the caller keeps
//! the original nest: it is the fallback of the guard.

use crate::affine::{Affine, MAX_COEFFICIENT};
use crate::dependence::{self, Analysis, Dependence};
use crate::legality;
use crate::nest::{Expr, Loop, Nest, Stmt};
use crate::recognize::expr_of_affine;
use crate::{AliasPolicy, Limits, OutOfSubset, Refused};

/// The largest size of a tile.
pub const MAX_TILE: i64 = 64;

/// The transformation applied to a nest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Transformation {
    /// The loops `p` and `q` exchange their positions.
    Interchange { p: usize, q: usize },
    /// The counter of loop `q` becomes `q + factor * p` (`p < q`).
    Skew { p: usize, q: usize, factor: i64 },
    /// The first `tiles.len()` loops are split into a loop of tiles and a
    /// loop inside a tile; `tiles[k]` is the size of the tile of loop `k`.
    Tile { tiles: Vec<i64> },
    /// Two nests with the same loops become one nest.
    Fuse,
    /// One nest becomes two nests; the statements from `at` move to the second.
    Split { at: usize },
}

/// The result of a transformation.
#[derive(Debug, Clone, PartialEq)]
pub struct Rewritten {
    /// The transformation.
    pub transformation: Transformation,
    /// The new nest; for a fission, the first of the two nests.
    pub nest: Nest,
    /// The second nest of a fission.
    pub second: Option<Nest>,
    /// For a fusion, the second of the two original nests; the reference of
    /// the equivalence runs the original nest, then this one.
    pub original_second: Option<Nest>,
    /// For each counter of the original nest, its value as a function of the
    /// counters of the new nest.
    pub counter_map: Vec<Affine>,
    /// The dependences of the original nest.
    pub dependences: Vec<Dependence>,
    /// The guard of the fast path.
    pub guard: Guard,
}

/// A bound on the indexes of one list, as functions of the parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexBound {
    /// The list.
    pub base: usize,
    /// Candidates for the smallest index; each is at most the true minimum.
    pub lower: Vec<Affine>,
    /// Candidates for the largest index; each is at least the true maximum.
    pub upper: Vec<Affine>,
    /// The parameter that holds the length of the list.
    pub len: usize,
}

/// The facts of run time the fast path needs.
///
/// The guard is evaluated once, before the nest. When it does not hold, the
/// original nest runs: its semantics is that of the program before the
/// transformation. The guard evaluates no expression of the user: it compares
/// the parameters of the nest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Guard {
    /// Every parameter is at most this large in absolute value; the bound
    /// keeps every index and every bound of the two nests inside an `i64`.
    pub param_limit: i64,
    /// Every index of every access stays inside its list.
    pub index_bounds: Vec<IndexBound>,
    /// The pairs of classes of names that must be two different objects.
    pub distinct: Vec<(usize, usize)>,
}

impl Guard {
    /// Whether the guard holds for the parameters `params`; `same_object`
    /// tells whether two classes of names designate the same object.
    pub fn holds(&self, params: &[i64], same_object: &dyn Fn(usize, usize) -> bool) -> bool {
        if params
            .iter()
            .any(|p| p.unsigned_abs() > self.param_limit as u64)
        {
            return false;
        }
        for bound in &self.index_bounds {
            let Some(len) = params.get(bound.len) else {
                return false;
            };
            for lower in &bound.lower {
                if !lower.evaluate(&[], params).is_some_and(|v| v >= 0) {
                    return false;
                }
            }
            for upper in &bound.upper {
                if !upper.evaluate(&[], params).is_some_and(|v| v < *len) {
                    return false;
                }
            }
        }
        self.distinct.iter().all(|(a, b)| !same_object(*a, *b))
    }
}

fn too_large() -> Refused {
    Refused::OutOfSubset(OutOfSubset::CoefficientTooLarge)
}

fn violated(dep: &Dependence, distance: Vec<i64>) -> Refused {
    Refused::Violated {
        first: dep.from_stmt,
        second: dep.to_stmt,
        distance,
    }
}

fn prepare(nest: &Nest, limits: &Limits, policy: AliasPolicy) -> Result<Analysis, Refused> {
    for (level, lp) in nest.loops.iter().enumerate() {
        if lp.step != 1 {
            return Err(Refused::NonUnitStep { level });
        }
    }
    dependence::analyze(nest, limits, policy)
}

/// The range of each counter of a nest, as candidates in the parameters.
///
/// The result is `None` when a bound does not combine with the ranges of the
/// outer counters: the nest is then refused.
fn counter_ranges(nest: &Nest) -> Option<Vec<(Vec<Affine>, Vec<Affine>)>> {
    let mut ranges: Vec<(Vec<Affine>, Vec<Affine>)> = Vec::new();
    for lp in &nest.loops {
        let mut lower = Vec::new();
        for low in &lp.lowers {
            lower.extend(low.param_range(&ranges)?.0);
        }
        let mut upper = Vec::new();
        for stop in &lp.uppers {
            let last = Affine::constant(-1).add(stop)?;
            upper.extend(last.param_range(&ranges)?.1);
        }
        if lower.is_empty() || upper.is_empty() {
            return None;
        }
        ranges.push((lower, upper));
    }
    Some(ranges)
}

/// Whether every counter, bound and index of a nest fits in an `i64` when
/// every parameter is at most `limit` in absolute value.
fn overflow_safe(nest: &Nest, limit: i128) -> bool {
    let max = i128::from(i64::MAX);
    let mut counter_bounds: Vec<i128> = Vec::new();
    for lp in &nest.loops {
        let mut largest = 0;
        for e in lp.lowers.iter().chain(&lp.uppers) {
            largest = largest.max(e.bound(&counter_bounds, limit));
        }
        // The counter stays below every upper bound and the step adds one.
        counter_bounds.push(largest + 1);
    }
    for stmt in &nest.body {
        if stmt.index.bound(&counter_bounds, limit) > max {
            return false;
        }
        let mut reads = Vec::new();
        stmt.value.collect_reads(&mut reads);
        for (_, index) in reads {
            if index.bound(&counter_bounds, limit) > max {
                return false;
            }
        }
    }
    true
}

/// The largest power of two that bounds every parameter while every counter,
/// bound and index of the nests fits in an `i64`.
fn param_limit(nests: &[&Nest]) -> Option<i64> {
    (0..=62)
        .rev()
        .map(|k| 1i64 << k)
        .find(|limit| nests.iter().all(|n| overflow_safe(n, i128::from(*limit))))
}

/// Builds the guard of the fast path for a rewriting of `original`.
fn guard(original: &Nest, rewritten: &[&Nest], analysis: &Analysis) -> Result<Guard, Refused> {
    let ranges = counter_ranges(original).ok_or_else(too_large)?;
    let mut index_bounds: Vec<IndexBound> = Vec::new();
    for a in original.accesses() {
        let (lower, upper) = a.index.param_range(&ranges).ok_or_else(too_large)?;
        match index_bounds.iter_mut().find(|b| b.base == a.base) {
            Some(b) => {
                b.lower.extend(lower);
                b.upper.extend(upper);
            }
            None => index_bounds.push(IndexBound {
                base: a.base,
                lower,
                upper,
                len: original.bases[a.base].len,
            }),
        }
    }
    let mut nests: Vec<&Nest> = vec![original];
    nests.extend(rewritten.iter().copied());
    let param_limit = param_limit(&nests).ok_or_else(too_large)?;
    let limit = i128::from(param_limit);
    if index_bounds
        .iter()
        .flat_map(|b| b.lower.iter().chain(&b.upper))
        .any(|e| e.bound(&[], limit) > i128::from(i64::MAX))
    {
        return Err(too_large());
    }
    Ok(Guard {
        param_limit,
        index_bounds,
        distinct: analysis.guard_pairs.clone(),
    })
}

fn compose_loop(lp: &Loop, map: &[Affine]) -> Option<Loop> {
    Some(Loop {
        lowers: lp
            .lowers
            .iter()
            .map(|e| e.compose(map))
            .collect::<Option<_>>()?,
        uppers: lp
            .uppers
            .iter()
            .map(|e| e.compose(map))
            .collect::<Option<_>>()?,
        step: lp.step,
    })
}

fn compose_expr(expr: &Expr, map: &[Affine]) -> Option<Expr> {
    Some(match expr {
        Expr::ConstInt(c) => Expr::ConstInt(*c),
        Expr::ConstFloat(c) => Expr::ConstFloat(*c),
        // Under the map of the counters, a counter becomes an affine
        // expression of the new counters; a parameter does not change.
        Expr::Counter(k) => map.get(*k).cloned().map(|a| expr_of_affine(&a))?,
        Expr::Param(p) => Expr::Param(*p),
        Expr::Read { base, index } => Expr::Read {
            base: *base,
            index: index.compose(map)?,
        },
        Expr::IntOp { op, lhs, rhs } => Expr::IntOp {
            op: *op,
            lhs: Box::new(compose_expr(lhs, map)?),
            rhs: Box::new(compose_expr(rhs, map)?),
        },
        Expr::FloatOp { op, lhs, rhs } => Expr::FloatOp {
            op: *op,
            lhs: Box::new(compose_expr(lhs, map)?),
            rhs: Box::new(compose_expr(rhs, map)?),
        },
    })
}

fn compose_body(body: &[Stmt], map: &[Affine]) -> Option<Vec<Stmt>> {
    body.iter()
        .map(|stmt| {
            Some(Stmt {
                target: stmt.target,
                index: stmt.index.compose(map)?,
                value: compose_expr(&stmt.value, map)?,
            })
        })
        .collect()
}

fn with_body(nest: &Nest, loops: Vec<Loop>, body: Vec<Stmt>) -> Nest {
    Nest {
        params: nest.params,
        bases: nest.bases.clone(),
        loops,
        body,
        proven_distinct: nest.proven_distinct.clone(),
    }
}

fn finish(
    transformation: Transformation,
    nest: Nest,
    second: Option<Nest>,
    map: Vec<Affine>,
    analysis: Analysis,
    original: &Nest,
) -> Result<Rewritten, Refused> {
    let mut rewritten = vec![&nest];
    if let Some(second) = &second {
        rewritten.push(second);
    }
    let guard = guard(original, &rewritten, &analysis)?;
    Ok(Rewritten {
        transformation,
        nest,
        second,
        original_second: None,
        counter_map: map,
        dependences: analysis.dependences,
        guard,
    })
}

/// Interchanges the loops `p` and `q` (`p < q`).
pub fn interchange(
    nest: &Nest,
    p: usize,
    q: usize,
    limits: &Limits,
    policy: AliasPolicy,
) -> Result<Rewritten, Refused> {
    if p >= q || q >= nest.loops.len() {
        return Err(Refused::NotALoopPair);
    }
    let analysis = prepare(nest, limits, policy)?;
    for (level, lp) in nest.loops.iter().enumerate().take(q + 1).skip(p + 1) {
        for e in lp.lowers.iter().chain(&lp.uppers) {
            for k in p..q {
                if e.counter_coefficient(k) != 0 {
                    return Err(Refused::BoundUsesMovedCounter { level, counter: k });
                }
            }
        }
    }
    for dep in &analysis.dependences {
        if let Some(distance) = legality::interchange_witness(dep, p, q) {
            return Err(violated(dep, distance));
        }
    }
    let position = |k: usize| {
        if k == p {
            q
        } else if k == q {
            p
        } else {
            k
        }
    };
    let map: Vec<Affine> = (0..nest.loops.len())
        .map(|k| Affine::counter(position(k)))
        .collect();
    let mut slots: Vec<Option<Loop>> = (0..nest.loops.len()).map(|_| None).collect();
    for (k, lp) in nest.loops.iter().enumerate() {
        slots[position(k)] = Some(
            compose_loop(lp, &map).ok_or(Refused::OutOfSubset(OutOfSubset::CoefficientTooLarge))?,
        );
    }
    let loops = slots
        .into_iter()
        .collect::<Option<Vec<Loop>>>()
        .ok_or(Refused::OutOfSubset(OutOfSubset::CoefficientTooLarge))?;
    let body = compose_body(&nest.body, &map)
        .ok_or(Refused::OutOfSubset(OutOfSubset::CoefficientTooLarge))?;
    finish(
        Transformation::Interchange { p, q },
        with_body(nest, loops, body),
        None,
        map,
        analysis,
        nest,
    )
}

/// Skews loop `q` by loop `p` (`p < q`): its counter becomes `q + factor * p`.
///
/// The skew does not change the order of the points: it changes the shape of
/// the domain, so that a later interchange or tiling becomes legal. It is
/// legal for every nest in the subset.
pub fn skew(
    nest: &Nest,
    p: usize,
    q: usize,
    factor: i64,
    limits: &Limits,
    policy: AliasPolicy,
) -> Result<Rewritten, Refused> {
    if p >= q || q >= nest.loops.len() {
        return Err(Refused::NotALoopPair);
    }
    if factor == 0 || factor.unsigned_abs() > MAX_COEFFICIENT as u64 {
        return Err(Refused::BadSkewFactor);
    }
    let analysis = prepare(nest, limits, policy)?;
    let shift = Affine::counter(p).scale(factor).ok_or_else(too_large)?;
    let map: Option<Vec<Affine>> = (0..nest.loops.len())
        .map(|k| {
            Some(Affine::counter(k)).and_then(|e| if k == q { e.sub(&shift) } else { Some(e) })
        })
        .collect();
    let map = map.ok_or_else(too_large)?;
    let mut loops = Vec::with_capacity(nest.loops.len());
    for (k, lp) in nest.loops.iter().enumerate() {
        let moved_loop = if k == q {
            let mut moved = compose_loop(lp, &map).ok_or_else(too_large)?;
            for e in moved.lowers.iter_mut().chain(moved.uppers.iter_mut()) {
                // The bound on `q - factor * p` becomes a bound on `q`.
                *e = e.add(&shift).ok_or_else(too_large)?;
            }
            moved
        } else {
            compose_loop(lp, &map).ok_or_else(too_large)?
        };
        loops.push(moved_loop);
    }
    let body = compose_body(&nest.body, &map).ok_or_else(too_large)?;
    finish(
        Transformation::Skew { p, q, factor },
        with_body(nest, loops, body),
        None,
        map,
        analysis,
        nest,
    )
}

/// Tiles the first `tiles.len()` loops of the nest.
///
/// The loops of the tiles run first, in the order of the loops; the loops
/// inside a tile and the loops that are not tiled run after, in the order of
/// the loops. A tile of loop `k` is a block of `tiles[k]` consecutive values
/// of its counter that starts at its first value.
pub fn tile(
    nest: &Nest,
    tiles: &[i64],
    limits: &Limits,
    policy: AliasPolicy,
) -> Result<Rewritten, Refused> {
    let m = tiles.len();
    if m == 0 || m > nest.loops.len() || tiles.iter().any(|b| *b < 2 || *b > MAX_TILE) {
        return Err(Refused::BadTile);
    }
    if nest.loops[..m].iter().any(|lp| lp.lowers.len() != 1) {
        return Err(Refused::SeveralLowerBounds);
    }
    let analysis = prepare(nest, limits, policy)?;
    let options: Vec<Option<i64>> = (0..nest.loops.len())
        .map(|k| tiles.get(k).copied())
        .collect();
    let starts: Vec<Affine> = nest.loops[..m]
        .iter()
        .map(|lp| lp.lowers[0].clone())
        .collect();
    for dep in &analysis.dependences {
        if let Some(distance) = legality::tile_witness(dep, &options, &starts) {
            return Err(violated(dep, distance));
        }
    }
    let depth = nest.loops.len();
    let mut map: Vec<Affine> = vec![Affine::constant(0); depth];
    let mut loops: Vec<Option<Loop>> = (0..m + depth).map(|_| None).collect();
    let empty = || (Vec::<Affine>::new(), Vec::<Affine>::new());
    let mut ranges: Vec<(Vec<Affine>, Vec<Affine>)> = (0..m + depth).map(|_| empty()).collect();
    for k in 0..m {
        let b = tiles[k];
        let start = starts[k].compose(&map).ok_or_else(too_large)?;
        let mut spans = Vec::new();
        for upper in &nest.loops[k].uppers {
            let span = upper
                .compose(&map)
                .ok_or_else(too_large)?
                .sub(&start)
                .ok_or_else(too_large)?;
            spans.extend(span.param_range(&ranges).ok_or_else(too_large)?.1);
        }
        let Some(span) = spans.first() else {
            return Err(too_large());
        };
        // The loop of the tiles runs over 0, b, 2b, ... below the largest
        // span of the counter; the loop inside the tile clips it.
        let tile = Affine::counter(k);
        loops[k] = Some(Loop {
            lowers: vec![Affine::constant(0)],
            uppers: vec![span.clone()],
            step: b,
        });
        ranges[k] = (vec![Affine::constant(0)], vec![span.clone()]);
        let inside = Affine::counter(m + k);
        map[k] = start
            .clone()
            .add(&tile)
            .and_then(|e| e.add(&inside))
            .ok_or_else(too_large)?;
        ranges[m + k] = (vec![Affine::constant(0)], vec![Affine::constant(b - 1)]);
        let mut uppers = vec![Affine::constant(b)];
        for upper in &nest.loops[k].uppers {
            let moved = upper.compose(&map).ok_or_else(too_large)?;
            uppers.push(
                moved
                    .sub(&start)
                    .and_then(|e| e.sub(&tile))
                    .ok_or_else(too_large)?,
            );
        }
        loops[m + k] = Some(Loop {
            lowers: vec![Affine::constant(0)],
            uppers,
            step: 1,
        });
    }
    for (k, entry) in map.iter_mut().enumerate().skip(m) {
        *entry = Affine::counter(m + k);
    }
    for k in m..depth {
        loops[m + k] = Some(compose_loop(&nest.loops[k], &map).ok_or_else(too_large)?);
    }
    let loops = loops
        .into_iter()
        .collect::<Option<Vec<Loop>>>()
        .ok_or_else(too_large)?;
    let body = compose_body(&nest.body, &map).ok_or_else(too_large)?;
    finish(
        Transformation::Tile {
            tiles: tiles.to_vec(),
        },
        with_body(nest, loops, body),
        None,
        map,
        analysis,
        nest,
    )
}

/// Fuses two nests with the same loops into one nest.
pub fn fuse(
    first: &Nest,
    second: &Nest,
    limits: &Limits,
    policy: AliasPolicy,
) -> Result<Rewritten, Refused> {
    if first.params != second.params || first.bases != second.bases || first.loops != second.loops {
        return Err(Refused::DifferentLoops);
    }
    let split = first.body.len();
    let mut proven_distinct = first.proven_distinct.clone();
    for pair in &second.proven_distinct {
        if !proven_distinct.contains(pair) {
            proven_distinct.push(*pair);
        }
    }
    proven_distinct.sort_unstable();
    let fused = Nest {
        params: first.params,
        bases: first.bases.clone(),
        loops: first.loops.clone(),
        body: first
            .body
            .iter()
            .chain(second.body.iter())
            .cloned()
            .collect(),
        proven_distinct,
    };
    let analysis = prepare(&fused, limits, policy)?;
    if let Some((position, distance)) = legality::fusion_witness(&analysis, split, fused.depth()) {
        return Err(violated(&analysis.dependences[position], distance));
    }
    let map = (0..fused.loops.len()).map(Affine::counter).collect();
    let mut rewritten = finish(
        Transformation::Fuse,
        fused.clone(),
        None,
        map,
        analysis,
        &fused,
    )?;
    rewritten.original_second = Some(second.clone());
    Ok(rewritten)
}

/// Splits one nest into two nests: the statements from `at` move to the second.
pub fn split(
    nest: &Nest,
    at: usize,
    limits: &Limits,
    policy: AliasPolicy,
) -> Result<Rewritten, Refused> {
    if at == 0 || at >= nest.body.len() {
        return Err(Refused::BadSplit);
    }
    let analysis = prepare(nest, limits, policy)?;
    if let Some((position, distance)) = legality::fission_witness(&analysis, at, nest.depth()) {
        return Err(violated(&analysis.dependences[position], distance));
    }
    let first = with_body(nest, nest.loops.clone(), nest.body[..at].to_vec());
    let second = with_body(nest, nest.loops.clone(), nest.body[at..].to_vec());
    let map = (0..nest.loops.len()).map(Affine::counter).collect();
    finish(
        Transformation::Split { at },
        first,
        Some(second),
        map,
        analysis,
        nest,
    )
}
