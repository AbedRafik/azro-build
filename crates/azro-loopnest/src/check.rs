//! The independent checker of a certificate of a transformation of a nest.
//!
//! The checker reads a [`Certificate`], the nest before the transformation and
//! the nest (or the two nests) after it. It accepts (`Pass`) only when:
//!
//! 1. its own dependence test on the nest before the transformation finds
//!    exactly the dependences, the reductions and the pairs of the guard that
//!    the certificate claims;
//! 2. its own construction of the nest that the transformation builds from
//!    the nest before it reproduces the nest after it, counter map included;
//! 3. its own queries on the lattices of the dependences find no pair of
//!    points that the new order reverses;
//! 4. the bounds of the guard name the lists and their length parameters.
//!
//! It shares no code with the pass: the arithmetic on affine expressions, the
//! dependence test, the constructions and the legality queries are written
//! here again, on the public fields of the representation. The legality query
//! is answered by a different method from the pass: a point of the lattice
//! with given zero coordinates, one coordinate at least 1 and one at most -1
//! is a nonnegative integer solution of one equation, which the checker
//! decides exactly from the smallest value of each residue class of the
//! numerical semigroup of the coefficients. A modulus above
//! [`MAX_MODULUS`] is `Inconclusive`, never a guess.
//!
//! The checker does not replay a tiling or a fusion: both are `Inconclusive`
//! with their reason. The range claims of the guard (the bounds of the
//! indexes) are checked for their shape, not proved again.

use crate::affine::MAX_COEFFICIENT;
use crate::nest::{BaseId, Elem, Expr, IntOp, Loop, Nest, Stmt};
use crate::{Affine, AliasPolicy, Dependence, Guard, Transformation};

/// The largest modulus the checker enumerates.
pub const MAX_MODULUS: i128 = 4096;

/// The claims of a transformation.
#[derive(Debug, Clone, PartialEq)]
pub struct Certificate {
    /// The transformation.
    pub transformation: Transformation,
    /// For each counter of the nest before the transformation, its value as
    /// a function of the counters of the nest after it.
    pub counter_map: Vec<Affine>,
    /// The dependences of the nest before the transformation.
    pub dependences: Vec<Dependence>,
    /// The guard of the fast path.
    pub guard: Guard,
    /// How the pass treated two lists whose storage may be the same.
    pub policy: AliasPolicy,
}

/// The verdict of the checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// The certificate is accepted.
    Pass,
    /// The certificate is wrong: the message says what the checker found.
    Fail(String),
    /// The checker cannot decide: the message says what it lacks.
    Inconclusive(String),
}

/// One access of the body, in program order.
#[derive(Debug, Clone, PartialEq)]
struct Access {
    stmt: usize,
    base: BaseId,
    index: Affine,
    write: bool,
    /// The operator of the update `x = x op e` this read is the left operand
    /// of, when it is one.
    update: Option<IntOp>,
}

fn reads(expr: &Expr, out: &mut Vec<(BaseId, Affine)>) {
    match expr {
        Expr::ConstInt(_) | Expr::ConstFloat(_) | Expr::Counter(_) | Expr::Param(_) => {}
        Expr::Read { base, index } => out.push((*base, index.clone())),
        Expr::IntOp { lhs, rhs, .. } | Expr::FloatOp { lhs, rhs, .. } => {
            reads(lhs, out);
            reads(rhs, out);
        }
    }
}

fn reads_base(expr: &Expr, base: BaseId) -> bool {
    let mut out = Vec::new();
    reads(expr, &mut out);
    out.iter().any(|(b, _)| *b == base)
}

/// The accesses of the body: for each statement its reads from left to
/// right, then its write.
fn accesses(nest: &Nest) -> Vec<Access> {
    let mut out = Vec::new();
    for (s, stmt) in nest.body.iter().enumerate() {
        let mut rs = Vec::new();
        reads(&stmt.value, &mut rs);
        let update = match &stmt.value {
            Expr::IntOp { op, lhs, rhs } => match &**lhs {
                Expr::Read { base, index }
                    if *base == stmt.target
                        && *index == stmt.index
                        && !reads_base(rhs, stmt.target) =>
                {
                    Some(*op)
                }
                _ => None,
            },
            _ => None,
        };
        for (position, (base, index)) in rs.into_iter().enumerate() {
            out.push(Access {
                stmt: s,
                base,
                index,
                write: false,
                update: if position == 0 { update } else { None },
            });
        }
        out.push(Access {
            stmt: s,
            base: stmt.target,
            index: stmt.index.clone(),
            write: true,
            update: None,
        });
    }
    out
}

/// Whether a list is an integer reduction: every write is an update
/// `x = x op e` whose `e` does not read `x`, every read is the left operand
/// of the update of its statement with one operator, and no other list
/// shares its class.
fn reduction(nest: &Nest, all: &[Access], base: BaseId) -> bool {
    let info = &nest.bases[base];
    if info.elem != Elem::Int
        || nest
            .bases
            .iter()
            .enumerate()
            .any(|(o, b)| o != base && b.class == info.class)
    {
        return false;
    }
    let mut operator = None;
    let mut writes = 0;
    for a in all.iter().filter(|a| a.base == base) {
        let stmt_update = match &nest.body[a.stmt].value {
            Expr::IntOp { op, lhs, rhs } => match &**lhs {
                Expr::Read { base, index }
                    if *base == nest.body[a.stmt].target
                        && *index == nest.body[a.stmt].index
                        && !reads_base(rhs, nest.body[a.stmt].target) =>
                {
                    Some(*op)
                }
                _ => None,
            },
            _ => None,
        };
        if a.write {
            if stmt_update.is_none() {
                return false;
            }
            writes += 1;
        } else {
            // The read is the left operand of the update of its statement,
            // and one operator serves the whole list.
            let Some(current) = a.update.filter(|op| Some(*op) == stmt_update) else {
                return false;
            };
            if operator.is_some_and(|op| op != current) {
                return false;
            }
            operator = Some(current);
        }
    }
    writes > 0
}

/// The dependence test of the checker.
struct Test {
    dependences: Vec<Dependence>,
    guard_pairs: Vec<(usize, usize)>,
}

fn test(nest: &Nest, certificate: &Certificate) -> Result<Test, Verdict> {
    let all = accesses(nest);
    let reductions: Vec<BaseId> = (0..nest.bases.len())
        .filter(|&b| all.iter().any(|a| a.base == b) && reduction(nest, &all, b))
        .collect();
    let mut dependences = Vec::new();
    let mut guard_pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..all.len() {
        for j in i..all.len() {
            let (a, b) = (&all[i], &all[j]);
            if i == j
                || (!a.write && !b.write)
                || reductions.contains(&a.base)
                || reductions.contains(&b.base)
            {
                continue;
            }
            let (ca, cb) = (nest.bases[a.base].class, nest.bases[b.base].class);
            if ca != cb {
                let pair = (ca.min(cb), ca.max(cb));
                if nest.proven_distinct.contains(&pair) {
                    continue;
                }
                if certificate.policy == AliasPolicy::GuardIdentity {
                    if !guard_pairs.contains(&pair) {
                        guard_pairs.push(pair);
                    }
                    continue;
                }
            }
            if a.index.counters != b.index.counters
                || a.index.params != b.index.params
                || a.index.div != 1
                || b.index.div != 1
            {
                return Err(Verdict::Inconclusive(format!(
                    "the pair of accesses {i} and {j} has index functions the checker does not decide"
                )));
            }
            let Some(delta) = a.index.constant.checked_sub(b.index.constant) else {
                return Err(Verdict::Inconclusive(
                    "a difference of constants overflows".to_owned(),
                ));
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
    Ok(Test {
        dependences,
        guard_pairs,
    })
}

// The arithmetic of the checker on affine expressions, on their fields.

fn bounded(values: &[i64]) -> bool {
    values
        .iter()
        .all(|c| c.unsigned_abs() <= MAX_COEFFICIENT as u64)
}

fn add(a: &Affine, b: &Affine) -> Option<Affine> {
    let n = a.counters.len().max(b.counters.len());
    let m = a.params.len().max(b.params.len());
    let mut counters = Vec::with_capacity(n);
    for k in 0..n {
        counters.push(
            a.counters
                .get(k)
                .copied()
                .unwrap_or(0)
                .checked_add(b.counters.get(k).copied().unwrap_or(0))?,
        );
    }
    let mut params = Vec::with_capacity(m);
    for p in 0..m {
        params.push(
            a.params
                .get(p)
                .copied()
                .unwrap_or(0)
                .checked_add(b.params.get(p).copied().unwrap_or(0))?,
        );
    }
    let affine = Affine {
        constant: a.constant.checked_add(b.constant)?,
        counters,
        params,
        div: 1,
    };
    bounded(&[affine.constant])
        .then_some(affine)
        .filter(|a| bounded(&a.counters) && bounded(&a.params))
}

fn neg(a: &Affine) -> Option<Affine> {
    let counters = a
        .counters
        .iter()
        .map(|c| c.checked_neg())
        .collect::<Option<Vec<_>>>()?;
    let params = a
        .params
        .iter()
        .map(|c| c.checked_neg())
        .collect::<Option<Vec<_>>>()?;
    Some(Affine {
        constant: a.constant.checked_neg()?,
        counters,
        params,
        div: 1,
    })
}

fn scale(a: &Affine, k: i64) -> Option<Affine> {
    let counters = a
        .counters
        .iter()
        .map(|c| c.checked_mul(k))
        .collect::<Option<Vec<_>>>()?;
    let params = a
        .params
        .iter()
        .map(|c| c.checked_mul(k))
        .collect::<Option<Vec<_>>>()?;
    let affine = Affine {
        constant: a.constant.checked_mul(k)?,
        counters,
        params,
        div: 1,
    };
    (bounded(&[affine.constant]) && bounded(&affine.counters) && bounded(&affine.params))
        .then_some(affine)
}

fn sub(a: &Affine, b: &Affine) -> Option<Affine> {
    add(a, &neg(b)?)
}

/// `e` where each counter `k` is replaced by `map[k]`.
fn compose(e: &Affine, map: &[Affine]) -> Option<Affine> {
    let mut out = Affine::constant(e.constant);
    for (k, c) in e.counters.iter().enumerate() {
        if *c != 0 {
            out = add(&out, &scale(map.get(k)?, *c)?)?;
        }
    }
    out.params = e.params.clone();
    (bounded(&[out.constant]) && bounded(&out.counters) && bounded(&out.params)).then_some(out)
}

fn compose_expr(expr: &Expr, map: &[Affine]) -> Option<Expr> {
    Some(match expr {
        Expr::ConstInt(c) => Expr::ConstInt(*c),
        Expr::ConstFloat(c) => Expr::ConstFloat(*c),
        Expr::Counter(k) => expr_of(map.get(*k)?),
        Expr::Param(p) => Expr::Param(*p),
        Expr::Read { base, index } => Expr::Read {
            base: *base,
            index: compose(index, map)?,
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

/// The expression of an affine expression.
fn expr_of(a: &Affine) -> Expr {
    let mut terms: Vec<Expr> = Vec::new();
    if a.constant != 0 || (a.counters.iter().all(|c| *c == 0) && a.params.iter().all(|c| *c == 0)) {
        terms.push(Expr::ConstInt(a.constant));
    }
    for (k, c) in a.counters.iter().enumerate() {
        if *c != 0 {
            terms.push(if *c == 1 {
                Expr::Counter(k)
            } else {
                Expr::int(IntOp::Mul, Expr::ConstInt(*c), Expr::Counter(k))
            });
        }
    }
    for (p, c) in a.params.iter().enumerate() {
        if *c != 0 {
            terms.push(if *c == 1 {
                Expr::Param(p)
            } else {
                Expr::int(IntOp::Mul, Expr::ConstInt(*c), Expr::Param(p))
            });
        }
    }
    terms
        .into_iter()
        .reduce(|s, t| Expr::int(IntOp::Add, s, t))
        .unwrap_or(Expr::ConstInt(0))
}

fn compose_loop(lp: &Loop, map: &[Affine]) -> Option<Loop> {
    Some(Loop {
        lowers: lp
            .lowers
            .iter()
            .map(|e| compose(e, map))
            .collect::<Option<_>>()?,
        uppers: lp
            .uppers
            .iter()
            .map(|e| compose(e, map))
            .collect::<Option<_>>()?,
        step: lp.step,
    })
}

fn compose_body(body: &[Stmt], map: &[Affine]) -> Option<Vec<Stmt>> {
    body.iter()
        .map(|stmt| {
            Some(Stmt {
                target: stmt.target,
                index: compose(&stmt.index, map)?,
                value: compose_expr(&stmt.value, map)?,
            })
        })
        .collect()
}

fn with(nest: &Nest, loops: Vec<Loop>, body: Vec<Stmt>) -> Nest {
    Nest {
        params: nest.params,
        bases: nest.bases.clone(),
        loops,
        body,
        proven_distinct: nest.proven_distinct.clone(),
    }
}

/// The nest (or the two nests) the transformation builds, and the map of the
/// counters.
fn replay(
    before: &Nest,
    transformation: &Transformation,
) -> Result<(Nest, Option<Nest>, Vec<Affine>), Verdict> {
    let depth = before.loops.len();
    match *transformation {
        Transformation::Interchange { p, q } => {
            if p >= q || q >= depth {
                return Err(Verdict::Fail(
                    "the interchange is not a pair of distinct loops".to_owned(),
                ));
            }
            let place = |k: usize| {
                if k == p {
                    q
                } else if k == q {
                    p
                } else {
                    k
                }
            };
            let map: Vec<Affine> = (0..depth).map(|k| Affine::counter(place(k))).collect();
            let mut loops: Vec<Option<Loop>> = vec![None; depth];
            for (k, lp) in before.loops.iter().enumerate() {
                loops[place(k)] = compose_loop(lp, &map);
            }
            let Some(body) = compose_body(&before.body, &map) else {
                return Err(Verdict::Inconclusive(
                    "the interchange exceeds the coefficients".to_owned(),
                ));
            };
            let Some(loops) = loops.into_iter().collect() else {
                return Err(Verdict::Inconclusive(
                    "the interchange exceeds the coefficients".to_owned(),
                ));
            };
            Ok((with(before, loops, body), None, map))
        }
        Transformation::Skew { p, q, factor } => {
            if p >= q || q >= depth {
                return Err(Verdict::Fail(
                    "the skew is not a pair of distinct loops".to_owned(),
                ));
            }
            let mut map: Vec<Affine> = (0..depth).map(Affine::counter).collect();
            let Some(shift) = scale(&Affine::counter(p), factor) else {
                return Err(Verdict::Inconclusive(
                    "the skew exceeds the coefficients".to_owned(),
                ));
            };
            let Some(moved) = sub(&map[q], &shift) else {
                return Err(Verdict::Inconclusive(
                    "the skew exceeds the coefficients".to_owned(),
                ));
            };
            map[q] = moved;
            let mut loops = Vec::with_capacity(depth);
            for (k, lp) in before.loops.iter().enumerate() {
                let Some(mut lp) = compose_loop(lp, &map) else {
                    return Err(Verdict::Inconclusive(
                        "the skew exceeds the coefficients".to_owned(),
                    ));
                };
                if k == q {
                    for e in lp.lowers.iter_mut().chain(lp.uppers.iter_mut()) {
                        let Some(e2) = add(e, &shift) else {
                            return Err(Verdict::Inconclusive(
                                "the skew exceeds the coefficients".to_owned(),
                            ));
                        };
                        *e = e2;
                    }
                }
                loops.push(lp);
            }
            let Some(body) = compose_body(&before.body, &map) else {
                return Err(Verdict::Inconclusive(
                    "the skew exceeds the coefficients".to_owned(),
                ));
            };
            Ok((with(before, loops, body), None, map))
        }
        Transformation::Split { at } => {
            if at == 0 || at >= before.body.len() {
                return Err(Verdict::Fail(
                    "the fission is not inside the body".to_owned(),
                ));
            }
            let map = (0..depth).map(Affine::counter).collect();
            Ok((
                with(before, before.loops.clone(), before.body[..at].to_vec()),
                Some(with(
                    before,
                    before.loops.clone(),
                    before.body[at..].to_vec(),
                )),
                map,
            ))
        }
        Transformation::Tile { .. } => Err(Verdict::Inconclusive(
            "the checker does not replay a tiling".to_owned(),
        )),
        Transformation::Fuse => Err(Verdict::Inconclusive(
            "the checker does not replay a fusion: it needs the two nests before it".to_owned(),
        )),
    }
}

/// Whether an affine expression is the counter `k` alone.
fn is_counter(e: &Affine, k: usize) -> bool {
    e.div == 1
        && e.constant == 0
        && e.params.is_empty()
        && e.counters.len() == k + 1
        && e.counters[k] == 1
}

// The legality query: a nonnegative solution of one equation.

/// A point `d` of `{ d : alpha.d = delta }` with `d[z] = 0` for `z` in
/// `zeros`, `d[pos] >= 1` and `d[neg] <= -1`, when the checker finds one.
///
/// With `d[i] = u - v` on the free coordinates, `d[pos] = 1 + p` and
/// `d[neg] = -1 - q` for nonnegative integers, the equation has one unknown
/// per generator `(coefficient, coordinate, sign)` and the point is read from
/// the values of the generators.
fn point(
    alpha: &[i64],
    delta: i64,
    zeros: &[usize],
    pos: Option<usize>,
    neg: Option<usize>,
) -> Result<Option<Vec<i64>>, Verdict> {
    let n = alpha.len().max(
        zeros
            .iter()
            .copied()
            .chain(pos)
            .chain(neg)
            .map(|k| k + 1)
            .max()
            .unwrap_or(0),
    );
    let a: Vec<i128> = (0..n)
        .map(|k| i128::from(alpha.get(k).copied().unwrap_or(0)))
        .collect();
    let mut rhs = i128::from(delta);
    // A generator: its coefficient in the equation, the coordinate it changes
    // and the sign of that change.
    let mut generators: Vec<(i128, usize, i128)> = Vec::new();
    for (k, &coefficient) in a.iter().enumerate() {
        if zeros.contains(&k) || Some(k) == pos || Some(k) == neg || coefficient == 0 {
            continue;
        }
        generators.push((coefficient, k, 1));
        generators.push((-coefficient, k, -1));
    }
    if let Some(p) = pos {
        rhs -= a[p];
        if a[p] != 0 {
            generators.push((a[p], p, 1));
        }
    }
    if let Some(q) = neg {
        rhs += a[q];
        if a[q] != 0 {
            generators.push((-a[q], q, -1));
        }
    }
    let mut d = vec![0i64; n];
    if let Some(p) = pos {
        d[p] = 1;
    }
    if let Some(q) = neg {
        d[q] = -1;
    }
    let Some(pi) = generators
        .iter()
        .enumerate()
        .max_by_key(|(_i, (c, _, _))| c.abs())
        .map(|(i, _)| i)
    else {
        return Ok((rhs == 0).then_some(d));
    };
    let (g0, _, _) = generators[pi];
    let sign = if g0 > 0 { 1 } else { -1 };
    let g = g0.abs();
    if g > MAX_MODULUS {
        return Err(Verdict::Inconclusive(format!(
            "the checker bounds the modulus of a lattice at {MAX_MODULUS}"
        )));
    }
    let rhs = sign * rhs;
    // The other generators, with the sign that makes the pivot positive.
    let others: Vec<(i128, usize)> = generators
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != pi)
        .map(|(i, (c, _, _))| (sign * c, i))
        .collect();
    let size = g as usize;
    let inf = i128::MAX;
    let mut best = vec![inf; size];
    let mut from: Vec<Option<(usize, usize)>> = vec![None; size];
    best[0] = 0;
    let mut relaxed_last = Vec::new();
    for pass in 0..=size {
        let mut changed = false;
        relaxed_last.clear();
        for r in 0..size {
            if best[r] == inf {
                continue;
            }
            for (i, &(c, _)) in others.iter().enumerate() {
                let nr = (r as i128 + c).rem_euclid(g) as usize;
                let value = best[r] + c;
                if value < best[nr] {
                    best[nr] = value;
                    from[nr] = Some((r, i));
                    changed = true;
                    if pass == size {
                        relaxed_last.push(nr);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let residue = rhs.rem_euclid(g) as usize;
    // A relaxation that continues after `size` passes is a cycle of negative
    // weight: every class it reaches has no smallest value.
    let mut unbounded = vec![false; size];
    let mut stack = relaxed_last;
    while let Some(r) = stack.pop() {
        if !unbounded[r] {
            unbounded[r] = true;
            for &(c, _) in &others {
                stack.push((r as i128 + c).rem_euclid(g) as usize);
            }
        }
    }
    if !unbounded[residue] && (best[residue] == inf || rhs < best[residue]) {
        return Ok(None);
    }
    if unbounded[residue] {
        // The point exists; the checker does not reconstruct it.
        return Ok(Some(d));
    }
    let mut used = vec![0i128; generators.len()];
    let mut r = residue;
    while let Some((previous, i)) = from[r] {
        used[others[i].1] += 1;
        r = previous;
    }
    used[pi] = (rhs - best[residue]) / g;
    for ((c, k, direction), count) in generators.iter().zip(&used) {
        if *count < 0 {
            return Ok(Some(d));
        }
        let contribution = i128::from(d[*k]) + direction * count;
        let Ok(value) = i64::try_from(contribution) else {
            return Ok(Some(d));
        };
        d[*k] = value;
        let _ = c;
    }
    Ok(Some(d))
}

/// A difference that the new order reverses, when the checker finds one.
fn reversed(
    dependence: &Dependence,
    zeros: &[usize],
    pos: Option<usize>,
    neg: Option<usize>,
) -> Result<Option<Vec<i64>>, Verdict> {
    point(&dependence.alpha, dependence.delta, zeros, pos, neg)
}

/// The legality of the transformation on one dependence.
fn legal(
    dependence: &Dependence,
    transformation: &Transformation,
    depth: usize,
) -> Result<(), Verdict> {
    match *transformation {
        Transformation::Interchange { p, q } => {
            let place = |k: usize| {
                if k == p {
                    q
                } else if k == q {
                    p
                } else {
                    k
                }
            };
            for first in 0..depth {
                for m in 0..depth {
                    if place(m) <= first {
                        continue;
                    }
                    let mut zeros: Vec<usize> = (0..first).collect();
                    zeros.extend((0..m).filter(|&i| place(i) >= first));
                    let found = reversed(dependence, &zeros, Some(first), Some(place(m)))?
                        .or(reversed(dependence, &zeros, Some(place(m)), Some(first))?);
                    if let Some(d) = found {
                        return Err(Verdict::Fail(format!(
                            "the interchange reverses the difference {d:?} of the accesses {} and {}",
                            dependence.from, dependence.to
                        )));
                    }
                }
            }
            Ok(())
        }
        Transformation::Skew { p, q, factor } => {
            // The skew keeps the order of every pair of points: the first
            // coordinate that differs is unchanged.
            let _ = (p, q, factor);
            Ok(())
        }
        Transformation::Split { at } => {
            let (first, second) = (
                dependence.from_stmt.min(dependence.to_stmt),
                dependence.from_stmt.max(dependence.to_stmt),
            );
            if first >= at || second < at {
                return Ok(());
            }
            for j in 0..depth {
                let zeros: Vec<usize> = (0..j).collect();
                let found = if dependence.to_stmt < at {
                    reversed(dependence, &zeros, Some(j), None)?
                } else {
                    reversed(dependence, &zeros, None, Some(j))?
                };
                if let Some(d) = found {
                    return Err(Verdict::Fail(format!(
                        "the fission reverses the difference {d:?} of the accesses {} and {}",
                        dependence.from, dependence.to
                    )));
                }
            }
            Ok(())
        }
        Transformation::Tile { .. } | Transformation::Fuse => {
            Err(Verdict::Inconclusive("unsupported".to_owned()))
        }
    }
}

/// Whether a bound or an index of the nest has a divisor.
fn divided(nest: &Nest) -> bool {
    let bound = |e: &Affine| e.div != 1;
    nest.loops
        .iter()
        .flat_map(|lp| lp.lowers.iter().chain(lp.uppers.iter()))
        .any(bound)
        || nest.body.iter().any(|stmt| {
            let mut rs = Vec::new();
            reads(&stmt.value, &mut rs);
            bound(&stmt.index) || rs.iter().any(|(_, i)| bound(i))
        })
}

/// Checks the certificate of a transformation of `before` into `after` (and
/// `second` for a fission).
pub fn check(
    certificate: &Certificate,
    before: &Nest,
    after: &Nest,
    second: Option<&Nest>,
) -> Verdict {
    let nests = std::iter::once(before)
        .chain(std::iter::once(after))
        .chain(second);
    for nest in nests {
        if divided(nest) {
            return Verdict::Inconclusive(
                "a divisor is outside the subset of the checker".to_owned(),
            );
        }
    }
    for bound in &certificate.guard.index_bounds {
        if bound.base >= before.bases.len() || bound.len != before.bases[bound.base].len {
            return Verdict::Fail("a bound of the guard does not name its list".to_owned());
        }
    }
    let found = match test(before, certificate) {
        Ok(found) => found,
        Err(verdict) => return verdict,
    };
    let mut claimed = certificate.dependences.clone();
    claimed.sort_by_key(|d| (d.from, d.to));
    let mut recomputed = found.dependences.clone();
    recomputed.sort_by_key(|d| (d.from, d.to));
    if claimed != recomputed {
        return Verdict::Fail(
            "the dependences of the certificate differ from the ones the checker computes"
                .to_owned(),
        );
    }
    let mut distinct = certificate.guard.distinct.clone();
    distinct.sort_unstable();
    if distinct != found.guard_pairs {
        return Verdict::Fail("the pairs of lists the guard must find distinct differ from the ones the checker computes".to_owned());
    }
    let (expected, expected_second, map) = match replay(before, &certificate.transformation) {
        Ok(replay) => replay,
        Err(verdict) => return verdict,
    };
    if expected != *after || expected_second.as_ref() != second {
        return Verdict::Fail(
            "the nest the checker rebuilds differs from the candidate".to_owned(),
        );
    }
    if map != certificate.counter_map {
        return Verdict::Fail(
            "the map of the counters differs from the one the checker rebuilds".to_owned(),
        );
    }
    if let Transformation::Skew { p, q, factor } = certificate.transformation {
        let skewed = map.get(q).is_some_and(|e| {
            e.div == 1
                && e.constant == 0
                && e.params.is_empty()
                && e.counters.len() == q + 1
                && e.counters[q] == 1
                && e.counters[p].checked_mul(-1) == Some(factor)
                && (0..q).all(|k| k == p || e.counters[k] == 0)
        });
        let plain_map = map.len() == before.loops.len()
            && (0..map.len()).all(|k| k == q || is_counter(&map[k], k));
        if !(p < q && factor != 0 && plain_map && skewed) {
            return Verdict::Fail("the map of the counters of the skew is not a skew".to_owned());
        }
    }
    for dependence in &found.dependences {
        if let Err(verdict) = legal(dependence, &certificate.transformation, before.loops.len()) {
            return verdict;
        }
    }
    Verdict::Pass
}
