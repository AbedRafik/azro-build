//! Legality: the exact queries on the lattices of differences.
//!
//! Every query asks whether a lattice `{ d : alpha.d = delta }` contains a
//! point with given coordinates zero, one given coordinate positive and one
//! given coordinate negative. The depth of a nest is at most
//! `Limits::max_depth`, so the query has at most three unknowns and the
//! answer is a closed-form computation on integers: no solver is involved.
//!
//! The legality of a new order is stated on the *unordered* pairs of points.
//! The original order puts `x` before `x + d` when `d` is lexicographically
//! positive, and `x + d` before `x` otherwise. The new order is legal when it
//! puts the two points in the same order for every difference of every
//! dependence.

use crate::affine::Affine;
use crate::dependence::{Analysis, Dependence};

type Vec128 = Vec<i128>;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `(g, x, y)` with `a*x + b*y = g = gcd(a, b)` and `g >= 0`.
fn extended_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1, 0);
    let (mut old_t, mut t) = (0, 1);
    while r != 0 {
        let q = old_r / r;
        (old_r, r) = (r, old_r - q * r);
        (old_s, s) = (s, old_s - q * s);
        (old_t, t) = (t, old_t - q * t);
    }
    if old_r < 0 {
        (-old_r, -old_s, -old_t)
    } else {
        (old_r, old_s, old_t)
    }
}

/// `floor(a / b)` for `b != 0`.
fn floor_div(a: i128, b: i128) -> i128 {
    if b > 0 {
        a.div_euclid(b)
    } else {
        (-a).div_euclid(-b)
    }
}

/// `ceil(a / b)` for `b != 0`.
fn ceil_div(a: i128, b: i128) -> i128 {
    -floor_div(-a, b)
}

/// A solution of `sum(coeffs[k] * v[k]) = rhs`, or `None` when there is none.
fn particular(coeffs: &[i128], rhs: i128) -> Option<Vec128> {
    let mut g = 0;
    let mut v = vec![0; coeffs.len()];
    for (k, c) in coeffs.iter().enumerate() {
        if *c == 0 {
            continue;
        }
        let (new_g, u, w) = extended_gcd(g, *c);
        for x in &mut v {
            *x *= u;
        }
        v[k] = w;
        g = new_g;
    }
    if g == 0 {
        return if rhs == 0 { Some(v) } else { None };
    }
    if rhs % g != 0 {
        return None;
    }
    for x in &mut v {
        *x *= rhs / g;
    }
    Some(v)
}

/// Sets `d[c] = sign * y` for the smallest `y >= 1` with
/// `sign * alpha[c] * y + sum(free) = delta`, and a solution on `free`.
fn single(
    d: &mut Vec128,
    alpha: &[i128],
    free: &[usize],
    c: usize,
    sign: i128,
    delta: i128,
) -> Option<()> {
    let g = free.iter().fold(0, |g, k| gcd(g, alpha[*k]));
    let value = if alpha[c] == 0 {
        if g == 0 {
            if delta != 0 {
                return None;
            }
        } else if delta % g != 0 {
            return None;
        }
        1
    } else {
        let g_prime = gcd(alpha[c].abs(), g);
        if delta % g_prime != 0 {
            return None;
        }
        let m = g / g_prime;
        if m == 0 {
            let y = delta / (sign * alpha[c]);
            if y < 1 {
                return None;
            }
            y
        } else {
            let ac = sign * alpha[c] / g_prime;
            let residue = ((delta / g_prime) * extended_gcd(ac, m).1).rem_euclid(m);
            if residue == 0 { m } else { residue }
        }
    };
    d[c] = sign * value;
    let rest = delta - sign * alpha[c] * value;
    let coeffs: Vec<i128> = free.iter().map(|k| alpha[*k]).collect();
    let solution = particular(&coeffs, rest)?;
    for (k, x) in free.iter().zip(solution) {
        d[*k] = x;
    }
    Some(())
}

/// `x, y >= 1` with `alpha[p] * x - alpha[q] * y = delta`, on the two
/// coordinates alone.
fn pair(d: &mut Vec128, alpha: &[i128], p: usize, q: usize, delta: i128) -> Option<()> {
    let (ap, aq) = (alpha[p], alpha[q]);
    let g = gcd(ap.abs(), aq.abs());
    if delta % g != 0 {
        return None;
    }
    let (g, u, v) = extended_gcd(ap, -aq);
    let (x0, y0) = (u * delta / g, v * delta / g);
    let (a, b) = (aq / g, ap / g);
    let t = if (a > 0) == (b > 0) {
        if a > 0 {
            ceil_div(1 - x0, a).max(ceil_div(1 - y0, b))
        } else {
            floor_div(1 - x0, a).min(floor_div(1 - y0, b))
        }
    } else if a > 0 {
        let (lo, hi) = (ceil_div(1 - x0, a), floor_div(1 - y0, b));
        if lo > hi {
            return None;
        }
        lo
    } else {
        let (lo, hi) = (ceil_div(1 - y0, b), floor_div(1 - x0, a));
        if lo > hi {
            return None;
        }
        lo
    };
    d[p] = x0 + a * t;
    d[q] = -(y0 + b * t);
    Some(())
}

/// A point of the lattice `{ d : alpha.d = delta }` with `d[k] = 0` for every
/// `k` of `zeros`, `d[pos] >= 1` and `d[neg] <= -1`, when one exists.
fn find128(
    coefficients: &[i128],
    delta: i128,
    zeros: &[usize],
    pos: Option<usize>,
    neg: Option<usize>,
) -> Option<Vec128> {
    // A lattice on constant indexes has no coefficient: the vector is
    // completed with zeros up to the depth of the nest.
    let largest = zeros
        .iter()
        .copied()
        .chain(pos)
        .chain(neg)
        .map(|k| k + 1)
        .max()
        .unwrap_or(0);
    let n = coefficients.len().max(largest);
    let padded: Vec<i128> = (0..n)
        .map(|k| coefficients.get(k).copied().unwrap_or(0))
        .collect();
    let alpha: &[i128] = &padded;
    let mut d = vec![0i128; n];
    let free: Vec<usize> = (0..n)
        .filter(|k| !zeros.contains(k) && Some(*k) != pos && Some(*k) != neg)
        .collect();
    match (pos, neg) {
        (None, None) => {
            let active: Vec<usize> = (0..n).filter(|k| !zeros.contains(k)).collect();
            let coeffs: Vec<i128> = active.iter().map(|k| alpha[*k]).collect();
            let solution = particular(&coeffs, delta)?;
            for (k, x) in active.into_iter().zip(solution) {
                d[k] = x;
            }
        }
        (Some(c), None) => single(&mut d, alpha, &free, c, 1, delta)?,
        (None, Some(c)) => single(&mut d, alpha, &free, c, -1, delta)?,
        (Some(p), Some(q)) => match (alpha[p] == 0, alpha[q] == 0) {
            (true, true) => {
                d[p] = 1;
                d[q] = -1;
                let coeffs: Vec<i128> = free.iter().map(|k| alpha[*k]).collect();
                let solution = particular(&coeffs, delta)?;
                for (k, x) in free.iter().zip(solution) {
                    d[*k] = x;
                }
            }
            (false, true) => {
                single(&mut d, alpha, &free, p, 1, delta)?;
                d[q] = -1;
            }
            (true, false) => {
                single(&mut d, alpha, &free, q, -1, delta)?;
                d[p] = 1;
            }
            (false, false) => {
                let nonzero: Vec<usize> = free.iter().copied().filter(|k| alpha[*k] != 0).collect();
                if nonzero.is_empty() {
                    pair(&mut d, alpha, p, q, delta)?;
                } else {
                    // One free coordinate f with a nonzero coefficient: the
                    // equation modulo `alpha[f]` binds x and y alone, since
                    // `alpha[f] * d[f]` is a multiple of the modulus.
                    let f = nonzero[0];
                    let m = alpha[f].abs();
                    let gm = gcd(gcd(alpha[p].abs(), alpha[q].abs()), m);
                    let target = delta - alpha[p] + alpha[q];
                    if target % gm != 0 {
                        return None;
                    }
                    let (g, u, v) = extended_gcd(alpha[p], -alpha[q]);
                    let scale = (gm / g) * (target / gm);
                    let (x, y) = ((u * scale).rem_euclid(m) + 1, (v * scale).rem_euclid(m) + 1);
                    d[p] = x;
                    d[q] = -y;
                    let rest = delta - alpha[p] * x + alpha[q] * y;
                    if rest % alpha[f] != 0 {
                        return None;
                    }
                    d[f] = rest / alpha[f];
                }
            }
        },
    }
    debug_assert_eq!(
        alpha.iter().zip(&d).map(|(a, x)| a * x).sum::<i128>(),
        delta
    );
    Some(d)
}

/// [`find128`] on the lattice of a dependence, with 64-bit coordinates.
pub fn find(
    alpha: &[i64],
    delta: i64,
    zeros: &[usize],
    pos: Option<usize>,
    neg: Option<usize>,
) -> Option<Vec<i64>> {
    let alpha128: Vec<i128> = alpha.iter().map(|a| i128::from(*a)).collect();
    let d = find128(&alpha128, i128::from(delta), zeros, pos, neg)?;
    d.iter().map(|x| i64::try_from(*x).ok()).collect()
}

/// A difference of a dependence that the interchange of loops `p` and `q`
/// (`p < q`) would reverse, when one exists.
pub fn interchange_witness(dep: &Dependence, p: usize, q: usize) -> Option<Vec<i64>> {
    for j in p..q {
        let mut patterns: Vec<(Vec<usize>, usize, usize)> = Vec::new();
        if j == p {
            patterns.push(((0..p).collect(), p, q));
            for k in p + 1..q {
                let mut zeros: Vec<usize> = (0..p).chain(p + 1..k).collect();
                zeros.push(q);
                patterns.push((zeros, p, k));
            }
        } else {
            patterns.push(((0..j).collect(), j, q));
        }
        for (zeros, a, b) in patterns {
            for (pos, neg) in [(a, b), (b, a)] {
                if let Some(d) = find(&dep.alpha, dep.delta, &zeros, Some(pos), Some(neg)) {
                    return Some(d);
                }
            }
        }
    }
    None
}

/// The cartesian product of the `ranges`.
fn choices(ranges: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let mut out = vec![Vec::new()];
    for range in ranges {
        let mut next = Vec::new();
        for prefix in &out {
            for x in range {
                let mut prefix = prefix.clone();
                prefix.push(*x);
                next.push(prefix);
            }
        }
        out = next;
    }
    out
}

/// A difference of a dependence that the tiling of the loops of `tiles` would
/// reverse, when one exists. `tiles[k]` is the size of the tile of loop `k`
/// and `starts[k]` is the first lower bound of loop `k`, for every tiled loop.
///
/// The loops of the tiles run first, in the order of the loops; the other
/// loops and the loops inside a tile run after, in the order of the loops.
/// A tile of loop `k` starts at the first value of its counter, so the
/// difference in the coordinates of the tiles is `d'[k] = d[k] - sum over
/// k' < k of a(k, k') * d[k']`, where `a(k, k')` is the coefficient of the
/// counter `k'` in `starts[k]`. That change of coordinates keeps the
/// lexicographic order.
///
/// A difference `d'` is reversed when its first nonzero coordinate `j` is a
/// tiled loop with `1 <= d'[j] < tiles[j]` (the loop of tiles shows zero),
/// the tiled coordinates between `j` and a later coordinate `next` are
/// smaller than their tile, and `d'[next]` is negative: the loop of tiles
/// then shows a negative difference at `next` before the loop inside the
/// tile shows the positive difference at `j`.
pub fn tile_witness(
    dep: &Dependence,
    tiles: &[Option<i64>],
    starts: &[Affine],
) -> Option<Vec<i64>> {
    let n = dep.alpha.len();
    let m = tiles.len();
    if m == 0 || starts.len() < m {
        return None;
    }
    let coeff = |k: usize, k2: usize| -> i128 {
        if k < m && k2 < k {
            i128::from(starts[k].counter_coefficient(k2))
        } else {
            0
        }
    };
    // The inverse of the change of coordinates is `I + A + A^2`.
    let inverse = |k: usize, j: usize| -> i128 {
        i128::from(k == j) + coeff(k, j) + (0..n).map(|x| coeff(k, x) * coeff(x, j)).sum::<i128>()
    };
    let beta: Vec<i128> = (0..n)
        .map(|j| {
            (0..n)
                .map(|k| i128::from(dep.alpha[k]) * inverse(k, j))
                .sum::<i128>()
        })
        .collect();
    let to_i64 = |d: &[i128]| {
        d.iter()
            .map(|x| i64::try_from(*x).ok())
            .collect::<Option<Vec<i64>>>()
    };
    for sign in [1i128, -1] {
        let delta = sign * i128::from(dep.delta);
        for j in 0..m {
            for next in j + 1..m {
                let tiled: Vec<usize> = (j..next).collect();
                let ranges: Vec<Vec<i128>> = tiled
                    .iter()
                    .map(|&k| {
                        let b = i128::from(tiles[k].unwrap_or(2));
                        (if k == j { 1 } else { 0 }..b).collect()
                    })
                    .collect();
                for values in choices(&ranges) {
                    let zeros: Vec<usize> = (0..next).collect();
                    let rest = delta
                        - tiled
                            .iter()
                            .zip(&values)
                            .map(|(k, v)| beta[*k] * v)
                            .sum::<i128>();
                    if let Some(mut d) = find128(&beta, rest, &zeros, None, Some(next)) {
                        for (k, v) in tiled.iter().zip(values) {
                            d[*k] = v;
                        }
                        let original: Vec<i128> = (0..n)
                            .map(|k| (0..n).map(|x| inverse(k, x) * d[x]).sum())
                            .collect();
                        return to_i64(&original);
                    }
                }
            }
        }
    }
    None
}

/// A difference, among the dependences that cross `split`, that the fusion of
/// two nests with the same loops would reverse, when one exists. The fusion
/// keeps a pair in its order only when the first nest touches the element at
/// a point that is not after the point of the second nest.
pub fn fusion_witness(
    analysis: &Analysis,
    split: usize,
    depth: usize,
) -> Option<(usize, Vec<i64>)> {
    let n = depth;
    for (position, dep) in analysis.dependences.iter().enumerate() {
        if (dep.from_stmt < split) == (dep.to_stmt < split) {
            continue;
        }
        for j in 0..n {
            let zeros: Vec<usize> = (0..j).collect();
            if let Some(d) = find(&dep.alpha, dep.delta, &zeros, None, Some(j)) {
                return Some((position, d));
            }
        }
    }
    None
}

/// A difference, among the dependences that cross `split`, that the fission
/// of a loop at `split` would reverse, when one exists.
pub fn fission_witness(
    analysis: &Analysis,
    split: usize,
    depth: usize,
) -> Option<(usize, Vec<i64>)> {
    let n = depth;
    for (position, dep) in analysis.dependences.iter().enumerate() {
        let (first, second) = (
            dep.from_stmt.min(dep.to_stmt),
            dep.from_stmt.max(dep.to_stmt),
        );
        if first >= split || second < split {
            continue;
        }
        // A dependence that leaves the second half for the first is reversed
        // when its difference is positive; one that leaves the first half
        // for the second is reversed when its difference is negative.
        let forbidden_positive = dep.to_stmt < split;
        for j in 0..n {
            let zeros: Vec<usize> = (0..j).collect();
            let found = if forbidden_positive {
                find(&dep.alpha, dep.delta, &zeros, Some(j), None)
            } else {
                find(&dep.alpha, dep.delta, &zeros, None, Some(j))
            };
            if let Some(d) = found {
                return Some((position, d));
            }
        }
    }
    None
}
