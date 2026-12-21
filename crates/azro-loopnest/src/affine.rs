//! Linear expressions with integer coefficients.
//!
//! An [`Affine`] is `constant + sum(counters[k] * x_k) + sum(params[p] * n_p)`,
//! divided by the positive constant `div` with floor division. The counters
//! are the loop counters of a nest, in order from the outermost loop; the
//! parameters are values that do not change during the nest.
//!
//! A coefficient is an integer: the product of a counter and a parameter
//! (`i * n`) is not representable. That limit is part of the bounded subset
//! of the crate and is stated in the crate documentation.

use core::fmt;

/// The largest absolute value of a coefficient the crate admits.
pub const MAX_COEFFICIENT: i64 = 1 << 20;

/// A linear expression with integer coefficients.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Affine {
    /// The constant term.
    pub constant: i64,
    /// The coefficient of each counter; a missing or trailing entry is zero.
    pub counters: Vec<i64>,
    /// The coefficient of each parameter; a missing or trailing entry is zero.
    pub params: Vec<i64>,
    /// The positive constant divisor of the whole expression.
    pub div: i64,
}

impl Affine {
    /// The constant `c`.
    pub fn constant(c: i64) -> Affine {
        Affine {
            constant: c,
            counters: Vec::new(),
            params: Vec::new(),
            div: 1,
        }
    }

    /// The counter `k`.
    pub fn counter(k: usize) -> Affine {
        let mut counters = vec![0; k + 1];
        counters[k] = 1;
        Affine {
            constant: 0,
            counters,
            params: Vec::new(),
            div: 1,
        }
    }

    /// The parameter `p`.
    pub fn param(p: usize) -> Affine {
        let mut params = vec![0; p + 1];
        params[p] = 1;
        Affine {
            constant: 0,
            counters: Vec::new(),
            params,
            div: 1,
        }
    }

    /// The same expression divided by `d` (floor division); `d` must be positive.
    pub fn divided_by(mut self, d: i64) -> Affine {
        self.div *= d;
        self
    }

    /// Removes trailing zero coefficients, so that equal expressions compare equal.
    fn trim(&mut self) {
        while self.counters.last() == Some(&0) {
            self.counters.pop();
        }
        while self.params.last() == Some(&0) {
            self.params.pop();
        }
    }

    /// Whether the expression has no counter and no parameter.
    pub fn is_constant(&self) -> bool {
        self.counters.iter().all(|c| *c == 0) && self.params.iter().all(|c| *c == 0)
    }

    fn coefficient(v: &[i64], k: usize) -> i64 {
        v.get(k).copied().unwrap_or(0)
    }

    /// The coefficient of counter `k`.
    pub fn counter_coefficient(&self, k: usize) -> i64 {
        Self::coefficient(&self.counters, k)
    }

    /// The coefficient of parameter `p`.
    pub fn param_coefficient(&self, p: usize) -> i64 {
        Self::coefficient(&self.params, p)
    }

    /// The largest index of a counter the expression uses.
    pub fn last_counter(&self) -> Option<usize> {
        self.counters.iter().rposition(|c| *c != 0)
    }

    /// The largest index of a parameter the expression uses.
    pub fn last_param(&self) -> Option<usize> {
        self.params.iter().rposition(|c| *c != 0)
    }

    fn combine(a: &[i64], b: &[i64], sign: i64) -> Option<Vec<i64>> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n);
        for k in 0..n {
            out.push(
                Self::coefficient(a, k).checked_add(Self::coefficient(b, k).checked_mul(sign)?)?,
            );
        }
        Some(out)
    }

    /// `self + other`; `None` when the divisors differ or a coefficient overflows.
    pub fn add(&self, other: &Affine) -> Option<Affine> {
        if self.div != other.div {
            return None;
        }
        let mut out = Affine {
            constant: self.constant.checked_add(other.constant)?,
            counters: Self::combine(&self.counters, &other.counters, 1)?,
            params: Self::combine(&self.params, &other.params, 1)?,
            div: self.div,
        };
        out.trim();
        Some(out)
    }

    /// `self - other`; `None` when the divisors differ or a coefficient overflows.
    pub fn sub(&self, other: &Affine) -> Option<Affine> {
        if self.div != other.div {
            return None;
        }
        let mut out = Affine {
            constant: self.constant.checked_sub(other.constant)?,
            counters: Self::combine(&self.counters, &other.counters, -1)?,
            params: Self::combine(&self.params, &other.params, -1)?,
            div: self.div,
        };
        out.trim();
        Some(out)
    }

    /// `-self`.
    pub fn neg(&self) -> Option<Affine> {
        self.scale(-1)
    }

    /// `self * k`; `None` when a coefficient overflows.
    pub fn scale(&self, k: i64) -> Option<Affine> {
        let scale = |v: &[i64]| -> Option<Vec<i64>> {
            let mut out = Vec::with_capacity(v.len());
            for c in v {
                out.push(c.checked_mul(k)?);
            }
            Some(out)
        };
        let mut out = Affine {
            constant: self.constant.checked_mul(k)?,
            counters: scale(&self.counters)?,
            params: scale(&self.params)?,
            div: self.div,
        };
        out.trim();
        Some(out)
    }

    /// The value for given counters and parameters, or `None` when an
    /// intermediate value does not fit in an `i64`.
    pub fn evaluate(&self, counters: &[i64], params: &[i64]) -> Option<i64> {
        let mut sum: i128 = i128::from(self.constant);
        for (k, c) in self.counters.iter().enumerate() {
            if *c != 0 {
                sum += i128::from(*c) * i128::from(*counters.get(k)?);
            }
        }
        for (p, c) in self.params.iter().enumerate() {
            if *c != 0 {
                sum += i128::from(*c) * i128::from(*params.get(p)?);
            }
        }
        let value = sum.div_euclid(i128::from(self.div));
        i64::try_from(value).ok()
    }

    /// The value with 128-bit arithmetic; the caller bounds its inputs.
    pub fn value_128(&self, counters: &[i128], params: &[i128]) -> i128 {
        let mut sum = i128::from(self.constant);
        for (k, c) in self.counters.iter().enumerate() {
            if *c != 0 {
                sum += i128::from(*c) * counters[k];
            }
        }
        for (p, c) in self.params.iter().enumerate() {
            if *c != 0 {
                sum += i128::from(*c) * params[p];
            }
        }
        sum.div_euclid(i128::from(self.div))
    }

    /// `self` with each counter `k` replaced by `subst[k]`.
    ///
    /// The result is `None` when a substituted counter carries a divisor: the
    /// product of a divided expression by a coefficient is not an [`Affine`].
    pub fn compose(&self, subst: &[Affine]) -> Option<Affine> {
        let mut out = Affine::constant(0).divided_by(1);
        out.div = 1;
        for (k, c) in self.counters.iter().enumerate() {
            if *c != 0 {
                let e = subst.get(k)?;
                if e.div != 1 {
                    return None;
                }
                out = out.add(&e.scale(*c)?)?;
            }
        }
        let mut head = Affine {
            constant: self.constant,
            counters: Vec::new(),
            params: self.params.clone(),
            div: 1,
        };
        head = head.add(&out)?;
        head.div = self.div;
        Some(head)
    }

    /// Bounds of the expression over a domain, as functions of the parameters.
    ///
    /// `ranges[k]` gives the candidates for the smallest and the largest value
    /// of counter `k`. The result lists one lower bound and one upper bound
    /// for each choice among the candidates: every lower candidate is at most
    /// the true minimum and every upper candidate is at least the true
    /// maximum, so a constraint that holds for every candidate holds for the
    /// expression.
    ///
    /// The result is `None` when a counter with a nonzero coefficient has no
    /// range, when a coefficient overflows or when the number of candidates
    /// exceeds 256: the caller then refuses the nest instead of using a bound
    /// that might be wrong.
    pub fn param_range(
        &self,
        ranges: &[(Vec<Affine>, Vec<Affine>)],
    ) -> Option<(Vec<Affine>, Vec<Affine>)> {
        let mut lower = vec![Affine {
            constant: self.constant,
            counters: Vec::new(),
            params: self.params.clone(),
            div: 1,
        }];
        let mut upper = lower.clone();
        for (k, &a) in self.counters.iter().enumerate() {
            if a == 0 {
                continue;
            }
            let (los, his) = ranges.get(k)?;
            let (low_side, high_side) = if a > 0 { (los, his) } else { (his, los) };
            let mut next_lower = Vec::new();
            for base in &lower {
                for e in low_side {
                    let term = e.scale(a)?;
                    let sum = base.add(&term)?;
                    next_lower.push(sum);
                }
            }
            let mut next_upper = Vec::new();
            for base in &upper {
                for e in high_side {
                    let term = e.scale(a)?;
                    let sum = base.add(&term)?;
                    next_upper.push(sum);
                }
            }
            if next_lower.len() > 256 || next_upper.len() > 256 {
                return None;
            }
            lower = next_lower;
            upper = next_upper;
        }
        for e in lower.iter_mut().chain(upper.iter_mut()) {
            e.div = self.div;
            e.trim();
        }
        Some((lower, upper))
    }

    /// A bound of the absolute value of the numerator: `constant` plus, for
    /// each counter, the absolute coefficient times the bound of the counter,
    /// plus, for each parameter, the absolute coefficient times `param_bound`.
    pub fn bound(&self, counter_bounds: &[i128], param_bound: i128) -> i128 {
        let mut sum = i128::from(self.constant.unsigned_abs());
        for (k, c) in self.counters.iter().enumerate() {
            if *c != 0 {
                sum += i128::from(c.unsigned_abs()) * counter_bounds[k];
            }
        }
        for c in &self.params {
            if *c != 0 {
                sum += i128::from(c.unsigned_abs()) * param_bound;
            }
        }
        sum
    }

    /// Whether every coefficient is at most [`MAX_COEFFICIENT`] in absolute value.
    pub fn coefficients_are_bounded(&self) -> bool {
        self.constant.unsigned_abs() <= MAX_COEFFICIENT as u64
            && self
                .counters
                .iter()
                .chain(&self.params)
                .all(|c| c.unsigned_abs() <= MAX_COEFFICIENT as u64)
    }
}

impl fmt::Display for Affine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn push(parts: &mut Vec<String>, coef: i64, name: String) {
            if coef != 0 {
                if coef == 1 {
                    parts.push(name);
                } else {
                    parts.push(format!("{coef}*{name}"));
                }
            }
        }
        let mut parts: Vec<String> = Vec::new();
        if self.constant != 0 || (self.counters.is_empty() && self.params.is_empty()) {
            parts.push(self.constant.to_string());
        }
        for (k, c) in self.counters.iter().enumerate() {
            push(&mut parts, *c, format!("i{k}"));
        }
        for (p, c) in self.params.iter().enumerate() {
            push(&mut parts, *c, format!("n{p}"));
        }
        let body = parts.join(" + ");
        if self.div == 1 {
            write!(f, "{body}")
        } else {
            write!(f, "({body}) / {}", self.div)
        }
    }
}
