//! Exact rational arithmetic, linear forms over the ghost variables and the
//! combination of constraints by which an arithmetic certificate is checked.
//!
//! Every operation is checked: an integer that leaves the bound of the kernel
//! is an error and never a wrapped value.

use crate::syntax::{Expr, Level};

/// A bound on the work of the kernel.
pub trait WorkBudget {
    /// Charges `n` units of work; an error means that the bound is reached.
    fn charge(&mut self, n: u64) -> Result<(), Limit>;
}

/// The bound on the work is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limit;

/// Why a linear computation could not be completed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithError {
    /// An integer left the bound of the kernel.
    Overflow,
    /// The bound on the work is reached.
    Limit,
    /// The expression is not linear.
    NotLinear,
    /// A boolean appears where an integer is required.
    IllTyped,
}

const CAP: u128 = 1 << 100;

const ONE: Rat = Rat { num: 1, den: 1 };
const MINUS_ONE: Rat = Rat { num: -1, den: 1 };

fn gcd(mut a: u128, mut b: u128) -> u128 {
    debug_assert!(b != 0);
    while b != 0 {
        let r = a.rem_euclid(b);
        a = b;
        b = r;
    }
    a
}

/// A rational number with a positive denominator, in lowest terms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rat {
    num: i128,
    den: i128,
}

impl Default for Rat {
    fn default() -> Self {
        Rat::ZERO
    }
}

impl Rat {
    /// The rational zero.
    pub const ZERO: Rat = Rat { num: 0, den: 1 };

    fn make(num: i128, den: i128) -> Option<Rat> {
        if den == 0 {
            return None;
        }
        let (num, den) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        let g = i128::try_from(gcd(num.unsigned_abs(), den.unsigned_abs())).ok()?;
        let num = num.checked_div(g)?;
        let den = den.checked_div(g)?;
        let r = Rat { num, den };
        if r.num.unsigned_abs() > CAP || r.den.unsigned_abs() > CAP {
            return None;
        }
        Some(r)
    }

    /// The rational `num / den`, or `None` when the denominator is zero or a
    /// value leaves the bound.
    pub fn from_i64(num: i64, den: i64) -> Option<Rat> {
        Rat::make(i128::from(num), i128::from(den))
    }

    /// Whether the rational is zero.
    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    /// Whether the rational is below zero.
    pub fn is_negative(self) -> bool {
        self.num < 0
    }

    /// The sum, checked.
    pub fn checked_add(self, other: Rat) -> Option<Rat> {
        let ad = self.num.checked_mul(other.den)?;
        let cb = other.num.checked_mul(self.den)?;
        let num = ad.checked_add(cb)?;
        let den = self.den.checked_mul(other.den)?;
        Rat::make(num, den)
    }

    /// The product, checked.
    pub fn checked_mul(self, other: Rat) -> Option<Rat> {
        let num = self.num.checked_mul(other.num)?;
        let den = self.den.checked_mul(other.den)?;
        Rat::make(num, den)
    }
}

/// A linear form: a sum of variables with rational coefficients, plus a
/// constant. The variables are sorted by level and no coefficient is zero.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Lin {
    terms: Vec<(Level, Rat)>,
    konst: Rat,
}

impl Lin {
    /// The form with no variable and the given constant.
    pub fn constant(c: i64) -> Result<Lin, ArithError> {
        Ok(Lin {
            terms: Vec::new(),
            konst: Rat::from_i64(c, 1).ok_or(ArithError::Overflow)?,
        })
    }

    /// The form that is the variable at the level.
    pub fn variable(l: Level) -> Lin {
        Lin {
            terms: vec![(l, ONE)],
            konst: Rat::ZERO,
        }
    }

    /// Whether the form has no variable.
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// The constant, when the form has no variable.
    pub fn constant_value(&self) -> Option<Rat> {
        if self.is_constant() {
            Some(self.konst)
        } else {
            None
        }
    }

    /// Adds the form multiplied by a rational.
    pub fn add_scaled(&mut self, s: Rat, other: &Lin) -> Result<(), ArithError> {
        if s.is_zero() {
            return Ok(());
        }
        for (l, c) in &other.terms {
            let sc = s.checked_mul(*c).ok_or(ArithError::Overflow)?;
            if sc.is_zero() {
                continue;
            }
            match self.terms.binary_search_by_key(l, |(lv, _)| *lv) {
                Ok(i) => {
                    let sum = self.terms[i]
                        .1
                        .checked_add(sc)
                        .ok_or(ArithError::Overflow)?;
                    if sum.is_zero() {
                        self.terms.remove(i);
                    } else {
                        self.terms[i].1 = sum;
                    }
                }
                Err(i) => self.terms.insert(i, (*l, sc)),
            }
        }
        let k = s
            .checked_mul(other.konst)
            .and_then(|p| self.konst.checked_add(p))
            .ok_or(ArithError::Overflow)?;
        self.konst = k;
        Ok(())
    }

    /// Multiplies the form by a rational.
    pub fn scale(&mut self, s: Rat) -> Result<(), ArithError> {
        let mut out = Vec::with_capacity(self.terms.len());
        for (l, c) in &self.terms {
            let sc = s.checked_mul(*c).ok_or(ArithError::Overflow)?;
            if sc.is_zero() {
                continue;
            }
            out.push((*l, sc));
        }
        let k = s.checked_mul(self.konst).ok_or(ArithError::Overflow)?;
        self.terms = out;
        self.konst = k;
        Ok(())
    }

    /// The difference of two forms.
    pub fn difference(a: &Lin, b: &Lin) -> Result<Lin, ArithError> {
        let mut r = a.clone();
        r.add_scaled(MINUS_ONE, b)?;
        Ok(r)
    }
}

/// Normalizes an integer expression into a linear form. A product of two
/// forms that both have a variable is not linear.
pub fn normalize(
    expr: &Expr,
    budget: &mut dyn WorkBudget,
    var_is_int: &dyn Fn(Level) -> bool,
) -> Result<Lin, ArithError> {
    budget.charge(1).map_err(|_| ArithError::Limit)?;
    match expr {
        Expr::Int(k) => Lin::constant(*k),
        Expr::Var(l) => {
            if var_is_int(*l) {
                Ok(Lin::variable(*l))
            } else {
                Err(ArithError::IllTyped)
            }
        }
        Expr::Neg(a) => {
            let mut l = normalize(a, budget, var_is_int)?;
            l.scale(MINUS_ONE)?;
            Ok(l)
        }
        Expr::Add(a, b) => {
            let mut l = normalize(a, budget, var_is_int)?;
            l.add_scaled(ONE, &normalize(b, budget, var_is_int)?)?;
            Ok(l)
        }
        Expr::Sub(a, b) => {
            let mut l = normalize(a, budget, var_is_int)?;
            l.add_scaled(MINUS_ONE, &normalize(b, budget, var_is_int)?)?;
            Ok(l)
        }
        Expr::Mul(a, b) => {
            let la = normalize(a, budget, var_is_int)?;
            let lb = normalize(b, budget, var_is_int)?;
            match (la.constant_value(), lb.constant_value()) {
                (Some(c), _) => {
                    let mut r = lb;
                    r.scale(c)?;
                    Ok(r)
                }
                (None, Some(c)) => {
                    let mut r = la;
                    r.scale(c)?;
                    Ok(r)
                }
                (None, None) => Err(ArithError::NotLinear),
            }
        }
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_, _) | Expr::Or(_, _) => {
            Err(ArithError::IllTyped)
        }
    }
}

/// A constraint of the decidable fragment, written `form <= 0`: an
/// inequality `a <= b` is the form `a - b`, a strict inequality `a < b` is
/// the form `a + 1 - b` (the values are integers), and an equality is the
/// form `a - b`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constraint {
    /// The linear form.
    pub form: Lin,
    /// Whether the constraint is an equality.
    pub equality: bool,
}

/// The sum of constraints multiplied by their multipliers: the linear
/// combination that a certificate claims.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Combination {
    form: Lin,
}

impl Combination {
    /// The empty combination.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a constraint multiplied by a rational.
    pub fn add(&mut self, lambda: Rat, c: &Constraint) -> Result<(), ArithError> {
        self.form.add_scaled(lambda, &c.form)
    }

    /// Whether the combination establishes a constraint `form <= 0`. The
    /// combination proves that its variables are at most the opposite of its
    /// constant; as the variables have an integer value, the largest integer
    /// below that bound is what the combination really gives.
    pub fn establishes(&self, goal: &Constraint) -> bool {
        if self.form.terms != goal.form.terms {
            return false;
        }
        let Some(nc) = self.form.konst.num.checked_neg() else {
            return false;
        };
        let given = nc.div_euclid(self.form.konst.den);
        let Some(lhs) = given.checked_mul(goal.form.konst.den) else {
            return false;
        };
        let Some(ng) = goal.form.konst.num.checked_neg() else {
            return false;
        };
        lhs <= ng
    }
}
