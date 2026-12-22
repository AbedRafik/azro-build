//! The representation of a loop nest.
//!
//! A [`Nest`] is the summary of the loops and of the body of a nest that the
//! recognition of a pass produces from the blocks of a function of the Typed
//! IR. It holds only what the dependence test and the transformations read:
//! the loops with their affine bounds, the lists the body touches, and the
//! statements of the body as assignments of an element.
//!
//! The body cannot express an instruction that raises, a call, a print, an
//! allocation or an early exit: a nest that contains one is not a candidate
//! and the recognition does not build a [`Nest`] for it.

use crate::affine::Affine;
use crate::{OutOfSubset, Refused};

/// The index of a counter, from the outermost loop.
pub type CounterId = usize;
/// The index of a parameter in the list of parameters of the nest.
pub type ParamId = usize;
/// The index of a list in the table of bases of the nest.
pub type BaseId = usize;

/// The type of the elements of a list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Elem {
    /// A 64-bit signed integer with wrapping arithmetic.
    Int,
    /// A 64-bit IEEE 754 number.
    Float,
}

/// An arithmetic instruction on integers that does not raise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntOp {
    /// Wrapping addition.
    Add,
    /// Wrapping subtraction.
    Sub,
    /// Wrapping multiplication.
    Mul,
}

/// An arithmetic instruction on floats that does not raise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatOp {
    /// Addition.
    Add,
    /// Subtraction.
    Sub,
    /// Multiplication.
    Mul,
}

/// The value assigned to an element.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// An integer constant.
    ConstInt(i64),
    /// A float constant.
    ConstFloat(f64),
    /// The counter of the loop `counter`, an integer.
    Counter(CounterId),
    /// The parameter `param`, an integer that does not change during the nest.
    Param(ParamId),
    /// The element at `index` of a list.
    Read { base: BaseId, index: Affine },
    /// An integer operation.
    IntOp {
        op: IntOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// A float operation.
    FloatOp {
        op: FloatOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
}

impl Expr {
    /// A read of one element.
    pub fn read(base: BaseId, index: Affine) -> Expr {
        Expr::Read { base, index }
    }

    /// An integer operation.
    pub fn int(op: IntOp, lhs: Expr, rhs: Expr) -> Expr {
        Expr::IntOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// A float operation.
    pub fn float(op: FloatOp, lhs: Expr, rhs: Expr) -> Expr {
        Expr::FloatOp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub(crate) fn collect_reads(&self, out: &mut Vec<(BaseId, Affine)>) {
        match self {
            Expr::ConstInt(_) | Expr::ConstFloat(_) | Expr::Counter(_) | Expr::Param(_) => {}
            Expr::Read { base, index } => out.push((*base, index.clone())),
            Expr::IntOp { lhs, rhs, .. } | Expr::FloatOp { lhs, rhs, .. } => {
                lhs.collect_reads(out);
                rhs.collect_reads(out);
            }
        }
    }

    pub(crate) fn reads_base(&self, base: BaseId) -> bool {
        match self {
            Expr::ConstInt(_) | Expr::ConstFloat(_) | Expr::Counter(_) | Expr::Param(_) => false,
            Expr::Read { base: b, .. } => *b == base,
            Expr::IntOp { lhs, rhs, .. } | Expr::FloatOp { lhs, rhs, .. } => {
                lhs.reads_base(base) || rhs.reads_base(base)
            }
        }
    }
}

/// A statement of the body: `base[index] = value`.
#[derive(Debug, Clone, PartialEq)]
pub struct Stmt {
    /// The list that receives the value.
    pub target: BaseId,
    /// The index of the element that receives the value.
    pub index: Affine,
    /// The value.
    pub value: Expr,
}

impl Stmt {
    /// A statement.
    pub fn new(target: BaseId, index: Affine, value: Expr) -> Stmt {
        Stmt {
            target,
            index,
            value,
        }
    }
}

/// A list the body touches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Base {
    /// The type of its elements.
    pub elem: Elem,
    /// The parameter that holds its length during the nest.
    pub len: ParamId,
    /// The class of names that may designate the same list; two lists of the
    /// same class are the same object.
    pub class: usize,
}

/// One loop of a nest.
///
/// The counter starts at the largest entry of `lowers` or above, steps by
/// `step` and runs while it is below every entry of `uppers`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loop {
    /// The counter is at least each of these values.
    pub lowers: Vec<Affine>,
    /// The loop ends before each of these values.
    pub uppers: Vec<Affine>,
    /// The positive constant step.
    pub step: i64,
}

impl Loop {
    /// A loop from `lower` (included) to `upper` (excluded) by steps of 1.
    pub fn new(lower: Affine, upper: Affine) -> Loop {
        Loop {
            lowers: vec![lower],
            uppers: vec![upper],
            step: 1,
        }
    }
}

/// A loop nest on flat lists.
#[derive(Debug, Clone, PartialEq)]
pub struct Nest {
    /// The number of parameters.
    pub params: usize,
    /// The lists the body touches.
    pub bases: Vec<Base>,
    /// The loops, from the outermost.
    pub loops: Vec<Loop>,
    /// The statements of the body, in execution order.
    pub body: Vec<Stmt>,
    /// The pairs of classes of names that the analysis proved to be two
    /// different objects. Any other pair of classes is unknown: the policy
    /// given to the analysis decides how it is treated.
    pub proven_distinct: Vec<(usize, usize)>,
}

impl Nest {
    /// An empty nest with `params` parameters and no list.
    pub fn new(params: usize) -> Nest {
        Nest {
            params,
            bases: Vec::new(),
            loops: Vec::new(),
            body: Vec::new(),
            proven_distinct: Vec::new(),
        }
    }

    /// The depth of the nest.
    pub fn depth(&self) -> usize {
        self.loops.len()
    }

    /// Whether the nest is inside the bounded subset of the crate.
    pub fn check(&self, limits: &Limits) -> Result<(), Refused> {
        if self.loops.len() > limits.max_depth {
            return Err(Refused::OutOfSubset(OutOfSubset::TooDeep));
        }
        if self.params > limits.max_params {
            return Err(Refused::OutOfSubset(OutOfSubset::TooManyParams));
        }
        if self.bases.len() > limits.max_bases {
            return Err(Refused::OutOfSubset(OutOfSubset::TooManyBases));
        }
        if self.body.len() > limits.max_statements {
            return Err(Refused::OutOfSubset(OutOfSubset::TooManyStatements));
        }
        for base in &self.bases {
            if base.class >= self.bases.len() {
                return Err(Refused::OutOfSubset(OutOfSubset::BadAliasClass));
            }
            if base.len >= self.params {
                return Err(Refused::OutOfSubset(OutOfSubset::UnknownParam));
            }
            for other in &self.bases {
                if other.class == base.class && (other.len != base.len || other.elem != base.elem) {
                    return Err(Refused::OutOfSubset(OutOfSubset::BadAliasClass));
                }
            }
        }
        for (a, b) in &self.proven_distinct {
            if a == b || *a >= self.bases.len() || *b >= self.bases.len() {
                return Err(Refused::OutOfSubset(OutOfSubset::BadDistinctPair));
            }
        }
        let check_expr = |e: &Affine, level: Option<usize>| -> Result<(), Refused> {
            if e.div != 1 {
                return Err(Refused::OutOfSubset(OutOfSubset::Divided));
            }
            if !e.coefficients_are_bounded() {
                return Err(Refused::OutOfSubset(OutOfSubset::CoefficientTooLarge));
            }
            if e.last_param().is_some_and(|p| p >= self.params) {
                return Err(Refused::OutOfSubset(OutOfSubset::UnknownParam));
            }
            if let Some(k) = e.last_counter() {
                let max = level.unwrap_or(self.loops.len());
                if k >= max {
                    return Err(Refused::OutOfSubset(OutOfSubset::BoundUsesInnerCounter {
                        level: level.unwrap_or(self.loops.len()),
                        counter: k,
                    }));
                }
            }
            Ok(())
        };
        for (l, lp) in self.loops.iter().enumerate() {
            if lp.lowers.is_empty() {
                return Err(Refused::OutOfSubset(OutOfSubset::NoLowerBound { level: l }));
            }
            if lp.uppers.is_empty() {
                return Err(Refused::OutOfSubset(OutOfSubset::NoUpperBound { level: l }));
            }
            if lp.step < 1 || lp.step > limits.max_step {
                return Err(Refused::OutOfSubset(OutOfSubset::BadStep { level: l }));
            }
            for lower in &lp.lowers {
                check_expr(lower, Some(l))?;
            }
            for upper in &lp.uppers {
                check_expr(upper, Some(l))?;
            }
        }
        for (s, stmt) in self.body.iter().enumerate() {
            let Some(base) = self.bases.get(stmt.target) else {
                return Err(Refused::OutOfSubset(OutOfSubset::UnknownBase { stmt: s }));
            };
            check_expr(&stmt.index, None)?;
            let mut reads = Vec::new();
            stmt.value.collect_reads(&mut reads);
            for (base, index) in reads {
                if base >= self.bases.len() {
                    return Err(Refused::OutOfSubset(OutOfSubset::UnknownBase { stmt: s }));
                }
                check_expr(&index, None)?;
            }
            if self.expr_elem(&stmt.value)? != base.elem {
                return Err(Refused::OutOfSubset(OutOfSubset::TypeMismatch { stmt: s }));
            }
        }
        Ok(())
    }

    fn expr_elem(&self, expr: &Expr) -> Result<Elem, Refused> {
        match expr {
            Expr::ConstInt(_) | Expr::Counter(_) | Expr::Param(_) => Ok(Elem::Int),
            Expr::ConstFloat(_) => Ok(Elem::Float),
            Expr::Read { base, .. } => {
                self.bases
                    .get(*base)
                    .map(|b| b.elem)
                    .ok_or(Refused::OutOfSubset(OutOfSubset::UnknownBase {
                        stmt: usize::MAX,
                    }))
            }
            Expr::IntOp { lhs, rhs, .. } => {
                if self.expr_elem(lhs)? == Elem::Int && self.expr_elem(rhs)? == Elem::Int {
                    Ok(Elem::Int)
                } else {
                    Err(Refused::OutOfSubset(OutOfSubset::TypeMismatch {
                        stmt: usize::MAX,
                    }))
                }
            }
            Expr::FloatOp { lhs, rhs, .. } => {
                if self.expr_elem(lhs)? == Elem::Float && self.expr_elem(rhs)? == Elem::Float {
                    Ok(Elem::Float)
                } else {
                    Err(Refused::OutOfSubset(OutOfSubset::TypeMismatch {
                        stmt: usize::MAX,
                    }))
                }
            }
        }
    }

    /// The accesses of the body in program order: for each statement, its
    /// reads from left to right, then its write.
    pub fn accesses(&self) -> Vec<Access> {
        let mut out = Vec::new();
        for (s, stmt) in self.body.iter().enumerate() {
            let mut reads = Vec::new();
            stmt.value.collect_reads(&mut reads);
            let update = match &stmt.value {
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
            };
            for (position, (base, index)) in reads.into_iter().enumerate() {
                out.push(Access {
                    stmt: s,
                    base,
                    index,
                    kind: Kind::Read,
                    update: if position == 0 { update } else { None },
                });
            }
            out.push(Access {
                stmt: s,
                base: stmt.target,
                index: stmt.index.clone(),
                kind: Kind::Write,
                update: None,
            });
        }
        out
    }
}

/// The kind of an access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A read of an element.
    Read,
    /// A write of an element.
    Write,
}

/// One read or one write of an element.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Access {
    /// The statement of the body that holds the access.
    pub stmt: usize,
    /// The list touched.
    pub base: BaseId,
    /// The index of the element, affine in the counters and the parameters.
    pub index: Affine,
    /// Whether the element is read or written.
    pub kind: Kind,
    /// For the read that an update `x = x op e` uses as its left operand, the
    /// operator; `None` for every other access.
    pub update: Option<IntOp>,
}

/// The bounds of the subset the crate admits.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// The largest depth of a nest.
    pub max_depth: usize,
    /// The largest number of parameters.
    pub max_params: usize,
    /// The largest number of lists.
    pub max_bases: usize,
    /// The largest number of statements of a body.
    pub max_statements: usize,
    /// The largest constant step of a loop.
    pub max_step: i64,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_depth: 3,
            max_params: 8,
            max_bases: 16,
            max_statements: 64,
            max_step: 1024,
        }
    }
}
