//! Bounded loop-nest optimization over the Azro Typed IR (card AZ-0094).
//!
//! The crate applies the loop-nest transformations that the research of
//! AZ-0053 recommends, on a bounded subset of the nests of the Typed IR:
//! tiling, interchange, fusion, fission and skewing. It owns the whole
//! computation: the dependence test, the legality of a transformation, the
//! rewriting and the guard of the fast path use no library outside the
//! standard library and no solver.
//!
//! # The bounded subset
//!
//! A [`Nest`] is a sequence of loops with affine bounds in constant
//! parameters and in the counters of the outer loops, and a body of
//! assignments of one element of a flat list of `int` or `float`. The
//! subset admits:
//!
//! * a depth of at most [`Limits::max_depth`] (3 by default) and at most
//!   [`Limits::max_statements`] statements;
//! * indexes that are linear with integer coefficients in the counters and
//!   the parameters, with no divisor: the product of a counter and a
//!   parameter (`i * n + j`) is not representable, and a nest whose list is
//!   read through such an index is not a candidate;
//! * no instruction that may raise, no call, no `break` and no `continue`:
//!   the body cannot express them, so a nest that holds one is not a
//!   candidate and the recognition does not build a [`Nest`] for it;
//! * a constant step for each loop; a transformation requires a step of 1
//!   ([`Refused::NonUnitStep`] otherwise).
//!
//! # Dependences
//!
//! Two accesses conflict when they may touch the same list and one of them
//! writes. The test decides a pair only when the two index functions have
//! the same coefficients in the counters and in the parameters: the pairs of
//! points that touch the same element then have a difference in the lattice
//! `{ d : alpha.d = delta }`, a lattice with a constant difference. A pair
//! whose coefficients differ is undecided and the nest is refused
//! ([`Refused::Undecided`]). An integer reduction (`x = x + e`, `-` or `*`,
//! with an `e` that never reads `x`) keeps no dependence, since the integer
//! operations of Azro wrap and commute; a float accumulator keeps its
//! order.
//!
//! # Legality
//!
//! A new order of the points of the domain is legal when it keeps every
//! pair of points that touch the same element in its original order. For
//! each transformation the crate asks the lattice of every dependence an
//! exact query with a closed-form answer on integers: no solver is involved
//! and the answer is exact for the subset. When the answer shows a reversed
//! pair the transformation is refused with the difference that would be
//! reversed ([`Refused::Violated`]).
//!
//! # The guard and the fallback
//!
//! The rewriting returns the transformed nest together with a [`Guard`]:
//! a limit on the parameters that keeps every index inside an `i64`, the
//! bounds of every index as functions of the parameters, and the pairs of
//! classes of names that must be two different objects. The guard is
//! evaluated once, before the nest; when it does not hold the original nest
//! runs. The pass that uses the crate emits the guard, the fast path and
//! that fallback; the fallback is the program before the transformation.
//!
//! # What the crate does not claim
//!
//! [`validate_bounded`] runs the guarded rewriting and the original nest on
//! a list of inputs and counts the agreements. That is an evidence gathered
//! on these inputs, not a proof of equivalence on every input: the crate
//! reports it as such. The transformation itself is proved legal by the
//! queries above, and the claims it writes (the transformation, the map of
//! the counters, the dependences and the guard) are what the independent
//! checker of [`check`] verifies: that module shares no code with the pass
//! and reads only the certificate and the two nests.
//!
//! # From the Typed IR and back
//!
//! [`recognize::recognize`] reads a function of the Typed IR (`azro-ir`) and
//! builds a [`Nest`] for each loop nest of the canonical shape, or a refusal
//! with its reason. [`emit::emit`] writes the guarded rewriting of a
//! recognized nest as a module that passes the structural verifier of the
//! Typed IR. The crate depends on `azro-ir` for these two steps only.

#![forbid(unsafe_code)]

mod affine;
pub mod check;
mod dependence;
pub mod emit;
mod eval;
mod legality;
mod nest;
pub mod recognize;
mod transform;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_ir;

pub use affine::{Affine, MAX_COEFFICIENT};
pub use dependence::{Analysis, Dependence, analyze};
pub use eval::{BoundedReport, Fault, Input, Memory, Word, run, validate_bounded};
pub use nest::{
    Access, Base, BaseId, CounterId, Elem, Expr, FloatOp, IntOp, Kind, Limits, Loop, Nest, ParamId,
    Stmt,
};
pub use transform::{
    Guard, IndexBound, MAX_TILE, Rewritten, Transformation, fuse, interchange, skew, split, tile,
};

/// How the analysis treats two lists whose storage may be the same.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasPolicy {
    /// Two lists of different classes that are not proved distinct are
    /// treated as the same object: the test may report a dependence that
    /// does not exist, and a transformation may be refused.
    Conservative,
    /// Two lists of different classes are treated as distinct objects and
    /// the guard checks at run time that they are: the pair joins the
    /// [`Guard::distinct`] of the rewriting. The sufficiency of that check
    /// depends on two list objects never sharing their storage, a point the
    /// runtime owner must confirm.
    GuardIdentity,
}

/// Why the test does not decide a pair of accesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Undecided {
    /// The two index functions do not have the same coefficients.
    UnequalCoefficients,
}

/// Why a nest is outside the bounded subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutOfSubset {
    /// The nest has more loops than [`Limits::max_depth`].
    TooDeep,
    /// The nest has more parameters than [`Limits::max_params`].
    TooManyParams,
    /// The nest touches more lists than [`Limits::max_bases`].
    TooManyBases,
    /// The body has more statements than [`Limits::max_statements`].
    TooManyStatements,
    /// A class of names is not the index of a list, or two lists of one
    /// class differ in type or in length parameter.
    BadAliasClass,
    /// A parameter of a bound or of a list is not a parameter of the nest.
    UnknownParam,
    /// A pair of proved distinct classes is not a pair of two lists.
    BadDistinctPair,
    /// A bound or an index has a divisor.
    Divided,
    /// A constant or a coefficient is larger than [`MAX_COEFFICIENT`].
    CoefficientTooLarge,
    /// The bound of the loop `level` uses the counter of an inner loop.
    BoundUsesInnerCounter {
        /// The loop.
        level: usize,
        /// The counter.
        counter: usize,
    },
    /// The loop `level` has no lower bound.
    NoLowerBound {
        /// The loop.
        level: usize,
    },
    /// The loop `level` has no upper bound.
    NoUpperBound {
        /// The loop.
        level: usize,
    },
    /// The step of the loop `level` is not positive or exceeds
    /// [`Limits::max_step`].
    BadStep {
        /// The loop.
        level: usize,
    },
    /// A statement reads or writes a list that is not in the table.
    UnknownBase {
        /// The statement.
        stmt: usize,
    },
    /// The type of the value of a statement differs from the type of the
    /// elements of its list, or an operation mixes the types.
    TypeMismatch {
        /// The statement.
        stmt: usize,
    },
}

/// Why a transformation is not applied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// The test does not decide a pair of accesses.
    Undecided {
        /// Why.
        reason: Undecided,
        /// The statement of the first access.
        first: usize,
        /// The statement of the second access.
        second: usize,
    },
    /// The transformation would reverse a pair of points that touch the
    /// same element: `distance` is the difference, in the counters of the
    /// original nest, from the first statement to the second.
    Violated {
        /// The statement of the first access.
        first: usize,
        /// The statement of the second access.
        second: usize,
        /// The difference that would be reversed.
        distance: Vec<i64>,
    },
    /// The loop `level` does not step by 1.
    NonUnitStep {
        /// The loop.
        level: usize,
    },
    /// The bound of the loop `level` uses the counter of a loop that the
    /// interchange moves inside it.
    BoundUsesMovedCounter {
        /// The loop.
        level: usize,
        /// The counter.
        counter: usize,
    },
    /// The two positions are not a pair of distinct loops.
    NotALoopPair,
    /// The factor of a skew is zero or larger than [`MAX_COEFFICIENT`].
    BadSkewFactor,
    /// A tile is empty, there are more tiles than loops, or a tile is
    /// smaller than 2 or larger than [`MAX_TILE`].
    BadTile,
    /// A tiled loop has more than one lower bound.
    SeveralLowerBounds,
    /// The two nests do not have the same parameters, lists and loops.
    DifferentLoops,
    /// The position of the fission is not inside the body.
    BadSplit,
    /// The nest, or the nest the transformation builds, is outside the
    /// bounded subset.
    OutOfSubset(OutOfSubset),
}
