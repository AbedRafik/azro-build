//! The rule table of the pass: the integer rules I01 to I13, the Boolean rules
//! and the float rules F01 to F08 that sections 6 and 7 of the research of
//! AZ-0052 recommend, each with the validator that an independent checker
//! applies to one instance of the rule.
//!
//! A rule is a pair of patterns over variables. The pass matches the left
//! pattern in every class of the e-graph and makes the class equal to the
//! class it builds from the right pattern. Each equality it makes is recorded
//! as a [`RuleInstance`]; [`validate`] checks an instance against the patterns
//! of the table and against the classes and the constants of a graph, and
//! never against a statement of the pass.
//!
//! # The rules that need a condition
//!
//! A rule whose statement holds only on some inputs carries its condition in
//! the table, and [`validate`] checks it on every instance:
//!
//! * I04, I05 and I06 bind the exponent `k` of a constant `2^k` with a
//!   [`CountPat`]; I05 and I06 refuse `k = 63`, where `2^63` is the smallest
//!   int as a constant and the two sides differ (`Guard::Range`).
//! * I11 merges two shifts only when the merged count stays at most 63
//!   (`Guard::SumAtMost`); above, the merged shift raises.
//! * I12 is checked by its own validator: the divisor is a constant other than
//!   0 and -1, the two inputs on which the left side raises.
//!
//! The shifts keep their count in the node and the divisions take a constant
//! divisor, the forms that never raise ([`crate::term`]).

use std::fmt;
use std::sync::LazyLock;
use std::time::Instant;

use crate::egraph::{EGraph, Id};
use crate::pass::{Limits, Statistics};
use crate::term::{BinOp, Float, Node, ShiftOp, Ty, UnOp, Value};

/// The version of the rule table. Version 2 adds the rules I04, I05, I06,
/// I11 and I12, the two shift identities of I08 and the float rules F01 to
/// F08, with the forms that never raise.
pub const RULE_TABLE_VERSION: u16 = 2;

/// An identifier of the rule table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleId {
    /// `a + b` = `b + a`.
    AddComm,
    /// `(a + b) + c` = `a + (b + c)`.
    AddAssoc,
    /// `a + (b + c)` = `(a + b) + c`.
    AddAssocBack,
    /// `a * b` = `b * a`.
    MulComm,
    /// `(a * b) * c` = `a * (b * c)`.
    MulAssoc,
    /// `a * (b * c)` = `(a * b) * c`.
    MulAssocBack,
    /// `(a + b) * c` = `a * c + b * c`.
    Distribute,
    /// `a * c + b * c` = `(a + b) * c`.
    Factor,
    /// `a ** 0` = `1`.
    PowZero,
    /// `a ** 1` = `a`.
    PowOne,
    /// `a ** 2` = `a * a`.
    PowSquare,
    /// `a ** 3` = `a * a * a`.
    PowCube,
    /// `a - a` = `0`.
    SubSelf,
    /// `a + 0` = `a`.
    AddZero,
    /// `a * 1` = `a`.
    MulOne,
    /// `a * 0` = `0`.
    MulZero,
    /// `-(-a)` = `a`.
    NegNeg,
    /// `~~a` = `a`.
    NotNot,
    /// `a & a` = `a` on two ints.
    AndSelf,
    /// `a ^ a` = `0`.
    XorSelf,
    /// `a | 0` = `a`.
    OrZero,
    /// `a ^ 0` = `a`.
    XorZero,
    /// `a & -1` = `a`.
    AndMinusOne,
    /// `-a` = `a * -1`.
    NegAsMul,
    /// `a * -1` = `-a`.
    MulMinusOne,
    /// `(a + b) - b` = `a`.
    AddSubCancel,
    /// `a < b` = `b > a`.
    LtGt,
    /// `b > a` = `a < b`.
    GtLt,
    /// `a != a` = `false`.
    NeSelf,
    /// `a < a` = `false`.
    LtSelf,
    /// `a and a` = `a`.
    BoolAndSelf,
    /// `a and true` = `a`.
    BoolAndTrue,
    /// `true and a` = `a`.
    BoolTrueAnd,
    /// `a or false` = `a`.
    BoolOrFalse,
    /// `false or a` = `a`.
    BoolFalseOr,
    /// `a xor a` = `false`.
    BoolXorSelf,
    /// `not (a and b)` = `(not a) or (not b)`.
    DeMorganAnd,
    /// `(not a) or (not b)` = `not (a and b)`.
    DeMorganAndBack,
    /// `not (a or b)` = `(not a) and (not b)`.
    DeMorganOr,
    /// `(not a) and (not b)` = `not (a or b)`.
    DeMorganOrBack,
    /// `truthy a` = `a != 0` on an int.
    TruthyInt,
    /// `a * 2^k` = `a << k` for a constant `k` of at most 63.
    MulPow2ToShift,
    /// `a // 2^k` = `a >> k` for a constant `k` of at most 62.
    FloorDivPow2ToShift,
    /// `a % 2^k` = `a & (2^k - 1)` for a constant `k` from 1 to 62.
    ModPow2ToMask,
    /// `a << 0` = `a`.
    ShlZero,
    /// `a >> 0` = `a`.
    ShrZero,
    /// `(a << x) << y` = `a << (x + y)` when `x + y` is at most 63.
    ShlMerge,
    /// `(a >> x) >> y` = `a >> (x + y)` when `x + y` is at most 63.
    ShrMerge,
    /// `(a // b) * b + a % b` = `a` for a constant `b` other than 0 and -1.
    DivModIdentity,
    /// `a + -0.0` = `a`.
    FloatAddNegZero,
    /// `a - 0.0` = `a`.
    FloatSubZero,
    /// `a * 1.0` = `a`.
    FloatMulOne,
    /// `a + a` = `a * 2.0`.
    FloatAddSelf,
    /// `-(-a)` = `a` on a float.
    FloatNegNeg,
    /// `a / 2.0` = `a * 0.5`.
    FloatDivTwo,
    /// `a / 1.0` = `a`.
    FloatDivOne,
    /// `a < b` = `b > a` on two floats.
    FloatLtGt,
    /// `a <= b` = `b >= a` on two floats.
    FloatLeGe,
    /// An instruction whose operands are constants is their constant result.
    ConstantFold,
    /// Two instructions of the same family on equal operands are one value.
    CommonSubexpression,
}

impl RuleId {
    /// The identifier of the research: the table of section 6 (`I01` to
    /// `I13`), its paragraph on the booleans (`B`), its rule on `truthy`
    /// (`T`), its table of section 7 (`F01` to `F08`), or its section 2,
    /// item 5, for the constant folding (`CF`).
    pub const fn source(self) -> &'static str {
        match self {
            Self::AddComm | Self::AddAssoc | Self::AddAssocBack => "I01",
            Self::MulComm | Self::MulAssoc | Self::MulAssocBack => "I02",
            Self::Distribute | Self::Factor => "I03",
            Self::MulPow2ToShift => "I04",
            Self::FloorDivPow2ToShift => "I05",
            Self::ModPow2ToMask => "I06",
            Self::PowZero | Self::PowOne | Self::PowSquare | Self::PowCube => "I07",
            Self::SubSelf
            | Self::AddZero
            | Self::MulOne
            | Self::MulZero
            | Self::NegNeg
            | Self::NotNot
            | Self::AndSelf
            | Self::XorSelf
            | Self::OrZero
            | Self::XorZero
            | Self::AndMinusOne
            | Self::NegAsMul
            | Self::MulMinusOne
            | Self::ShlZero
            | Self::ShrZero => "I08",
            Self::AddSubCancel => "I09",
            Self::LtGt | Self::GtLt | Self::NeSelf | Self::LtSelf => "I10",
            Self::ShlMerge | Self::ShrMerge => "I11",
            Self::DivModIdentity => "I12",
            Self::BoolAndSelf
            | Self::BoolAndTrue
            | Self::BoolTrueAnd
            | Self::BoolOrFalse
            | Self::BoolFalseOr
            | Self::BoolXorSelf
            | Self::DeMorganAnd
            | Self::DeMorganAndBack
            | Self::DeMorganOr
            | Self::DeMorganOrBack => "B",
            Self::TruthyInt => "T",
            Self::FloatAddNegZero => "F01",
            Self::FloatSubZero => "F02",
            Self::FloatMulOne => "F03",
            Self::FloatAddSelf => "F04",
            Self::FloatNegNeg => "F05",
            Self::FloatDivTwo | Self::FloatDivOne => "F06",
            Self::FloatLtGt | Self::FloatLeGe => "F07",
            Self::ConstantFold => "CF",
            Self::CommonSubexpression => "I13",
        }
    }

    /// The rule as the research states it. On the booleans, `not x` is
    /// `x xor true`, the complement of the Boolean ring.
    pub const fn statement(self) -> &'static str {
        match self {
            Self::AddComm => "`a + b` = `b + a`",
            Self::AddAssoc => "`(a + b) + c` = `a + (b + c)`",
            Self::AddAssocBack => "`a + (b + c)` = `(a + b) + c`",
            Self::MulComm => "`a * b` = `b * a`",
            Self::MulAssoc => "`(a * b) * c` = `a * (b * c)`",
            Self::MulAssocBack => "`a * (b * c)` = `(a * b) * c`",
            Self::Distribute => "`(a + b) * c` = `a * c + b * c`",
            Self::Factor => "`a * c + b * c` = `(a + b) * c`",
            Self::PowZero => "`a ** 0` = `1`",
            Self::PowOne => "`a ** 1` = `a`",
            Self::PowSquare => "`a ** 2` = `a * a`",
            Self::PowCube => "`a ** 3` = `a * a * a`",
            Self::SubSelf => "`a - a` = `0`",
            Self::AddZero => "`a + 0` = `a`",
            Self::MulOne => "`a * 1` = `a`",
            Self::MulZero => "`a * 0` = `0`",
            Self::NegNeg => "`-(-a)` = `a`",
            Self::NotNot => "`~~a` = `a`",
            Self::AndSelf => "`a & a` = `a`",
            Self::XorSelf => "`a ^ a` = `0`",
            Self::OrZero => "`a | 0` = `a`",
            Self::XorZero => "`a ^ 0` = `a`",
            Self::AndMinusOne => "`a & -1` = `a`",
            Self::NegAsMul => "`-a` = `a * -1`",
            Self::MulMinusOne => "`a * -1` = `-a`",
            Self::AddSubCancel => "`(a + b) - b` = `a`",
            Self::LtGt => "`a < b` = `b > a`",
            Self::GtLt => "`b > a` = `a < b`",
            Self::NeSelf => "`a != a` = `false`",
            Self::LtSelf => "`a < a` = `false`",
            Self::BoolAndSelf => "`a and a` = `a`",
            Self::BoolAndTrue => "`a and true` = `a`",
            Self::BoolTrueAnd => "`true and a` = `a`",
            Self::BoolOrFalse => "`a or false` = `a`",
            Self::BoolFalseOr => "`false or a` = `a`",
            Self::BoolXorSelf => "`a xor a` = `false`",
            Self::DeMorganAnd => "`not (a and b)` = `(not a) or (not b)`",
            Self::DeMorganAndBack => "`(not a) or (not b)` = `not (a and b)`",
            Self::DeMorganOr => "`not (a or b)` = `(not a) and (not b)`",
            Self::DeMorganOrBack => "`(not a) and (not b)` = `not (a or b)`",
            Self::TruthyInt => "`truthy a` = `a != 0` on an int",
            Self::MulPow2ToShift => "`a * 2^k` = `a << k` for a constant `k` of at most 63",
            Self::FloorDivPow2ToShift => "`a // 2^k` = `a >> k` for a constant `k` of at most 62",
            Self::ModPow2ToMask => "`a % 2^k` = `a & (2^k - 1)` for a constant `k` from 1 to 62",
            Self::ShlZero => "`a << 0` = `a`",
            Self::ShrZero => "`a >> 0` = `a`",
            Self::ShlMerge => "`(a << x) << y` = `a << (x + y)` when `x + y` is at most 63",
            Self::ShrMerge => "`(a >> x) >> y` = `a >> (x + y)` when `x + y` is at most 63",
            Self::DivModIdentity => {
                "`(a // b) * b + a % b` = `a` for a constant `b` other than 0 and -1"
            }
            Self::FloatAddNegZero => "`a + -0.0` = `a`",
            Self::FloatSubZero => "`a - 0.0` = `a`",
            Self::FloatMulOne => "`a * 1.0` = `a`",
            Self::FloatAddSelf => "`a + a` = `a * 2.0`",
            Self::FloatNegNeg => "`-(-a)` = `a` on a float",
            Self::FloatDivTwo => "`a / 2.0` = `a * 0.5`",
            Self::FloatDivOne => "`a / 1.0` = `a`",
            Self::FloatLtGt => "`a < b` = `b > a` on two floats",
            Self::FloatLeGe => "`a <= b` = `b >= a` on two floats",
            Self::ConstantFold => {
                "an instruction on constant operands is the constant of its result"
            }
            Self::CommonSubexpression => {
                "two instructions of the same family on equal operands are one value"
            }
        }
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} ({})", self, self.source())
    }
}

/// The pattern of a count: the constant count of a shift, or the exponent of
/// a constant `2^k`. A variable binds one count of the instance; a sum is
/// built on the right side of a rule, on counts the left side bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CountPat {
    /// A fixed count.
    Const(u32),
    /// A variable of the rule, bound to one count.
    Var(u8),
    /// The sum of two variables of the rule.
    Sum(u8, u8),
}

/// A pattern over classes: one side of a rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pat {
    /// A variable of the rule, bound to one class.
    Var(u8),
    /// A class that holds the constant.
    ConstInt(i64),
    /// A class that holds the constant.
    ConstBool(bool),
    /// A class that holds the constant, by its bits.
    ConstFloat(Float),
    /// A unary instruction on the pattern.
    Un(UnOp, Box<Pat>),
    /// A binary instruction on the two patterns.
    Bin(BinOp, Box<Pat>, Box<Pat>),
    /// `ipow` on the pattern, with the constant exponent.
    Pow(Box<Pat>, u64),
    /// A shift on the pattern, with the count pattern.
    Shift(ShiftOp, Box<Pat>, CountPat),
    /// A class that holds the constant `2^k`, where `k` is bound by the count
    /// pattern; `2^63` is the smallest int.
    ConstPow2(CountPat),
    /// A class that holds the constant `2^k - 1`, the mask of the low `k`
    /// bits, where `k` is bound by the count pattern.
    ConstLowBits(CountPat),
}

fn v(index: u8) -> Pat {
    Pat::Var(index)
}

fn ci(value: i64) -> Pat {
    Pat::ConstInt(value)
}

fn cb(value: bool) -> Pat {
    Pat::ConstBool(value)
}

fn cf(value: f64) -> Pat {
    Pat::ConstFloat(Float::of(value))
}

fn un(op: UnOp, operand: Pat) -> Pat {
    Pat::Un(op, Box::new(operand))
}

fn bin(op: BinOp, lhs: Pat, rhs: Pat) -> Pat {
    Pat::Bin(op, Box::new(lhs), Box::new(rhs))
}

fn pow(base: Pat, exponent: u64) -> Pat {
    Pat::Pow(Box::new(base), exponent)
}

fn shift(op: ShiftOp, operand: Pat, count: CountPat) -> Pat {
    Pat::Shift(op, Box::new(operand), count)
}

/// A count variable of the rule.
fn cvar(index: u8) -> CountPat {
    CountPat::Var(index)
}

/// The complement of the Boolean ring: `not x`.
fn not(operand: Pat) -> Pat {
    bin(BinOp::BXor, operand, cb(true))
}

/// A condition of a rule on the counts its left side bound. An instance
/// whose counts do not satisfy every condition of its rule is not an
/// instance of the rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guard {
    /// The count of the variable is in `min..=max`.
    Range {
        /// The count variable.
        count: u8,
        /// The smallest count accepted.
        min: u32,
        /// The largest count accepted.
        max: u32,
    },
    /// The sum of two counts is at most `max`.
    SumAtMost {
        /// The first count variable.
        lhs: u8,
        /// The second count variable.
        rhs: u8,
        /// The largest sum accepted.
        max: u32,
    },
}

impl Guard {
    /// The condition on the counts of an instance, by index of the count
    /// variable; a missing count satisfies no condition.
    pub fn holds(self, counts: &[Option<u32>]) -> bool {
        let get = |index: u8| counts.get(usize::from(index)).copied().flatten();
        match self {
            Self::Range { count, min, max } => get(count).is_some_and(|k| k >= min && k <= max),
            Self::SumAtMost { lhs, rhs, max } => match (get(lhs), get(rhs)) {
                (Some(a), Some(b)) => a + b <= max,
                _ => false,
            },
        }
    }
}

/// One entry of the rule table: the patterns of a rule, the type of the
/// class it applies to and the conditions on its counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    /// The identifier of the rule.
    pub id: RuleId,
    /// The type of the class the left pattern is matched in.
    pub ty: Ty,
    /// The left side.
    pub left: Pat,
    /// The right side.
    pub right: Pat,
    /// The conditions on the counts of an instance.
    pub guards: Vec<Guard>,
}

static TABLE: LazyLock<Vec<Rule>> = LazyLock::new(|| {
    use BinOp::*;
    use RuleId::*;
    use ShiftOp::{Left, Right};
    use Ty::{Bool, Float, Int};
    vec![
        rule(AddComm, Int, bin(IAdd, v(0), v(1)), bin(IAdd, v(1), v(0))),
        rule(
            AddAssoc,
            Int,
            bin(IAdd, bin(IAdd, v(0), v(1)), v(2)),
            bin(IAdd, v(0), bin(IAdd, v(1), v(2))),
        ),
        rule(
            AddAssocBack,
            Int,
            bin(IAdd, v(0), bin(IAdd, v(1), v(2))),
            bin(IAdd, bin(IAdd, v(0), v(1)), v(2)),
        ),
        rule(MulComm, Int, bin(IMul, v(0), v(1)), bin(IMul, v(1), v(0))),
        rule(
            MulAssoc,
            Int,
            bin(IMul, bin(IMul, v(0), v(1)), v(2)),
            bin(IMul, v(0), bin(IMul, v(1), v(2))),
        ),
        rule(
            MulAssocBack,
            Int,
            bin(IMul, v(0), bin(IMul, v(1), v(2))),
            bin(IMul, bin(IMul, v(0), v(1)), v(2)),
        ),
        rule(
            Distribute,
            Int,
            bin(IMul, bin(IAdd, v(0), v(1)), v(2)),
            bin(IAdd, bin(IMul, v(0), v(2)), bin(IMul, v(1), v(2))),
        ),
        rule(
            Factor,
            Int,
            bin(IAdd, bin(IMul, v(0), v(2)), bin(IMul, v(1), v(2))),
            bin(IMul, bin(IAdd, v(0), v(1)), v(2)),
        ),
        rule(PowZero, Int, pow(v(0), 0), ci(1)),
        rule(PowOne, Int, pow(v(0), 1), v(0)),
        rule(PowSquare, Int, pow(v(0), 2), bin(IMul, v(0), v(0))),
        rule(
            PowCube,
            Int,
            pow(v(0), 3),
            bin(IMul, bin(IMul, v(0), v(0)), v(0)),
        ),
        rule(SubSelf, Int, bin(ISub, v(0), v(0)), ci(0)),
        rule(AddZero, Int, bin(IAdd, v(0), ci(0)), v(0)),
        rule(MulOne, Int, bin(IMul, v(0), ci(1)), v(0)),
        rule(MulZero, Int, bin(IMul, v(0), ci(0)), ci(0)),
        rule(NegNeg, Int, un(UnOp::INeg, un(UnOp::INeg, v(0))), v(0)),
        rule(NotNot, Int, un(UnOp::BNot, un(UnOp::BNot, v(0))), v(0)),
        rule(AndSelf, Int, bin(BAnd, v(0), v(0)), v(0)),
        rule(XorSelf, Int, bin(BXor, v(0), v(0)), ci(0)),
        rule(OrZero, Int, bin(BOr, v(0), ci(0)), v(0)),
        rule(XorZero, Int, bin(BXor, v(0), ci(0)), v(0)),
        rule(AndMinusOne, Int, bin(BAnd, v(0), ci(-1)), v(0)),
        rule(NegAsMul, Int, un(UnOp::INeg, v(0)), bin(IMul, v(0), ci(-1))),
        rule(
            MulMinusOne,
            Int,
            bin(IMul, v(0), ci(-1)),
            un(UnOp::INeg, v(0)),
        ),
        rule(
            AddSubCancel,
            Int,
            bin(ISub, bin(IAdd, v(0), v(1)), v(1)),
            v(0),
        ),
        rule(LtGt, Bool, bin(ILt, v(0), v(1)), bin(IGt, v(1), v(0))),
        rule(GtLt, Bool, bin(IGt, v(1), v(0)), bin(ILt, v(0), v(1))),
        rule(NeSelf, Bool, bin(INe, v(0), v(0)), cb(false)),
        rule(LtSelf, Bool, bin(ILt, v(0), v(0)), cb(false)),
        rule(BoolAndSelf, Bool, bin(BAnd, v(0), v(0)), v(0)),
        rule(BoolAndTrue, Bool, bin(BAnd, v(0), cb(true)), v(0)),
        rule(BoolTrueAnd, Bool, bin(BAnd, cb(true), v(0)), v(0)),
        rule(BoolOrFalse, Bool, bin(BOr, v(0), cb(false)), v(0)),
        rule(BoolFalseOr, Bool, bin(BOr, cb(false), v(0)), v(0)),
        rule(BoolXorSelf, Bool, bin(BXor, v(0), v(0)), cb(false)),
        rule(
            DeMorganAnd,
            Bool,
            not(bin(BAnd, v(0), v(1))),
            bin(BOr, not(v(0)), not(v(1))),
        ),
        rule(
            DeMorganAndBack,
            Bool,
            bin(BOr, not(v(0)), not(v(1))),
            not(bin(BAnd, v(0), v(1))),
        ),
        rule(
            DeMorganOr,
            Bool,
            not(bin(BOr, v(0), v(1))),
            bin(BAnd, not(v(0)), not(v(1))),
        ),
        rule(
            DeMorganOrBack,
            Bool,
            bin(BAnd, not(v(0)), not(v(1))),
            not(bin(BOr, v(0), v(1))),
        ),
        rule(
            TruthyInt,
            Bool,
            un(UnOp::Truthy, v(0)),
            bin(INe, v(0), ci(0)),
        ),
        // I04: a multiplication by the constant 2^k is a shift by k; the
        // shift keeps its count in the node, so it never raises.
        rule(
            MulPow2ToShift,
            Int,
            bin(IMul, v(0), Pat::ConstPow2(cvar(0))),
            shift(Left, v(0), cvar(0)),
        ),
        // I05: the divisor 2^k is a positive constant for k of at most 62;
        // at 63 it is the smallest int and `a // 2^63` differs from `a >> 63`.
        guarded(
            FloorDivPow2ToShift,
            Int,
            bin(IFloorDiv, v(0), Pat::ConstPow2(cvar(0))),
            shift(Right, v(0), cvar(0)),
            vec![Guard::Range {
                count: 0,
                min: 0,
                max: 62,
            }],
        ),
        // I06: the remainder by 2^k is the mask of the low k bits, for k
        // from 1 to 62.
        guarded(
            ModPow2ToMask,
            Int,
            bin(IMod, v(0), Pat::ConstPow2(cvar(0))),
            bin(BAnd, v(0), Pat::ConstLowBits(cvar(0))),
            vec![Guard::Range {
                count: 0,
                min: 1,
                max: 62,
            }],
        ),
        rule(ShlZero, Int, shift(Left, v(0), CountPat::Const(0)), v(0)),
        rule(ShrZero, Int, shift(Right, v(0), CountPat::Const(0)), v(0)),
        // I11: two shifts merge only when the merged count stays at most 63.
        guarded(
            ShlMerge,
            Int,
            shift(Left, shift(Left, v(0), cvar(0)), cvar(1)),
            shift(Left, v(0), CountPat::Sum(0, 1)),
            vec![Guard::SumAtMost {
                lhs: 0,
                rhs: 1,
                max: 63,
            }],
        ),
        guarded(
            ShrMerge,
            Int,
            shift(Right, shift(Right, v(0), cvar(0)), cvar(1)),
            shift(Right, v(0), CountPat::Sum(0, 1)),
            vec![Guard::SumAtMost {
                lhs: 0,
                rhs: 1,
                max: 63,
            }],
        ),
        // I12: the validator checks that the divisor is a constant other
        // than 0 and -1, the two inputs on which the left side raises.
        rule(
            DivModIdentity,
            Int,
            bin(
                IAdd,
                bin(IMul, bin(IFloorDiv, v(0), v(1)), v(1)),
                bin(IMod, v(0), v(1)),
            ),
            v(0),
        ),
        // F01 to F07: no reassociation, no change of the sign of a zero,
        // no rule on the bits of a NaN.
        rule(FloatAddNegZero, Float, bin(FAdd, v(0), cf(-0.0)), v(0)),
        rule(FloatSubZero, Float, bin(FSub, v(0), cf(0.0)), v(0)),
        rule(FloatMulOne, Float, bin(FMul, v(0), cf(1.0)), v(0)),
        rule(
            FloatAddSelf,
            Float,
            bin(FAdd, v(0), v(0)),
            bin(FMul, v(0), cf(2.0)),
        ),
        rule(
            FloatNegNeg,
            Float,
            un(UnOp::FNeg, un(UnOp::FNeg, v(0))),
            v(0),
        ),
        rule(
            FloatDivTwo,
            Float,
            bin(FDiv, v(0), cf(2.0)),
            bin(FMul, v(0), cf(0.5)),
        ),
        rule(FloatDivOne, Float, bin(FDiv, v(0), cf(1.0)), v(0)),
        rule(FloatLtGt, Bool, bin(FLt, v(0), v(1)), bin(FGt, v(1), v(0))),
        rule(FloatLeGe, Bool, bin(FLe, v(0), v(1)), bin(FGe, v(1), v(0))),
    ]
});

fn rule(id: RuleId, ty: Ty, left: Pat, right: Pat) -> Rule {
    guarded(id, ty, left, right, Vec::new())
}

fn guarded(id: RuleId, ty: Ty, left: Pat, right: Pat, guards: Vec<Guard>) -> Rule {
    Rule {
        id,
        ty,
        left,
        right,
        guards,
    }
}

/// The rule table, in the order the pass applies its rules.
pub fn table() -> &'static [Rule] {
    &TABLE
}

/// The number of variables of a pattern.
pub fn var_count(pat: &Pat) -> usize {
    match pat {
        Pat::Var(index) => usize::from(*index) + 1,
        Pat::ConstInt(_) | Pat::ConstBool(_) | Pat::ConstFloat(_) => 0,
        Pat::ConstPow2(_) | Pat::ConstLowBits(_) => 0,
        Pat::Un(_, operand) => var_count(operand),
        Pat::Bin(_, lhs, rhs) => var_count(lhs).max(var_count(rhs)),
        Pat::Pow(base, _) | Pat::Shift(_, base, _) => var_count(base),
    }
}

/// The number of count variables of a count pattern.
pub fn count_var_count(count: &CountPat) -> usize {
    match count {
        CountPat::Const(_) => 0,
        CountPat::Var(index) => usize::from(*index) + 1,
        CountPat::Sum(lhs, rhs) => (usize::from(*lhs) + 1).max(usize::from(*rhs) + 1),
    }
}

/// The number of count variables of a pattern.
pub fn count_vars(pat: &Pat) -> usize {
    match pat {
        Pat::Var(_) | Pat::ConstInt(_) | Pat::ConstBool(_) | Pat::ConstFloat(_) => 0,
        Pat::ConstPow2(count) | Pat::ConstLowBits(count) => count_var_count(count),
        Pat::Un(_, operand) => count_vars(operand),
        Pat::Bin(_, lhs, rhs) => count_vars(lhs).max(count_vars(rhs)),
        Pat::Pow(base, _) => count_vars(base),
        Pat::Shift(_, operand, count) => count_vars(operand).max(count_var_count(count)),
    }
}

/// The number of count variables of a rule.
pub fn rule_count_vars(rule: &Rule) -> usize {
    count_vars(&rule.left).max(count_vars(&rule.right))
}

/// The node of a constant.
pub fn node_of_value(value: Value) -> Node<Id> {
    match value {
        Value::Int(v) => Node::ConstInt(v),
        Value::Bool(v) => Node::ConstBool(v),
        Value::Float(v) => Node::ConstFloat(v),
    }
}

/// The constant `2^k` as an `int`: `1 << k`, the smallest int at 63.
const fn pow2(k: u32) -> i64 {
    (1u64 << k) as i64
}

/// The exponent of a constant `2^k`, when the constant is one.
const fn exponent_of_pow2(value: i64) -> Option<u32> {
    let bits = value as u64;
    if bits != 0 && bits.is_power_of_two() {
        Some(bits.trailing_zeros())
    } else {
        None
    }
}

/// The mask `2^k - 1` as an `int`: the low `k` bits, `0` at `k = 0`.
const fn low_bits(k: u32) -> i64 {
    ((1u64 << k) - 1) as i64
}

/// The exponent of the mask `2^k - 1` a constant is, when it is one.
const fn exponent_of_low_bits(value: i64) -> Option<u32> {
    if value == 0 {
        return Some(0);
    }
    let complement = !(value as u64);
    if complement.is_power_of_two() {
        Some(complement.trailing_zeros())
    } else {
        None
    }
}

/// One way a pattern matches a class.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Match {
    /// The class of each variable, by index.
    pub vars: Vec<Option<Id>>,
    /// The count of each count variable, by index.
    pub counts: Vec<Option<u32>>,
    /// The e-nodes of the pattern that are instructions, in pre-order.
    pub nodes: Vec<Node<Id>>,
}

impl Match {
    /// A partial match of a pattern with `vars` variables and `counts` count
    /// variables.
    pub fn partial(vars: usize, counts: usize) -> Self {
        Self {
            vars: vec![None; vars],
            counts: vec![None; counts],
            nodes: Vec::new(),
        }
    }

    /// Whether every variable and every count variable is bound.
    pub fn is_complete(&self) -> bool {
        self.vars.iter().all(Option::is_some) && self.counts.iter().all(Option::is_some)
    }
}

/// Binds a count variable, or checks a bound one; `false` when the count
/// pattern does not hold on the count.
fn match_count(count_pat: &CountPat, count: u32, counts: &mut [Option<u32>]) -> bool {
    match count_pat {
        CountPat::Const(k) => *k == count,
        CountPat::Var(index) => match counts[usize::from(*index)] {
            Some(held) => held == count,
            None => {
                counts[usize::from(*index)] = Some(count);
                true
            }
        },
        CountPat::Sum(lhs, rhs) => match (counts[usize::from(*lhs)], counts[usize::from(*rhs)]) {
            (Some(a), Some(b)) => a + b == count,
            _ => false,
        },
    }
}

/// Binds the exponent of a constant that a count pattern names, when the
/// class holds that constant.
fn match_constant_count(
    bound: Option<u32>,
    count_pat: &CountPat,
    counts: &mut [Option<u32>],
) -> bool {
    match bound {
        Some(count) => match_count(count_pat, count, counts),
        None => false,
    }
}

/// The class a pattern builds on given variables, and the e-node of its root
/// when the root is an instruction or a constant.
pub type Built = (Id, Option<Node<Id>>);

fn match_pat(graph: &EGraph, pat: &Pat, class: Id, mut partial: Match, out: &mut Vec<Match>) {
    match pat {
        Pat::Var(index) => match partial.vars[usize::from(*index)] {
            Some(held) if held != class => {}
            _ => {
                partial.vars[usize::from(*index)] = Some(class);
                out.push(partial);
            }
        },
        Pat::ConstInt(value) => {
            if graph.constant(class) == Some(Value::Int(*value)) {
                out.push(partial);
            }
        }
        Pat::ConstBool(value) => {
            if graph.constant(class) == Some(Value::Bool(*value)) {
                out.push(partial);
            }
        }
        Pat::ConstFloat(value) => {
            if graph.constant(class) == Some(Value::Float(*value)) {
                out.push(partial);
            }
        }
        Pat::ConstPow2(count_pat) => {
            if let Some(Value::Int(value)) = graph.constant(class)
                && match_constant_count(exponent_of_pow2(value), count_pat, &mut partial.counts)
            {
                out.push(partial);
            }
        }
        Pat::ConstLowBits(count_pat) => {
            if let Some(Value::Int(value)) = graph.constant(class)
                && match_constant_count(exponent_of_low_bits(value), count_pat, &mut partial.counts)
            {
                out.push(partial);
            }
        }
        Pat::Un(op, operand) => {
            for &node_id in graph.members(class) {
                if let Node::Unary {
                    op: found,
                    operand: arg,
                } = graph.canonical_node(node_id)
                    && found == *op
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::Unary {
                        op: *op,
                        operand: arg,
                    });
                    match_pat(graph, operand, graph.find(arg), next, out);
                }
            }
        }
        Pat::Shift(op, operand, count_pat) => {
            for &node_id in graph.members(class) {
                if let Node::Shift {
                    op: found,
                    operand: arg,
                    count,
                } = graph.canonical_node(node_id)
                    && found == *op
                    && match_count(count_pat, count, &mut partial.counts)
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::Shift {
                        op: *op,
                        operand: arg,
                        count,
                    });
                    match_pat(graph, operand, graph.find(arg), next, out);
                }
            }
        }
        Pat::Bin(op, lhs, rhs) => {
            for &node_id in graph.members(class) {
                if let Node::Binary {
                    op: found,
                    lhs: left,
                    rhs: right,
                } = graph.canonical_node(node_id)
                    && found == *op
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::Binary {
                        op: *op,
                        lhs: left,
                        rhs: right,
                    });
                    let mut lefts = Vec::new();
                    match_pat(graph, lhs, graph.find(left), next, &mut lefts);
                    for left_match in lefts {
                        match_pat(graph, rhs, graph.find(right), left_match, out);
                    }
                }
            }
        }
        Pat::Pow(base, exponent) => {
            for &node_id in graph.members(class) {
                if let Node::IPow {
                    base: arg,
                    exponent: found,
                } = graph.canonical_node(node_id)
                    && found == *exponent
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::IPow {
                        base: arg,
                        exponent: found,
                    });
                    match_pat(graph, base, graph.find(arg), next, out);
                }
            }
        }
    }
}

/// Every way the pattern matches the class.
pub fn matches(graph: &EGraph, pat: &Pat, class: Id) -> Vec<Match> {
    let mut found = Vec::new();
    let partial = Match::partial(var_count(pat), count_vars(pat));
    match_pat(graph, pat, graph.find(class), partial, &mut found);
    found
}

/// The count a count pattern names on bound counts.
fn resolve_count(count_pat: &CountPat, counts: &[u32]) -> u32 {
    match count_pat {
        CountPat::Const(k) => *k,
        CountPat::Var(index) => counts[usize::from(*index)],
        CountPat::Sum(lhs, rhs) => counts[usize::from(*lhs)] + counts[usize::from(*rhs)],
    }
}

/// Builds a pattern on the classes of its variables and the counts of its
/// count variables. `mk` adds an e-node to a graph and returns its class; an
/// instruction is built after its operands.
fn realize<E>(
    pat: &Pat,
    vars: &[Id],
    counts: &[u32],
    mk: &mut impl FnMut(Node<Id>) -> Result<Id, E>,
) -> Result<Built, E> {
    Ok(match pat {
        Pat::Var(index) => (vars[usize::from(*index)], None),
        Pat::ConstInt(value) => {
            let node = Node::ConstInt(*value);
            (mk(node)?, Some(node))
        }
        Pat::ConstBool(value) => {
            let node = Node::ConstBool(*value);
            (mk(node)?, Some(node))
        }
        Pat::ConstFloat(value) => {
            let node = Node::ConstFloat(*value);
            (mk(node)?, Some(node))
        }
        Pat::ConstPow2(count_pat) => {
            let node = Node::ConstInt(pow2(resolve_count(count_pat, counts)));
            (mk(node)?, Some(node))
        }
        Pat::ConstLowBits(count_pat) => {
            let node = Node::ConstInt(low_bits(resolve_count(count_pat, counts)));
            (mk(node)?, Some(node))
        }
        Pat::Un(op, operand) => {
            let operand = realize(operand, vars, counts, mk)?.0;
            let node = Node::Unary { op: *op, operand };
            (mk(node)?, Some(node))
        }
        Pat::Shift(op, operand, count_pat) => {
            let operand = realize(operand, vars, counts, mk)?.0;
            let node = Node::Shift {
                op: *op,
                operand,
                count: resolve_count(count_pat, counts),
            };
            (mk(node)?, Some(node))
        }
        Pat::Bin(op, lhs, rhs) => {
            let lhs = realize(lhs, vars, counts, mk)?.0;
            let rhs = realize(rhs, vars, counts, mk)?.0;
            let node = Node::Binary { op: *op, lhs, rhs };
            (mk(node)?, Some(node))
        }
        Pat::Pow(base, exponent) => {
            let base = realize(base, vars, counts, mk)?.0;
            let node = Node::IPow {
                base,
                exponent: *exponent,
            };
            (mk(node)?, Some(node))
        }
    })
}

/// What a validator reads to check an instance: the classes and the constants
/// of the graph of the checker, never a statement of the pass.
pub trait ClassLookup {
    /// The e-node with its operands replaced by their canonical classes.
    fn canonicalize(&self, node: Node<Id>) -> Node<Id>;
    /// The class that holds the e-node, when the graph holds it.
    fn class_of(&self, node: &Node<Id>) -> Option<Id>;
    /// The constant a class holds, when one of its e-nodes is a constant.
    fn constant_of(&self, class: Id) -> Option<Value>;
}

impl ClassLookup for EGraph {
    fn canonicalize(&self, node: Node<Id>) -> Node<Id> {
        EGraph::canonicalize(self, node)
    }

    fn class_of(&self, node: &Node<Id>) -> Option<Id> {
        EGraph::class_of(self, node)
    }

    fn constant_of(&self, class: Id) -> Option<Value> {
        self.constant(class)
    }
}

/// The constant of an instruction whose operands are all constants. An
/// instruction that raises on its operands has no constant: it is never
/// folded.
pub fn fold(node: Node<Id>, lookup: &dyn ClassLookup) -> Option<Value> {
    let constant = |class: Id| lookup.constant_of(class);
    match node {
        Node::Unary { op, operand } => op.eval(constant(operand)?),
        Node::Shift { op, operand, count } => match constant(operand)? {
            Value::Int(a) => op.eval(a, count),
            Value::Bool(_) | Value::Float(_) => None,
        },
        Node::Binary { op, lhs, rhs } => op.eval(constant(lhs)?, constant(rhs)?),
        Node::IPow { base, exponent } => match constant(base)? {
            Value::Int(base) => Some(Value::Int(crate::term::wrapping_pow(base, exponent))),
            Value::Bool(_) | Value::Float(_) => None,
        },
        Node::ConstInt(_) | Node::ConstBool(_) | Node::ConstFloat(_) | Node::Input(_) => None,
    }
}

/// One application of a rule: the e-nodes the left side matched, and the
/// e-node built for the right side (`None` when the right side is a variable
/// of the rule).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleInstance {
    /// The rule.
    pub rule: RuleId,
    /// The e-nodes the left side matched, in pre-order.
    pub matched: Vec<Node<Id>>,
    /// The e-node of the right side.
    pub built: Option<Node<Id>>,
}

impl RuleInstance {
    /// The instance with its e-nodes canonical.
    pub fn canonicalized(&self, lookup: &dyn ClassLookup) -> Self {
        Self {
            rule: self.rule,
            matched: self
                .matched
                .iter()
                .map(|node| lookup.canonicalize(*node))
                .collect(),
            built: self.built.map(|node| lookup.canonicalize(node)),
        }
    }
}

/// Why an instance is not an instance of its rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Invalid {
    /// An e-node of the instance is not in the graph of the checker.
    UnknownNode,
    /// The e-nodes of the left side do not have the shape of the rule.
    Shape,
    /// A class that the rule needs to hold a constant does not.
    Constant,
    /// The counts of the instance do not satisfy a condition of the rule.
    Guard,
    /// The divisor of the rule is not a constant other than 0 and -1, so the
    /// left side can raise.
    Divisor,
    /// The e-node of the right side is not the one the rule builds.
    Built,
    /// The two sides of the instance are not in one class.
    NotEqual,
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Self::UnknownNode => "an e-node of the instance is not in the graph",
            Self::Shape => "the left side does not have the shape of the rule",
            Self::Constant => "a class the rule needs as a constant is not one",
            Self::Guard => "a count of the instance is outside the condition of the rule",
            Self::Divisor => "the divisor is not a constant other than 0 and -1",
            Self::Built => "the right side is not the one the rule builds",
            Self::NotEqual => "the two sides are not in one class",
        };
        f.write_str(text)
    }
}

fn destructure(
    pat: &Pat,
    class: Id,
    matched: &[Node<Id>],
    pos: &mut usize,
    vars: &mut [Option<Id>],
    counts: &mut [Option<u32>],
    lookup: &dyn ClassLookup,
) -> Result<(), Invalid> {
    match pat {
        Pat::Var(index) => {
            let slot = vars.get_mut(usize::from(*index)).ok_or(Invalid::Shape)?;
            match *slot {
                Some(held) if held != class => Err(Invalid::Shape),
                _ => {
                    *slot = Some(class);
                    Ok(())
                }
            }
        }
        Pat::ConstInt(value) => {
            if lookup.constant_of(class) == Some(Value::Int(*value)) {
                Ok(())
            } else {
                Err(Invalid::Constant)
            }
        }
        Pat::ConstBool(value) => {
            if lookup.constant_of(class) == Some(Value::Bool(*value)) {
                Ok(())
            } else {
                Err(Invalid::Constant)
            }
        }
        Pat::ConstFloat(value) => {
            if lookup.constant_of(class) == Some(Value::Float(*value)) {
                Ok(())
            } else {
                Err(Invalid::Constant)
            }
        }
        Pat::ConstPow2(count_pat) => {
            let value = match lookup.constant_of(class) {
                Some(Value::Int(value)) => value,
                _ => return Err(Invalid::Constant),
            };
            match exponent_of_pow2(value) {
                Some(count) if match_count(count_pat, count, counts) => Ok(()),
                _ => Err(Invalid::Constant),
            }
        }
        Pat::ConstLowBits(count_pat) => {
            let value = match lookup.constant_of(class) {
                Some(Value::Int(value)) => value,
                _ => return Err(Invalid::Constant),
            };
            match exponent_of_low_bits(value) {
                Some(count) if match_count(count_pat, count, counts) => Ok(()),
                _ => Err(Invalid::Constant),
            }
        }
        Pat::Un(op, operand) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::Unary {
                op: found,
                operand: arg,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *op || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(operand, arg, matched, pos, vars, counts, lookup)
        }
        Pat::Shift(op, operand, count_pat) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::Shift {
                op: found,
                operand: arg,
                count,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *op || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            if !match_count(count_pat, count, counts) {
                return Err(Invalid::Shape);
            }
            destructure(operand, arg, matched, pos, vars, counts, lookup)
        }
        Pat::Bin(op, lhs, rhs) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::Binary {
                op: found,
                lhs: left,
                rhs: right,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *op || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(lhs, left, matched, pos, vars, counts, lookup)?;
            destructure(rhs, right, matched, pos, vars, counts, lookup)
        }
        Pat::Pow(base, exponent) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::IPow {
                base: arg,
                exponent: found,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *exponent || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(base, arg, matched, pos, vars, counts, lookup)
        }
    }
}

fn validate_fold(instance: &RuleInstance, lookup: &dyn ClassLookup) -> Result<(), Invalid> {
    let [node] = instance.matched.as_slice() else {
        return Err(Invalid::Shape);
    };
    let node = lookup.canonicalize(*node);
    let built = instance.built.map(|node| lookup.canonicalize(node));
    let class = lookup.class_of(&node).ok_or(Invalid::UnknownNode)?;
    let value = fold(node, lookup).ok_or(Invalid::Constant)?;
    let expected = node_of_value(value);
    if built != Some(expected) {
        return Err(Invalid::Built);
    }
    if lookup.class_of(&expected) != Some(class) {
        return Err(Invalid::NotEqual);
    }
    Ok(())
}

/// Checks an instance of I13: one instruction of the graph, which the
/// hash-consing built once for two instructions of the input, and which is
/// the right side of the instance. The equality of the two instructions of
/// the input is established by [`EGraph::from_region`], which the checker
/// runs again on the input; the instance names the e-node it built.
fn validate_common_subexpression(
    instance: &RuleInstance,
    lookup: &dyn ClassLookup,
) -> Result<(), Invalid> {
    let [node] = instance.matched.as_slice() else {
        return Err(Invalid::Shape);
    };
    let node = lookup.canonicalize(*node);
    let built = instance.built.map(|node| lookup.canonicalize(node));
    if matches!(
        node,
        Node::ConstInt(_) | Node::ConstBool(_) | Node::ConstFloat(_) | Node::Input(_)
    ) || built != Some(node)
    {
        return Err(Invalid::Built);
    }
    lookup
        .class_of(&node)
        .map(|_| ())
        .ok_or(Invalid::UnknownNode)
}

/// Checks an instance of I12 beyond the shape of the rule: the divisor is a
/// constant other than 0 and -1, so the two divisions of the left side never
/// raise and the identity holds (AR-4, AR-5).
fn validate_divisor(vars: &[Id], lookup: &dyn ClassLookup) -> Result<(), Invalid> {
    match lookup.constant_of(vars[1]) {
        Some(Value::Int(divisor)) if divisor != 0 && divisor != -1 => Ok(()),
        _ => Err(Invalid::Divisor),
    }
}

/// Checks that an instance is an instance of its rule: the e-nodes of its
/// left side have the shape of the left pattern and are tied together as the
/// pattern ties them, the classes the pattern needs as constants hold them,
/// the counts of its shifts satisfy the conditions of the rule, and its
/// right side is the e-node the right pattern builds on the same variables
/// and counts, in the same class as the left side.
pub fn validate(instance: &RuleInstance, lookup: &dyn ClassLookup) -> Result<(), Invalid> {
    if instance.rule == RuleId::ConstantFold {
        return validate_fold(instance, lookup);
    }
    if instance.rule == RuleId::CommonSubexpression {
        return validate_common_subexpression(instance, lookup);
    }
    let rule = table()
        .iter()
        .find(|rule| rule.id == instance.rule)
        .ok_or(Invalid::Shape)?;
    let matched: Vec<Node<Id>> = instance
        .matched
        .iter()
        .map(|node| lookup.canonicalize(*node))
        .collect();
    let built = instance.built.map(|node| lookup.canonicalize(node));
    let first = *matched.first().ok_or(Invalid::Shape)?;
    let root = lookup.class_of(&first).ok_or(Invalid::UnknownNode)?;
    let mut vars = vec![None; var_count(&rule.left)];
    let mut counts = vec![None; rule_count_vars(rule)];
    let mut pos = 0;
    destructure(
        &rule.left,
        root,
        &matched,
        &mut pos,
        &mut vars,
        &mut counts,
        lookup,
    )?;
    if pos != matched.len() {
        return Err(Invalid::Shape);
    }
    if !rule.guards.iter().all(|guard| guard.holds(&counts)) {
        return Err(Invalid::Guard);
    }
    let vars: Vec<Id> = vars
        .into_iter()
        .collect::<Option<Vec<Id>>>()
        .ok_or(Invalid::Shape)?;
    let counts: Vec<u32> = counts
        .into_iter()
        .collect::<Option<Vec<u32>>>()
        .ok_or(Invalid::Shape)?;
    if instance.rule == RuleId::DivModIdentity {
        validate_divisor(&vars, lookup)?;
    }
    let mut mk = |node: Node<Id>| lookup.class_of(&node).ok_or(Invalid::UnknownNode);
    let (expected_root, expected_built) = realize(&rule.right, &vars, &counts, &mut mk)?;
    if built != expected_built || expected_root != root {
        return Err(Invalid::Built);
    }
    if let Some(node) = built
        && lookup.class_of(&node) != Some(root)
    {
        return Err(Invalid::NotEqual);
    }
    Ok(())
}

/// Why a round stopped before its end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Abort {
    /// The graph holds more e-nodes than the limit.
    Nodes,
    /// The accounting of the graph exceeds the limit of memory.
    Memory,
    /// The time limit passed.
    Time,
}

fn check_time(deadline: Option<Instant>) -> Result<(), Abort> {
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Err(Abort::Time);
    }
    Ok(())
}

fn check_size(graph: &EGraph, limits: &Limits, stats: &mut Statistics) -> Result<(), Abort> {
    if graph.len() > limits.max_nodes {
        return Err(Abort::Nodes);
    }
    let bytes = graph.accounted_bytes();
    if bytes > stats.peak_bytes {
        stats.peak_bytes = bytes;
    }
    if bytes > limits.max_memory_bytes {
        return Err(Abort::Memory);
    }
    Ok(())
}

fn fold_constants(
    graph: &mut EGraph,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<(), Abort> {
    for node_id in 0..graph.len() {
        let node = graph.canonical_node(node_id);
        let Some(value) = fold(node, graph) else {
            continue;
        };
        check_time(deadline)?;
        let constant = node_of_value(value);
        let (constant_id, is_new) = graph.add(constant);
        if is_new {
            stats.nodes_added += 1;
            check_size(graph, limits, stats)?;
        }
        let class = graph.class_of_node(node_id);
        if graph.union(class, graph.class_of_node(constant_id)) {
            stats.applications += 1;
            witness.push(RuleInstance {
                rule: RuleId::ConstantFold,
                matched: vec![node],
                built: Some(constant),
            });
        }
    }
    graph.rebuild();
    Ok(())
}

fn apply_rule(
    graph: &mut EGraph,
    rule: &Rule,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<(), Abort> {
    let mut class = 0;
    while class < graph.class_slots() {
        if !graph.is_canonical(class) || graph.class_ty(class) != rule.ty {
            class += 1;
            continue;
        }
        for found in matches(graph, &rule.left, class) {
            check_time(deadline)?;
            if !found.is_complete() {
                class += 1;
                continue;
            }
            let vars: Vec<Id> = found.vars.iter().flatten().copied().collect();
            let counts: Vec<u32> = found.counts.iter().flatten().copied().collect();
            if !rule.guards.iter().all(|guard| guard.holds(&found.counts)) {
                class += 1;
                continue;
            }
            let mut mk = |node: Node<Id>| -> Result<Id, Abort> {
                let (node_id, is_new) = graph.add(node);
                if is_new {
                    stats.nodes_added += 1;
                    check_size(graph, limits, stats)?;
                }
                Ok(graph.class_of_node(node_id))
            };
            let (root, built) = realize(&rule.right, &vars, &counts, &mut mk)?;
            if graph.union(class, root) {
                stats.applications += 1;
                witness.push(RuleInstance {
                    rule: rule.id,
                    matched: found.nodes.clone(),
                    built,
                });
            }
        }
        class += 1;
    }
    graph.rebuild();
    Ok(())
}

/// Runs one round: the constant folding, then every rule of the table in the
/// order of the table, each followed by a rebuild. Returns whether the round
/// changed the graph. A limit that is reached ends the round with the error;
/// the caller then keeps the graph of the last complete round.
pub fn run_round(
    graph: &mut EGraph,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<bool, Abort> {
    let nodes_before = graph.len();
    let applications_before = stats.applications;
    fold_constants(graph, limits, deadline, stats, witness)?;
    for rule in table() {
        apply_rule(graph, rule, limits, deadline, stats, witness)?;
    }
    Ok(graph.len() != nodes_before || stats.applications != applications_before)
}
