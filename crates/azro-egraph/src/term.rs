//! The bounded subset of the Azro Typed IR: the typed integer and boolean
//! instructions that never raise and touch no state (section 6 of the research
//! of AZ-0052, `RESEARCH/advanced-optimization/01-equality-saturation.md`).
//!
//! The crate has no dependency, so it names the instructions of `azro-ir`
//! (`const.int`, `iadd`, `ineg`, `band`, `ieq`, ...) in its own node type and
//! evaluates them with the exact semantics of Azro: the integers are the
//! 64-bit two's complement integers, and `+`, `-`, `*`, unary `-` and `**`
//! wrap modulo 2^64 (AR-1, AR-2, AR-6); the comparisons use the mathematical
//! order (CMP-1); `band`, `bor` and `bxor` take two ints or two bools (T10,
//! AR-11); the floats are the binary64 of IEEE 754, compared by their bits
//! (AR-8, CMP-1, CMP-3, CMP-7); `//` floors and `%` is the remainder of the
//! floor division, with the sign of the divisor (AR-4, AR-5).
//!
//! # The forms that never raise
//!
//! An instruction that can raise is in the subset only in the form that
//! never raises on any input, and [`Region::check`] refuses every other form
//! (the second version of the research of AZ-0052, section 6):
//!
//! * `ishl` and `ishr` keep their count in the node, as `ipow` keeps its
//!   exponent, and the count is at most 63 (`TYPED_IR.md` 4.5: a count
//!   outside 0 to 63 is the error). A shift whose count is a value is outside
//!   the subset.
//! * `ifloor_div` and `imod` take a divisor that is a `const.int` other than
//!   0 and -1 (AR-4, AR-5: a zero divisor and the smallest int by -1 raise).
//! * `fdiv` takes a divisor that is a `const.float` other than `0.0` and
//!   `-0.0` (AR-9).
//!
//! `itrue_div`, `ffloor_div`, `fmod`, `fpow` with a value exponent, and every
//! instruction that touches a slot, a box or a service are outside the subset.

use std::fmt;

/// The type of a value of the subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    /// `int`: the 64-bit two's complement integer.
    Int,
    /// `bool`.
    Bool,
    /// `float`: the binary64 of IEEE 754 (AR-8).
    Float,
}

impl Ty {
    /// The canonical spelling of the type (`TYPED_IR.md`, section 3).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Bool => "bool",
            Self::Float => "float",
        }
    }
}

/// A binary64 float by its bits. Two floats are one value when their bits are
/// equal: `0.0` and `-0.0` differ, and a NaN equals only the NaN of the same
/// bits. No rule of the crate makes two different constants one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Float(u64);

impl Float {
    /// The bits of the value.
    pub const fn of(value: f64) -> Self {
        Self(value.to_bits())
    }

    /// The bits of the float, as the identity of the value compares them.
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// The value.
    pub const fn get(self) -> f64 {
        f64::from_bits(self.0)
    }

    /// Whether the bits are those of a NaN.
    pub const fn is_nan(self) -> bool {
        self.0 & 0x7FFF_FFFF_FFFF_FFFF > 0x7FF0_0000_0000_0000
    }

    /// Whether the divisor raises the error of AR-9: `0.0` or `-0.0`. A NaN
    /// is not zero.
    pub const fn is_zero_divisor(self) -> bool {
        self.0 & 0x7FFF_FFFF_FFFF_FFFF == 0
    }
}

impl fmt::Display for Float {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A value of the subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Value {
    /// An `int`.
    Int(i64),
    /// A `bool`.
    Bool(bool),
    /// A `float`, by its bits.
    Float(Float),
}

impl Value {
    /// The type of the value.
    pub const fn ty(self) -> Ty {
        match self {
            Self::Int(_) => Ty::Int,
            Self::Bool(_) => Ty::Bool,
            Self::Float(_) => Ty::Float,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(v) => write!(f, "const.int {v}"),
            Self::Bool(v) => write!(f, "const.bool {v}"),
            Self::Float(v) => write!(f, "const.float {v}"),
        }
    }
}

/// The opcodes with one operand: the unary operations of 4.5 and 4.6 of
/// `TYPED_IR.md` that are in the subset, and the row `truthy` of 4.4 on an
/// `int`. The names are those of `azro_ir::UnaryOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnOp {
    /// `ineg`: unary `-` on an `int`, wrapping (AR-2).
    INeg,
    /// `bnot`: `~` on an `int`.
    BNot,
    /// `b2i`: a `bool` converted to an `int`, `1` or `0`.
    B2I,
    /// `truthy` of an `int`, to a `bool`.
    Truthy,
    /// `fneg`: unary `-` on a `float`; the sign bit changes and no other bit
    /// (T9, AR-8).
    FNeg,
}

impl UnOp {
    /// The name of the instruction in the textual form of the Typed IR.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::INeg => "ineg",
            Self::BNot => "bnot",
            Self::B2I => "b2i",
            Self::Truthy => "truthy",
            Self::FNeg => "fneg",
        }
    }

    /// The type of the result for an operand of type `operand`; `None` when
    /// the row of the opcode does not take that kind (rule R5).
    pub const fn result_ty(self, operand: Ty) -> Option<Ty> {
        match (self, operand) {
            (Self::INeg | Self::BNot, Ty::Int) => Some(Ty::Int),
            (Self::B2I, Ty::Bool) => Some(Ty::Int),
            (Self::Truthy, Ty::Int) => Some(Ty::Bool),
            (Self::FNeg, Ty::Float) => Some(Ty::Float),
            _ => None,
        }
    }

    /// The value of the instruction on one operand, or `None` when the kind
    /// of the operand does not fit the row of the opcode.
    pub const fn eval(self, operand: Value) -> Option<Value> {
        match (self, operand) {
            (Self::INeg, Value::Int(a)) => Some(Value::Int(a.wrapping_neg())),
            (Self::BNot, Value::Int(a)) => Some(Value::Int(!a)),
            (Self::B2I, Value::Bool(a)) => Some(Value::Int(if a { 1 } else { 0 })),
            (Self::Truthy, Value::Int(a)) => Some(Value::Bool(a != 0)),
            (Self::FNeg, Value::Float(a)) => Some(Value::Float(Float(a.0 ^ 0x8000_0000_0000_0000))),
            _ => None,
        }
    }
}

/// The opcodes of the shifts: `ishl` and `ishr` of `TYPED_IR.md` 4.5. The
/// count is a constant of at most 63 kept in the node, so the instruction
/// never raises; `>>` is an arithmetic shift.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShiftOp {
    /// `ishl`.
    Left,
    /// `ishr`.
    Right,
}

impl ShiftOp {
    /// The name of the instruction in the textual form of the Typed IR.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Left => "ishl",
            Self::Right => "ishr",
        }
    }

    /// The value of the shift on an `int`, for a count of at most 63.
    pub const fn eval(self, operand: i64, count: u32) -> Option<Value> {
        if count > 63 {
            return None;
        }
        Some(Value::Int(match self {
            Self::Left => operand.wrapping_shl(count),
            Self::Right => operand >> count,
        }))
    }
}

/// The floor division of AR-4: the quotient rounds toward negative infinity.
/// `None` when the division raises: a zero divisor, or the smallest int by
/// -1.
pub const fn floor_div(a: i64, b: i64) -> Option<i64> {
    if b == 0 || (a == i64::MIN && b == -1) {
        return None;
    }
    let quotient = a / b;
    let remainder = a % b;
    Some(if remainder != 0 && ((remainder < 0) != (b < 0)) {
        quotient - 1
    } else {
        quotient
    })
}

/// The remainder of the floor division (AR-5): it takes the sign of the
/// divisor. `None` on the inputs where [`floor_div`] raises.
pub const fn floor_rem(a: i64, b: i64) -> Option<i64> {
    if b == 0 || (a == i64::MIN && b == -1) {
        return None;
    }
    let remainder = a % b;
    Some(if remainder != 0 && ((remainder < 0) != (b < 0)) {
        remainder + b
    } else {
        remainder
    })
}

/// The opcodes with two operands: the rows of 4.5, 4.6 and 4.8 of
/// `TYPED_IR.md` that are in the subset. The names are those of
/// `azro_ir::BinaryOp`; `BAnd`, `BOr` and `BXor` are the row on two ints and
/// the row on two bools, as in the Typed IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinOp {
    /// `iadd`, wrapping (AR-1).
    IAdd,
    /// `isub`, wrapping (AR-1).
    ISub,
    /// `imul`, wrapping (AR-1).
    IMul,
    /// `band`: `&` on two ints, or `and` on two bools.
    BAnd,
    /// `bor`: `|` on two ints, or `or` on two bools.
    BOr,
    /// `bxor`: `^` on two ints, or `xor` on two bools.
    BXor,
    /// `beq`: `==` on two bools.
    BEq,
    /// `bne`: `!=` on two bools.
    BNe,
    /// `ieq`: `==` on two ints (CMP-3).
    IEq,
    /// `ine`: `!=` on two ints (CMP-3).
    INe,
    /// `ilt`: `<` on two ints (CMP-1).
    ILt,
    /// `ile`: `<=` on two ints.
    ILe,
    /// `igt`: `>` on two ints.
    IGt,
    /// `ige`: `>=` on two ints.
    IGe,
    /// `ifloor_div`: `//` on two ints, flooring (AR-4). In the subset only
    /// with a constant divisor other than 0 and -1.
    IFloorDiv,
    /// `imod`: `%` on two ints, the remainder of the floor division (AR-5).
    /// In the subset only with a constant divisor other than 0 and -1.
    IMod,
    /// `fadd`: `+` on two floats, IEEE 754 (AR-8).
    FAdd,
    /// `fsub`: `-` on two floats.
    FSub,
    /// `fmul`: `*` on two floats.
    FMul,
    /// `fdiv`: `/` on two floats (AR-9). In the subset only with a constant
    /// divisor other than `0.0` and `-0.0`.
    FDiv,
    /// `feq`: `==` on two floats; false for a NaN (CMP-3).
    FEq,
    /// `fne`: `!=` on two floats; true for a NaN (CMP-3).
    FNe,
    /// `flt`: `<` on two floats (CMP-1).
    FLt,
    /// `fle`: `<=` on two floats.
    FLe,
    /// `fgt`: `>` on two floats.
    FGt,
    /// `fge`: `>=` on two floats.
    FGe,
}

impl BinOp {
    /// The name of the instruction in the textual form of the Typed IR.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::IAdd => "iadd",
            Self::ISub => "isub",
            Self::IMul => "imul",
            Self::BAnd => "band",
            Self::BOr => "bor",
            Self::BXor => "bxor",
            Self::BEq => "beq",
            Self::BNe => "bne",
            Self::IEq => "ieq",
            Self::INe => "ine",
            Self::ILt => "ilt",
            Self::ILe => "ile",
            Self::IGt => "igt",
            Self::IGe => "ige",
            Self::IFloorDiv => "ifloor_div",
            Self::IMod => "imod",
            Self::FAdd => "fadd",
            Self::FSub => "fsub",
            Self::FMul => "fmul",
            Self::FDiv => "fdiv",
            Self::FEq => "feq",
            Self::FNe => "fne",
            Self::FLt => "flt",
            Self::FLe => "fle",
            Self::FGt => "fgt",
            Self::FGe => "fge",
        }
    }

    /// The type of the result for operands of the given types; `None` when
    /// the row of the opcode does not take these kinds (rule R5).
    pub const fn result_ty(self, lhs: Ty, rhs: Ty) -> Option<Ty> {
        match (self, lhs, rhs) {
            (
                Self::IAdd | Self::ISub | Self::IMul | Self::IFloorDiv | Self::IMod,
                Ty::Int,
                Ty::Int,
            ) => Some(Ty::Int),
            (Self::BAnd | Self::BOr | Self::BXor, Ty::Int, Ty::Int) => Some(Ty::Int),
            (Self::BAnd | Self::BOr | Self::BXor, Ty::Bool, Ty::Bool) => Some(Ty::Bool),
            (Self::BEq | Self::BNe, Ty::Bool, Ty::Bool) => Some(Ty::Bool),
            (
                Self::IEq | Self::INe | Self::ILt | Self::ILe | Self::IGt | Self::IGe,
                Ty::Int,
                Ty::Int,
            ) => Some(Ty::Bool),
            (Self::FAdd | Self::FSub | Self::FMul | Self::FDiv, Ty::Float, Ty::Float) => {
                Some(Ty::Float)
            }
            (
                Self::FEq | Self::FNe | Self::FLt | Self::FLe | Self::FGt | Self::FGe,
                Ty::Float,
                Ty::Float,
            ) => Some(Ty::Bool),
            _ => None,
        }
    }

    /// The value of the instruction on two operands, or `None` when the kinds
    /// of the operands do not fit the row of the opcode or the instruction
    /// raises on them.
    pub const fn eval(self, lhs: Value, rhs: Value) -> Option<Value> {
        match (self, lhs, rhs) {
            (Self::IAdd, Value::Int(a), Value::Int(b)) => Some(Value::Int(a.wrapping_add(b))),
            (Self::ISub, Value::Int(a), Value::Int(b)) => Some(Value::Int(a.wrapping_sub(b))),
            (Self::IMul, Value::Int(a), Value::Int(b)) => Some(Value::Int(a.wrapping_mul(b))),
            (Self::BAnd, Value::Int(a), Value::Int(b)) => Some(Value::Int(a & b)),
            (Self::BOr, Value::Int(a), Value::Int(b)) => Some(Value::Int(a | b)),
            (Self::BXor, Value::Int(a), Value::Int(b)) => Some(Value::Int(a ^ b)),
            (Self::BAnd, Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a & b)),
            (Self::BOr, Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a | b)),
            (Self::BXor, Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a ^ b)),
            (Self::BEq, Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a == b)),
            (Self::BNe, Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a != b)),
            (Self::IEq, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a == b)),
            (Self::INe, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a != b)),
            (Self::ILt, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a < b)),
            (Self::ILe, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a <= b)),
            (Self::IGt, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a > b)),
            (Self::IGe, Value::Int(a), Value::Int(b)) => Some(Value::Bool(a >= b)),
            (Self::IFloorDiv, Value::Int(a), Value::Int(b)) => match floor_div(a, b) {
                Some(q) => Some(Value::Int(q)),
                None => None,
            },
            (Self::IMod, Value::Int(a), Value::Int(b)) => match floor_rem(a, b) {
                Some(r) => Some(Value::Int(r)),
                None => None,
            },
            (Self::FAdd, Value::Float(a), Value::Float(b)) => {
                Some(Value::Float(Float::of(a.get() + b.get())))
            }
            (Self::FSub, Value::Float(a), Value::Float(b)) => {
                Some(Value::Float(Float::of(a.get() - b.get())))
            }
            (Self::FMul, Value::Float(a), Value::Float(b)) => {
                Some(Value::Float(Float::of(a.get() * b.get())))
            }
            (Self::FDiv, Value::Float(a), Value::Float(b)) => {
                if b.is_zero_divisor() {
                    None
                } else {
                    Some(Value::Float(Float::of(a.get() / b.get())))
                }
            }
            (Self::FEq, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() == b.get())),
            (Self::FNe, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() != b.get())),
            (Self::FLt, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() < b.get())),
            (Self::FLe, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() <= b.get())),
            (Self::FGt, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() > b.get())),
            (Self::FGe, Value::Float(a), Value::Float(b)) => Some(Value::Bool(a.get() >= b.get())),
            _ => None,
        }
    }
}

/// The wrapping power of AR-6: a square-and-multiply over the bits of the
/// exponent, every multiplication wrapping modulo 2^64. `2 ** 64` is `0` and
/// `0 ** 0` is `1`.
pub const fn wrapping_pow(mut base: i64, mut exponent: u64) -> i64 {
    let mut result: i64 = 1;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(base);
        }
        base = base.wrapping_mul(base);
        exponent >>= 1;
    }
    result
}

/// One instruction of the subset, over the identifiers `Id` of its operands.
/// The shape is the one of `azro_ir::Op`: the operands of an instruction are
/// its children. A node with `usize` operands is an instruction of a
/// [`Region`]; a node with [`crate::egraph::Id`] operands is an e-node.
///
/// `ipow %a, %b -> int` keeps its exponent in the node: the invariant V10 of
/// the Typed IR requires a `const.int` of at least 0, which the type `u64`
/// enforces.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Node<Id> {
    /// `const.int N` (4.1).
    ConstInt(i64),
    /// `const.bool true` or `false` (4.1).
    ConstBool(bool),
    /// `const.float` (4.1), by its bits.
    ConstFloat(Float),
    /// A value defined before the region: a block parameter or a value
    /// defined earlier in the same block. Its type is the one the region
    /// gives to its index.
    Input(u32),
    /// A unary operation of the subset.
    Unary {
        /// The opcode.
        op: UnOp,
        /// The operand.
        operand: Id,
    },
    /// A binary operation of the subset.
    Binary {
        /// The opcode.
        op: BinOp,
        /// The left operand.
        lhs: Id,
        /// The right operand.
        rhs: Id,
    },
    /// `ishl` or `ishr` (4.5) with the constant count in the node, as `ipow`
    /// keeps its exponent; the count is at most 63, which [`Region::check`]
    /// enforces, so the instruction never raises.
    Shift {
        /// The opcode.
        op: ShiftOp,
        /// The operand.
        operand: Id,
        /// The constant count, of at most 63.
        count: u32,
    },
    /// `ipow %a, const.int E -> int` (4.5), with `E` of at least 0 (V10).
    IPow {
        /// The base.
        base: Id,
        /// The constant exponent.
        exponent: u64,
    },
}

impl<Id: Copy> Node<Id> {
    /// The constant the node is, when it is one.
    pub const fn as_const(self) -> Option<Value> {
        match self {
            Self::ConstInt(v) => Some(Value::Int(v)),
            Self::ConstBool(v) => Some(Value::Bool(v)),
            Self::ConstFloat(v) => Some(Value::Float(v)),
            _ => None,
        }
    }

    /// The operands of the node, from left to right.
    pub const fn children(self) -> [Option<Id>; 2] {
        match self {
            Self::Unary { operand, .. }
            | Self::Shift { operand, .. }
            | Self::IPow { base: operand, .. } => [Some(operand), None],
            Self::Binary { lhs, rhs, .. } => [Some(lhs), Some(rhs)],
            _ => [None, None],
        }
    }

    /// The node with each operand replaced by the result of `f`.
    pub fn map<To>(self, mut f: impl FnMut(Id) -> To) -> Node<To> {
        match self {
            Self::ConstInt(v) => Node::ConstInt(v),
            Self::ConstBool(v) => Node::ConstBool(v),
            Self::ConstFloat(v) => Node::ConstFloat(v),
            Self::Input(i) => Node::Input(i),
            Self::Unary { op, operand } => Node::Unary {
                op,
                operand: f(operand),
            },
            Self::Shift { op, operand, count } => Node::Shift {
                op,
                operand: f(operand),
                count,
            },
            Self::Binary { op, lhs, rhs } => Node::Binary {
                op,
                lhs: f(lhs),
                rhs: f(rhs),
            },
            Self::IPow { base, exponent } => Node::IPow {
                base: f(base),
                exponent,
            },
        }
    }

    /// The node with each operand replaced by the result of `f`, or the
    /// first error of `f`.
    pub fn try_map<To, E>(self, mut f: impl FnMut(Id) -> Result<To, E>) -> Result<Node<To>, E> {
        Ok(match self {
            Self::ConstInt(v) => Node::ConstInt(v),
            Self::ConstBool(v) => Node::ConstBool(v),
            Self::ConstFloat(v) => Node::ConstFloat(v),
            Self::Input(i) => Node::Input(i),
            Self::Unary { op, operand } => Node::Unary {
                op,
                operand: f(operand)?,
            },
            Self::Shift { op, operand, count } => Node::Shift {
                op,
                operand: f(operand)?,
                count,
            },
            Self::Binary { op, lhs, rhs } => Node::Binary {
                op,
                lhs: f(lhs)?,
                rhs: f(rhs)?,
            },
            Self::IPow { base, exponent } => Node::IPow {
                base: f(base)?,
                exponent,
            },
        })
    }

    /// The name of the instruction in the textual form of the Typed IR.
    pub const fn op_name(&self) -> &'static str {
        match self {
            Self::ConstInt(_) => "const.int",
            Self::ConstBool(_) => "const.bool",
            Self::ConstFloat(_) => "const.float",
            Self::Input(_) => "input",
            Self::Unary { op, .. } => op.as_str(),
            Self::Shift { op, .. } => op.as_str(),
            Self::Binary { op, .. } => op.as_str(),
            Self::IPow { .. } => "ipow",
        }
    }

    /// The type of the result, given the types of the operands (`ty_of`)
    /// and of the inputs (`input_ty`); `None` when the kind of an operand
    /// does not fit the row of the instruction (rule R5) or is unknown.
    pub fn ty(
        self,
        ty_of: &impl Fn(Id) -> Option<Ty>,
        input_ty: &impl Fn(u32) -> Option<Ty>,
    ) -> Option<Ty> {
        match self {
            Self::ConstInt(_) => Some(Ty::Int),
            Self::ConstBool(_) => Some(Ty::Bool),
            Self::ConstFloat(_) => Some(Ty::Float),
            Self::Input(i) => input_ty(i),
            Self::Unary { op, operand } => op.result_ty(ty_of(operand)?),
            Self::Shift { operand, .. } => {
                if ty_of(operand)? == Ty::Int {
                    Some(Ty::Int)
                } else {
                    None
                }
            }
            Self::Binary { op, lhs, rhs } => op.result_ty(ty_of(lhs)?, ty_of(rhs)?),
            Self::IPow { base, .. } => {
                if ty_of(base)? == Ty::Int {
                    Some(Ty::Int)
                } else {
                    None
                }
            }
        }
    }

    /// The value of the instruction on the values of its operands; `None`
    /// when the kind of an operand does not fit the row of the instruction.
    pub fn eval(
        self,
        value_of: &impl Fn(Id) -> Value,
        input_value: &impl Fn(u32) -> Value,
    ) -> Option<Value> {
        match self {
            Self::ConstInt(v) => Some(Value::Int(v)),
            Self::ConstBool(v) => Some(Value::Bool(v)),
            Self::ConstFloat(v) => Some(Value::Float(v)),
            Self::Input(i) => Some(input_value(i)),
            Self::Unary { op, operand } => op.eval(value_of(operand)),
            Self::Shift { op, operand, count } => match value_of(operand) {
                Value::Int(a) => op.eval(a, count),
                Value::Bool(_) | Value::Float(_) => None,
            },
            Self::Binary { op, lhs, rhs } => op.eval(value_of(lhs), value_of(rhs)),
            Self::IPow { base, exponent } => match value_of(base) {
                Value::Int(a) => Some(Value::Int(wrapping_pow(a, exponent))),
                Value::Bool(_) | Value::Float(_) => None,
            },
        }
    }
}

/// The index of an instruction of a [`Region`]: an operand of an instruction
/// is the index of an instruction that precedes it.
pub type Instr = usize;

/// A region of one block: a list of instructions of the subset in textual
/// order, where every operand is a constant, an input defined before the
/// region or an instruction of the region that precedes its use (invariant
/// V1), and the roots: the instructions whose values are used after the
/// region. A rewrite keeps the value of every root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region {
    /// The types of the inputs of the region, by input index.
    pub inputs: Vec<Ty>,
    /// The instructions, in textual order.
    pub instrs: Vec<Node<Instr>>,
    /// The instructions whose value leaves the region, in the order the
    /// caller gave them.
    pub roots: Vec<Instr>,
}

/// Why a [`Region`] is not a region of the subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegionError {
    /// An operand of an instruction is not defined before it (V1).
    OperandAfterUse {
        /// The instruction.
        instr: Instr,
        /// The operand.
        operand: Instr,
    },
    /// An input of an instruction has no type in the region.
    UnknownInput {
        /// The instruction.
        instr: Instr,
        /// The input.
        input: u32,
    },
    /// The kind of an operand does not fit the row of the instruction (R5).
    KindMismatch {
        /// The instruction.
        instr: Instr,
    },
    /// A root is not an instruction of the region.
    BadRoot {
        /// The root.
        root: Instr,
    },
    /// The region has no root.
    NoRoot,
    /// A shift has a count above 63 (`TYPED_IR.md` 4.5): it raises.
    ShiftCount {
        /// The instruction.
        instr: Instr,
        /// The count.
        count: u32,
    },
    /// A division or a remainder takes a divisor that is not a constant other
    /// than zero (and -1 for an int): it can raise (AR-4, AR-5, AR-9).
    DivisorCanRaise {
        /// The instruction.
        instr: Instr,
    },
}

impl fmt::Display for RegionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OperandAfterUse { instr, operand } => {
                write!(
                    f,
                    "instruction {instr} uses {operand}, which is not defined before it"
                )
            }
            Self::UnknownInput { instr, input } => {
                write!(
                    f,
                    "instruction {instr} uses input {input}, which has no type"
                )
            }
            Self::KindMismatch { instr } => {
                write!(f, "an operand of instruction {instr} does not fit its row")
            }
            Self::BadRoot { root } => write!(f, "root {root} is not an instruction of the region"),
            Self::NoRoot => f.write_str("the region has no root"),
            Self::ShiftCount { instr, count } => {
                write!(
                    f,
                    "the shift of instruction {instr} has the count {count}, above 63"
                )
            }
            Self::DivisorCanRaise { instr } => write!(
                f,
                "the divisor of instruction {instr} is not a constant other than zero, so it can raise"
            ),
        }
    }
}

impl std::error::Error for RegionError {}

impl Region {
    /// Checks that the region is a region of the subset: every operand is
    /// defined before its use, every input has a type and every instruction
    /// is well typed. A region outside the subset is not rewritten.
    pub fn check(&self) -> Result<(), RegionError> {
        if self.roots.is_empty() {
            return Err(RegionError::NoRoot);
        }
        let mut tys: Vec<Ty> = Vec::with_capacity(self.instrs.len());
        for (instr, node) in self.instrs.iter().enumerate() {
            for operand in node.children().into_iter().flatten() {
                if operand >= instr {
                    return Err(RegionError::OperandAfterUse { instr, operand });
                }
            }
            let input_ty = |input: u32| self.inputs.get(input as usize).copied();
            if let Node::Input(input) = *node
                && input_ty(input).is_none()
            {
                return Err(RegionError::UnknownInput { instr, input });
            }
            // The forms that never raise: a count of at most 63 and a constant
            // divisor other than zero.
            if let Node::Shift { count, .. } = *node
                && count > 63
            {
                return Err(RegionError::ShiftCount { instr, count });
            }
            if let Node::Binary { op, rhs, .. } = *node {
                let divisor = self.instrs[rhs];
                let never_raises = match op {
                    BinOp::IFloorDiv | BinOp::IMod => {
                        matches!(divisor, Node::ConstInt(c) if c != 0 && c != -1)
                    }
                    BinOp::FDiv => {
                        matches!(divisor, Node::ConstFloat(f) if !f.is_zero_divisor())
                    }
                    _ => true,
                };
                if !never_raises {
                    return Err(RegionError::DivisorCanRaise { instr });
                }
            }
            let ty = node
                .ty(&|operand| tys.get(operand).copied(), &input_ty)
                .ok_or(RegionError::KindMismatch { instr })?;
            tys.push(ty);
        }
        for root in &self.roots {
            if *root >= self.instrs.len() {
                return Err(RegionError::BadRoot { root: *root });
            }
        }
        Ok(())
    }

    /// The values of the instructions of the region on the given inputs, in
    /// textual order; `None` when an input is missing or has the wrong type.
    pub fn eval(&self, inputs: &[Value]) -> Option<Vec<Value>> {
        if inputs.len() != self.inputs.len()
            || inputs
                .iter()
                .zip(&self.inputs)
                .any(|(value, ty)| value.ty() != *ty)
        {
            return None;
        }
        let mut values: Vec<Value> = Vec::with_capacity(self.instrs.len());
        for node in &self.instrs {
            let value = node.eval(&|operand| values[operand], &|input| inputs[input as usize])?;
            values.push(value);
        }
        Some(values)
    }

    /// The values of the roots of the region on the given inputs.
    pub fn eval_roots(&self, inputs: &[Value]) -> Option<Vec<Value>> {
        let values = self.eval(inputs)?;
        Some(self.roots.iter().map(|&root| values[root]).collect())
    }
}
