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
//! AR-11).
//!
//! The instructions that can raise (`ishl`, `ishr`, `ifloor_div`, `imod`, the
//! float divisions), the float instructions and every instruction that touches
//! a slot, a box or a service are outside the subset.

use std::fmt;

/// The type of a value of the subset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    /// `int`: the 64-bit two's complement integer.
    Int,
    /// `bool`.
    Bool,
}

impl Ty {
    /// The canonical spelling of the type (`TYPED_IR.md`, section 3).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Bool => "bool",
        }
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
}

impl Value {
    /// The type of the value.
    pub const fn ty(self) -> Ty {
        match self {
            Self::Int(_) => Ty::Int,
            Self::Bool(_) => Ty::Bool,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(v) => write!(f, "const.int {v}"),
            Self::Bool(v) => write!(f, "const.bool {v}"),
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
}

impl UnOp {
    /// The name of the instruction in the textual form of the Typed IR.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::INeg => "ineg",
            Self::BNot => "bnot",
            Self::B2I => "b2i",
            Self::Truthy => "truthy",
        }
    }

    /// The type of the result for an operand of type `operand`; `None` when
    /// the row of the opcode does not take that kind (rule R5).
    pub const fn result_ty(self, operand: Ty) -> Option<Ty> {
        match (self, operand) {
            (Self::INeg | Self::BNot, Ty::Int) => Some(Ty::Int),
            (Self::B2I, Ty::Bool) => Some(Ty::Int),
            (Self::Truthy, Ty::Int) => Some(Ty::Bool),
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
            _ => None,
        }
    }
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
        }
    }

    /// The type of the result for operands of the given types; `None` when
    /// the row of the opcode does not take these kinds (rule R5).
    pub const fn result_ty(self, lhs: Ty, rhs: Ty) -> Option<Ty> {
        match (self, lhs, rhs) {
            (Self::IAdd | Self::ISub | Self::IMul, Ty::Int, Ty::Int) => Some(Ty::Int),
            (Self::BAnd | Self::BOr | Self::BXor, Ty::Int, Ty::Int) => Some(Ty::Int),
            (Self::BAnd | Self::BOr | Self::BXor, Ty::Bool, Ty::Bool) => Some(Ty::Bool),
            (Self::BEq | Self::BNe, Ty::Bool, Ty::Bool) => Some(Ty::Bool),
            (
                Self::IEq | Self::INe | Self::ILt | Self::ILe | Self::IGt | Self::IGe,
                Ty::Int,
                Ty::Int,
            ) => Some(Ty::Bool),
            _ => None,
        }
    }

    /// The value of the instruction on two operands, or `None` when the kinds
    /// of the operands do not fit the row of the opcode.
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
            _ => None,
        }
    }

    /// The operands of the node, from left to right.
    pub const fn children(self) -> [Option<Id>; 2] {
        match self {
            Self::Unary { operand, .. } | Self::IPow { base: operand, .. } => [Some(operand), None],
            Self::Binary { lhs, rhs, .. } => [Some(lhs), Some(rhs)],
            _ => [None, None],
        }
    }

    /// The node with each operand replaced by the result of `f`.
    pub fn map<To>(self, mut f: impl FnMut(Id) -> To) -> Node<To> {
        match self {
            Self::ConstInt(v) => Node::ConstInt(v),
            Self::ConstBool(v) => Node::ConstBool(v),
            Self::Input(i) => Node::Input(i),
            Self::Unary { op, operand } => Node::Unary {
                op,
                operand: f(operand),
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
            Self::Input(i) => Node::Input(i),
            Self::Unary { op, operand } => Node::Unary {
                op,
                operand: f(operand)?,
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
            Self::Input(_) => "input",
            Self::Unary { op, .. } => op.as_str(),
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
            Self::Input(i) => input_ty(i),
            Self::Unary { op, operand } => op.result_ty(ty_of(operand)?),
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
            Self::Input(i) => Some(input_value(i)),
            Self::Unary { op, operand } => op.eval(value_of(operand)),
            Self::Binary { op, lhs, rhs } => op.eval(value_of(lhs), value_of(rhs)),
            Self::IPow { base, exponent } => match value_of(base) {
                Value::Int(a) => Some(Value::Int(wrapping_pow(a, exponent))),
                Value::Bool(_) => None,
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
