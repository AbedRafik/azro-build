//! The tables of the model, restated from the rules and not from the
//! verifier: the compatibility of T3, the result type of every row, the rows
//! that raise, the operands every operation reads, and the kind of a box.

use azro_ir::{
    BLOCK_ALIGN, BinaryOp, Kind, Label, Op, OperatorCode, Terminator, Type, UnaryOp, ValueId,
};

// ---- The tables, restated -------------------------------------------------

/// Whether `s` is compatible with `t` (T3): the same type, `t` `dynamic`, a
/// union of `s` whose members are all compatible with `t`, or a union of `t`
/// with a member compatible with `s`.
#[must_use]
pub fn compatible(s: &Type, t: &Type) -> bool {
    if s == t || matches!(t, Type::Dynamic) {
        return true;
    }
    match (s, t) {
        (Type::Union(members), _) => members.iter().all(|member| compatible(member, t)),
        (_, Type::Union(members)) => members.iter().any(|member| compatible(s, member)),
        _ => false,
    }
}

/// A box: a union, `dynamic`, or a function value.
#[must_use]
pub fn is_box(ty: &Type) -> bool {
    matches!(ty, Type::Union(_) | Type::Dynamic | Type::Function)
}

/// A scalar a `box` or a `truthy` takes: `int`, `float`, `bool`, `str` or
/// `none`.
#[must_use]
pub fn is_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Int | Type::Float | Type::Bool | Type::Str | Type::None
    )
}

/// The rank of a type in the table of T1: the order of the members of a
/// union; `None` for a union, `dynamic` and the explicit types.
#[must_use]
pub fn rank(ty: &Type) -> Option<usize> {
    match ty {
        Type::Int => Some(0),
        Type::Float => Some(1),
        Type::Bool => Some(2),
        Type::Str => Some(3),
        Type::None => Some(4),
        Type::Function => Some(5),
        Type::Union(_) | Type::Dynamic | Type::Own { .. } | Type::Ref { .. } => None,
    }
}

/// The operand type of a typed unary operation.
#[must_use]
pub fn unary_operand(op: UnaryOp) -> Type {
    match op {
        UnaryOp::B2I => Type::Bool,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::I2F => Type::Int,
        UnaryOp::FNeg | UnaryOp::FSqrt => Type::Float,
    }
}

/// The result type of a typed unary operation.
#[must_use]
pub fn unary_result(op: UnaryOp) -> Type {
    match op {
        UnaryOp::I2F | UnaryOp::FNeg | UnaryOp::FSqrt => Type::Float,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::B2I => Type::Int,
    }
}

/// The operand type of a typed binary operation: `None` for `band`, `bor`,
/// `bxor` (one row on `int`, one on `bool`) and for the comparisons of
/// strings.
#[must_use]
pub fn binary_operand(op: BinaryOp) -> Option<Type> {
    use BinaryOp::*;
    Some(match op {
        IAdd | ISub | IMul | IShl | IShr | ITrueDiv | IFloorDiv | IMod | IPow | IEq | INe | ILt
        | ILe | IGt | IGe => Type::Int,
        FAdd | FSub | FMul | FPow | FDiv | FFloorDiv | FMod | FEq | FNe | FLt | FLe | FGt | FGe => {
            Type::Float
        }
        SEq | SNe | SLt | SLe | SGt | SGe => return None,
        BEq | BNe => Type::Bool,
        BAnd | BOr | BXor => return None,
    })
}

/// The result type of a typed binary operation: `None` when the written type
/// selects the lowering (`ipow`) or the operands give it (`band`, `bor`,
/// `bxor`).
#[must_use]
pub fn binary_result(op: BinaryOp) -> Option<Type> {
    use BinaryOp::*;
    match op {
        BAnd | BOr | BXor | IPow => None,
        BEq | BNe | IEq | INe | ILt | ILe | IGt | IGe | FEq | FNe | FLt | FLe | FGt | FGe | SEq
        | SNe | SLt | SLe | SGt | SGe => Some(Type::Bool),
        ITrueDiv => Some(Type::Float),
        FAdd | FSub | FMul | FPow | FDiv | FFloorDiv | FMod => Some(Type::Float),
        IAdd | ISub | IMul | IShl | IShr | IFloorDiv | IMod => Some(Type::Int),
    }
}

/// Whether an operation is one of the six comparisons of strings.
#[must_use]
pub fn is_string_comparison(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::SEq
            | BinaryOp::SNe
            | BinaryOp::SLt
            | BinaryOp::SLe
            | BinaryOp::SGt
            | BinaryOp::SGe
    )
}

/// Whether a code compares its two operands.
#[must_use]
pub fn is_comparison(code: OperatorCode) -> bool {
    matches!(
        code,
        OperatorCode::Eq
            | OperatorCode::Ne
            | OperatorCode::Lt
            | OperatorCode::Le
            | OperatorCode::Gt
            | OperatorCode::Ge
            | OperatorCode::In
            | OperatorCode::NotIn
            | OperatorCode::Is
            | OperatorCode::IsNot
    )
}

/// The result type a row fixes: `None` when the written type selects the
/// lowering (`box`, `unbox`, `ipow`, `call`, the explicit forms) or when the
/// row has no result.
#[must_use]
pub fn row_result(op: &Op) -> Option<Type> {
    match op {
        Op::ConstInt(_) => Some(Type::Int),
        Op::ConstFloat(_) => Some(Type::Float),
        Op::ConstBool(_) => Some(Type::Bool),
        Op::ConstStr(_) => Some(Type::Str),
        Op::ConstNone => Some(Type::None),
        Op::KindTest { .. } | Op::Truthy { .. } | Op::DynTruthy { .. } => Some(Type::Bool),
        Op::LoadGlobal { .. } | Op::LoadLocal { .. } => Some(Type::Dynamic),
        Op::Unary { op, .. } => Some(unary_result(*op)),
        Op::Binary { op, .. } => binary_result(*op),
        Op::DynBinop { op, .. } => Some(if is_comparison(*op) {
            Type::Bool
        } else {
            Type::Dynamic
        }),
        Op::DynCall { .. } | Op::DynUnop { .. } => Some(Type::Dynamic),
        Op::Box { .. } | Op::Unbox { .. } | Op::Call { .. } => None,
        Op::MemBlockAlloc { .. } | Op::MemBlockBorrow { .. } | Op::MemBlockRead { .. } => None,
        Op::StoreBox { .. } | Op::Print { .. } | Op::MemBlockRelease { .. } => None,
        Op::ListNew { .. } | Op::TupleNew { .. } | Op::ListGet { .. } => Some(Type::Dynamic),
        Op::FnRef { .. } | Op::FnClosure { .. } => Some(Type::Function),
        Op::ClosureGet { .. }
        | Op::ErrTake
        | Op::ValueText { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::StrSplit { .. } => Some(Type::Dynamic),
        Op::DictKeys { .. }
        | Op::TypeName { .. }
        | Op::StrParseInt { .. }
        | Op::StrParseFloat { .. }
        | Op::IntChr { .. }
        | Op::IntHex { .. } => Some(Type::Dynamic),
        Op::ErrCode => Some(Type::Int),
        Op::ListMap { .. } | Op::ListFilter { .. } => Some(Type::Dynamic),
        Op::ListLen { .. } | Op::StrLen { .. } | Op::StrFind { .. } | Op::StrOrd { .. } => {
            Some(Type::Int)
        }
        Op::ListSet { .. } | Op::ListAppend { .. } => None,
        Op::DictNew { .. } | Op::DictGet { .. } => Some(Type::Dynamic),
        Op::DictLen { .. } => Some(Type::Int),
        Op::DictHas { .. } => Some(Type::Bool),
        Op::DictSet { .. } => None,
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceCall { .. } => Some(Type::Dynamic),
        Op::InstanceSet { .. } => None,
    }
}

/// The rows that define no value.
#[must_use]
pub fn is_no_result(op: &Op) -> bool {
    matches!(
        op,
        Op::StoreBox { .. }
            | Op::Print { .. }
            | Op::MemBlockRelease { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::DictSet { .. }
            | Op::InstanceSet { .. }
    )
}

/// Whether an instruction raises: the rows whose service returns a status
/// that may fail, and `dyn.truthy`, whose lowering takes the error edge.
#[must_use]
pub fn raises(op: &Op) -> bool {
    match op {
        Op::Unbox { .. }
        | Op::LoadGlobal { .. }
        | Op::LoadLocal { .. }
        | Op::DynTruthy { .. }
        | Op::ErrTake
        | Op::ValueText { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrLen { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::StrSplit { .. }
        | Op::StrFind { .. }
        | Op::StrOrd { .. }
        | Op::IntChr { .. }
        | Op::IntHex { .. }
        | Op::DictKeys { .. }
        | Op::TypeName { .. }
        | Op::StrParseInt { .. }
        | Op::StrParseFloat { .. }
        | Op::Call { catch: None, .. }
        | Op::DynCall { .. }
        | Op::Print { .. }
        | Op::DynBinop { .. }
        | Op::DynUnop { .. }
        | Op::MemBlockAlloc { .. }
        | Op::ListNew { .. }
        | Op::TupleNew { .. }
        | Op::ListLen { .. }
        | Op::ListGet { .. }
        | Op::ListSet { .. }
        | Op::ListAppend { .. }
        | Op::DictNew { .. }
        | Op::DictLen { .. }
        | Op::DictGet { .. }
        | Op::DictSet { .. }
        | Op::DictHas { .. }
        | Op::ListMap { .. }
        | Op::ListFilter { .. }
        | Op::FnClosure { .. }
        | Op::ClosureGet { .. }
        | Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceSet { .. }
        | Op::InstanceCall { .. } => true,
        Op::Binary { op, .. } => matches!(
            op,
            BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod
        ),
        _ => false,
    }
}

/// Whether a terminator is one of the `raise` terminators.
#[must_use]
pub fn is_raise(term: &Terminator) -> bool {
    matches!(
        term,
        Terminator::Raise { .. }
            | Terminator::RaiseType { .. }
            | Terminator::RaiseUndefined { .. }
            | Terminator::RaiseErr { .. }
            | Terminator::RaiseValue { .. }
    )
}

/// The managed kind of the box an instruction produces, when it states one.
#[must_use]
pub fn produced_kind(op: &Op) -> Option<Kind> {
    match op {
        Op::ListNew { .. } | Op::ListMap { .. } | Op::ListFilter { .. } | Op::StrSplit { .. } => {
            Some(Kind::List)
        }
        Op::TupleNew { .. } => Some(Kind::Tuple),
        Op::DictNew { .. } => Some(Kind::Dict),
        Op::ClassNew { .. } => Some(Kind::Class),
        Op::InstanceNew { .. } => Some(Kind::Instance),
        Op::ValueText { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::TypeName { .. }
        | Op::IntChr { .. }
        | Op::IntHex { .. } => Some(Kind::Str),
        _ => None,
    }
}

/// Whether an alignment is a power of two of at least 8.
#[must_use]
pub fn is_block_align(align: u32) -> bool {
    align >= BLOCK_ALIGN && align.is_power_of_two()
}

/// Whether a type is an element type of an explicit block: `int` or `float`.
#[must_use]
pub fn is_block_element(ty: &Type) -> bool {
    matches!(ty, Type::Int | Type::Float)
}

/// Every value an instruction reads.
#[must_use]
pub fn operands(op: &Op) -> Vec<&ValueId> {
    match op {
        Op::ConstInt(_)
        | Op::ConstFloat(_)
        | Op::ConstBool(_)
        | Op::ConstStr(_)
        | Op::ConstNone
        | Op::LoadGlobal { .. }
        | Op::LoadLocal { .. }
        | Op::FnRef { .. }
        | Op::ErrTake
        | Op::ErrCode => Vec::new(),
        Op::Box { operand }
        | Op::Unbox { operand }
        | Op::KindTest { operand, .. }
        | Op::StoreBox { operand, .. }
        | Op::Truthy { operand }
        | Op::DynTruthy { operand }
        | Op::Unary { operand, .. }
        | Op::DynUnop { operand, .. }
        | Op::Print { operand }
        | Op::MemBlockAlloc { value: operand, .. }
        | Op::MemBlockBorrow { owner: operand }
        | Op::MemBlockRead { pointer: operand }
        | Op::MemBlockRelease { owner: operand } => vec![operand],
        Op::FnClosure { captured, .. } => captured.iter().collect(),
        Op::ClosureGet { env, .. } => vec![env],
        Op::ListNew { elements } | Op::TupleNew { elements } => elements.iter().collect(),
        Op::ListLen { list } => vec![list],
        Op::ListGet { list, index } => vec![list, index],
        Op::ListSet {
            list, index, value, ..
        }
        | Op::DictSet {
            dict: list,
            key: index,
            value,
        } => vec![list, index, value],
        Op::ListAppend { list, value } => vec![list, value],
        Op::ListMap { list, callback } | Op::ListFilter { list, callback } => vec![list, callback],
        Op::DictNew { keys, values } => keys.iter().chain(values.iter()).collect(),
        Op::DictLen { dict } => vec![dict],
        Op::ValueText { operand } => vec![operand],
        Op::StrGet { string, index }
        | Op::StrRepeat {
            string,
            count: index,
        } => {
            vec![string, index]
        }
        Op::StrSlice {
            string,
            start,
            stop,
            step,
        } => vec![string, start, stop, step],
        Op::StrLen { string } | Op::StrUpper { string } => vec![string],
        Op::StrOrd { string } => vec![string],
        Op::StrSplit { string, separator }
        | Op::StrFind {
            string,
            needle: separator,
        } => {
            vec![string, separator]
        }
        Op::DictKeys { dict: operand }
        | Op::TypeName { operand }
        | Op::StrParseInt { operand }
        | Op::StrParseFloat { operand }
        | Op::IntChr { operand }
        | Op::IntHex { operand } => vec![operand],
        Op::DictGet { dict, key } | Op::DictHas { dict, key } => vec![dict, key],
        Op::ClassNew { base, .. } => base.iter().collect(),
        Op::InstanceNew { class, args } => std::iter::once(class).chain(args.iter()).collect(),
        Op::InstanceGet { instance, .. } => vec![instance],
        Op::InstanceSet {
            instance, value, ..
        } => vec![instance, value],
        Op::InstanceCall { instance, args, .. } => {
            std::iter::once(instance).chain(args.iter()).collect()
        }
        Op::Binary { lhs, rhs, .. } | Op::DynBinop { lhs, rhs, .. } => vec![lhs, rhs],
        Op::Call { args, .. } => args.iter().collect(),
        Op::DynCall {
            callee,
            args,
            kwargs,
        } => std::iter::once(callee)
            .chain(args.iter())
            .chain(kwargs.iter().map(|kw| &kw.value))
            .collect(),
    }
}

/// Every value a terminator reads.
#[must_use]
pub fn term_operands(term: &Terminator) -> Vec<&ValueId> {
    match term {
        Terminator::Jump { args, .. } => args.iter().collect(),
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            ..
        } => std::iter::once(cond)
            .chain(then_edge.args.iter())
            .chain(else_edge.args.iter())
            .collect(),
        Terminator::Ret {
            value: Some(value), ..
        } => vec![value],
        Terminator::Ret { value: None, .. }
        | Terminator::RetErr
        | Terminator::Raise { .. }
        | Terminator::RaiseUndefined { .. } => Vec::new(),
        Terminator::RaiseType { lhs, rhs, .. } => {
            let mut uses = vec![lhs];
            uses.extend(rhs.iter());
            uses
        }
        Terminator::RaiseErr { code, text, .. } => vec![code, text],
        Terminator::RaiseValue { value, .. } => vec![value],
    }
}

/// The edges of a terminator: the label and the arguments of each.
pub(super) fn edges(term: &Terminator) -> Vec<(&Label, &[ValueId])> {
    match term {
        Terminator::Jump { target, args, .. } => vec![(target, args.as_slice())],
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![
            (&then_edge.target, then_edge.args.as_slice()),
            (&else_edge.target, else_edge.args.as_slice()),
        ],
        _ => Vec::new(),
    }
}
