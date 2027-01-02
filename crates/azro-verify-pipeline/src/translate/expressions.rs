//! The expressions of a function body: the dispatch (`expr`), the operators (`binary`, `identity`),
//! the conditional expression (`if_expr`) and the conversions of a value (`as_float`, `int_power`,
//! `float_conversion`); the slice of a `str` literal folded to one constant (`fold_str_slice`) and
//! the value of a literal (`int_literal`, `str_literal`). It hands these methods, the folds and the
//! literals to the translation; it reads the environment, the types, the unknown values and the
//! flags of `Builder`.

use azro_ast::{BinOp, Expr, ExprKind, Span, UnaryOp};
use azro_ir::{
    BinaryOp, Edge, Op, OperatorCode, Param, Terminator, Type, UnaryOp as IrUnaryOp, ValueId,
};
use azro_ownership::Position;

use super::{
    Builder, FLOAT_CONVERSION, Imported, Outside, Pending, Script, describe_explicit_expr,
    describe_expr, describe_type, managed_refusal, mem_exit, module_calls, nullable, slice_bounds,
};

/// The power of an `int` base by a constant exponent of at least 0, as the
/// interpreter computes it (`wrapping_pow_i64`): by squaring, every product
/// wrapping. The lowering of `ipow` emits the same loop.
fn wrapping_pow(base: i64, exponent: u64) -> i64 {
    let mut exponent = exponent;
    let mut factor = base;
    let mut result = 1i64;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(factor);
        }
        exponent >>= 1;
        if exponent != 0 {
            factor = factor.wrapping_mul(factor);
        }
    }
    result
}

/// The refusal of the arms of a conditional expression that have no common
/// type (AZ-0140; F3 of VERIFY-55): the arms are neither two scalars nor a
/// string beside a value of another kind.
const ARMS_WITHOUT_A_COMMON_TYPE: &str = "a conditional expression whose arms have no common type: one arm is a boxed value (`union` or `dynamic`) and the other is not a string, so the arms are neither two scalars nor a string beside a value of another kind";

/// The refusal of a shift whose count is not a constant in `0..=63`
/// (AZ-0321): the count of a shift is a literal, or a name that holds one.
const SHIFT_COUNT: &str = "the count of a shift must be a constant between 0 and 63";

/// The union of the operand types of `and` or `or`, in the table order of
/// R2, and of the arms of a conditional expression. The operands are scalars
/// of the slice; a box has no union, and the refusal `boxed` names the
/// construct.
pub(super) fn union_of(types: &[Type], boxed: &'static str) -> Result<Type, Outside> {
    let mut members = Vec::new();
    for candidate in [
        Type::Int,
        Type::Float,
        Type::Bool,
        Type::Str,
        Type::None,
        Type::Function,
    ] {
        if types.contains(&candidate) {
            members.push(candidate);
        }
    }
    if members.len() != types.len() {
        return Err(Outside::new(boxed, Span::new(0, 0)));
    }
    Ok(Type::Union(members))
}

/// The text of `expr` when it is a string literal.
pub(super) fn str_literal(expr: &Expr) -> Option<&str> {
    match &expr.node {
        ExprKind::Str(text) => Some(text),
        _ => None,
    }
}

/// The value of `expr` when it is an integer literal, with the unary `-` of
/// the source (`"héllo"[-3:]`) when the negated value fits.
pub(super) fn int_literal(expr: &Expr) -> Option<i64> {
    match &expr.node {
        ExprKind::Int(value) => Some(*value),
        ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } => match &operand.node {
            ExprKind::Int(value) => value.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

/// Folds `object[start:end:step]` to the bytes of its result when `object`
/// is a `str` literal and the written bounds and the step are integer
/// literals: the unit is the Unicode scalar value. `None` when the
/// interpreter raises, which for such a slice is a step of 0, and when the
/// operand, a bound or the step is not a literal: the slice then stays
/// outside the fragment. The step of zero is the rule of both slices
/// (AZ-0180): on the native path the slice is translated and R53 raises the
/// error 9, `value error: slice step cannot be zero`, at run time, as the
/// slice of a list does. The walk is
/// that of the string branch of `do_slice` (interp:2968-3024): `object[i]`,
/// `object[i + step]`, ... while `i` has not passed the stop, and it ends
/// when `i + step` overflows. The loop runs at most once per scalar value of
/// the literal.
fn fold_str_slice(
    object: &Expr,
    start: Option<&Expr>,
    end: Option<&Expr>,
    step: Option<&Expr>,
) -> Option<String> {
    let text = str_literal(object)?;
    let step = match step {
        Some(bound) => int_literal(bound)?,
        None => 1,
    };
    if step == 0 {
        return None;
    }
    let start = match start {
        Some(bound) => Some(int_literal(bound)?),
        None => None,
    };
    let end = match end {
        Some(bound) => Some(int_literal(bound)?),
        None => None,
    };
    let chars: Vec<char> = text.chars().collect();
    let (first, stop) = slice_bounds(chars.len() as i64, start, end, step);
    let mut text = String::new();
    let mut next = Some(first);
    while let Some(i) = next {
        if (step > 0 && i >= stop) || (step < 0 && i <= stop) {
            break;
        }
        // An index the walk yields is in `0..n`: below the stop (at most
        // `n`) for a positive step, above it (at least `-1`) otherwise.
        text.push(chars[i as usize]);
        next = i.checked_add(step);
    }
    Some(text)
}

fn binary_op(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::Add => Some(BinaryOp::IAdd),
        BinOp::Sub => Some(BinaryOp::ISub),
        BinOp::Mul => Some(BinaryOp::IMul),
        BinOp::FloorDiv => Some(BinaryOp::IFloorDiv),
        BinOp::Mod => Some(BinaryOp::IMod),
        BinOp::Eq => Some(BinaryOp::IEq),
        BinOp::Ne => Some(BinaryOp::INe),
        BinOp::Lt => Some(BinaryOp::ILt),
        BinOp::Le => Some(BinaryOp::ILe),
        BinOp::Gt => Some(BinaryOp::IGt),
        BinOp::Ge => Some(BinaryOp::IGe),
        _ => None,
    }
}

/// The six comparisons of two `str` operands (slice R1e): `seq`, `sne`, `slt`,
/// `sle`, `sgt` and `sge`, on the lexicographic order of the bytes.
fn string_comparison(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::Eq => Some(BinaryOp::SEq),
        BinOp::Ne => Some(BinaryOp::SNe),
        BinOp::Lt => Some(BinaryOp::SLt),
        BinOp::Le => Some(BinaryOp::SLe),
        BinOp::Gt => Some(BinaryOp::SGt),
        BinOp::Ge => Some(BinaryOp::SGe),
        _ => None,
    }
}

/// The bitwise operators and the shifts of the native entry, on `int`
/// operands only: `&`, `|`, `^`, `<<` and `>>`. The verification keeps to
/// the arithmetic fragment above.
/// The code of R12 of an arithmetic operator (AZ-0354): `None` for the
/// comparisons, the membership and the identity, which have their own forms.
fn dynamic_code(op: BinOp) -> Option<OperatorCode> {
    Some(match op {
        BinOp::Add => OperatorCode::Add,
        BinOp::Sub => OperatorCode::Sub,
        BinOp::Mul => OperatorCode::Mul,
        BinOp::Div => OperatorCode::Div,
        BinOp::FloorDiv => OperatorCode::FloorDiv,
        BinOp::Mod => OperatorCode::Mod,
        BinOp::Pow => OperatorCode::Pow,
        BinOp::BitAnd => OperatorCode::BitAnd,
        BinOp::BitOr => OperatorCode::BitOr,
        BinOp::BitXor => OperatorCode::BitXor,
        BinOp::Shl => OperatorCode::Shl,
        BinOp::Shr => OperatorCode::Shr,
        _ => return None,
    })
}

fn bitwise_op(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::BitAnd => Some(BinaryOp::BAnd),
        BinOp::BitOr => Some(BinaryOp::BOr),
        BinOp::BitXor => Some(BinaryOp::BXor),
        BinOp::Shl => Some(BinaryOp::IShl),
        BinOp::Shr => Some(BinaryOp::IShr),
        _ => None,
    }
}

impl<'a> Builder<'a> {
    /// `a if cond else b` (the native entry): the condition decides which arm
    /// is evaluated, and only that one is; the value is the scalar of the
    /// common type of the arms, and a box of the union of their two types
    /// otherwise, as for `and` and `or`.
    fn if_expr(
        &mut self,
        condition: &Expr,
        then_expr: &Expr,
        else_expr: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let header_at = self.point();
        let cond = self.condition(condition, script)?;
        self.header(condition, header_at);
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let then_label = self.fresh_label();
        let else_label = self.fresh_label();
        let end = self.fresh_label();
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_label.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_label.clone(),
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(then_label);
        let then_value = self.expr(then_expr, script)?;
        let next = self.fresh_label();
        let then_tail = self.take(next);
        let then_events = script.cut(mark);
        self.start(else_label);
        let else_value = self.expr(else_expr, script)?;
        let next = self.fresh_label();
        let else_tail = self.take(next);
        let else_events = script.cut(mark);
        let unknown = self.unknown.contains(&then_value) || self.unknown.contains(&else_value);
        let same = !unknown && self.type_of(&then_value) == self.type_of(&else_value);
        // A string in an arm (AZ-0140, slice (c)): a built string and a `str`
        // merge into a `dynamic` parameter, as the merge of an `if` does. Each
        // arm crosses the edge as it is: a built string is a box already, and
        // a `str` takes its static box where the lowering passes it (ABI
        // 3.3). The verifier decides whether every edge passes a string box.
        let string = self.is_string(&then_value) || self.is_string(&else_value);
        let proven = self.is_proven_string(&then_value) || self.is_proven_string(&else_value);
        let then_ty = self.type_of(&then_value);
        let else_ty = self.type_of(&else_value);
        // An owner or a reference of the explicit domain merges with a value
        // of its own type only: it never becomes a box (V12), as the merge of
        // an `if` does (AZ-0140; F2 of VERIFY-58).
        if self.explicit && then_ty != else_ty && (then_ty.is_explicit() || else_ty.is_explicit()) {
            return Err(Outside::new(
                &format!(
                    "a conditional expression whose arms have no common type: one arm is {} and \
                     the other {}; a value of the explicit memory domain merges with a value of its \
                     own type only and never becomes a box",
                    describe_type(&then_ty),
                    describe_type(&else_ty)
                ),
                span,
            ));
        }
        let ty = if same {
            self.type_of(&then_value)
        } else if string || unknown {
            Type::Dynamic
        } else {
            union_of(
                &[self.type_of(&then_value), self.type_of(&else_value)],
                ARMS_WITHOUT_A_COMMON_TYPE,
            )
            .map_err(|mut outside| {
                outside.span = span;
                outside
            })?
        };
        // A box is emitted into the block of its own arm, which is closed by
        // now: the then arm was taken before the else arm fixed the common
        // type. The open block is a pending one that `start(end)` drops
        // (F3 of VERIFY-51). An arm that is a box already (a `union`, the
        // merge of a nested conditional expression or of `and` / `or`; or a
        // `dynamic` that is not a string) crosses as it is, like a string:
        // boxed again, the verifier refused the program (R5; F2 of
        // VERIFY-55).
        let arm = |builder: &mut Self, block: &mut Pending, value: &ValueId, at: Span| {
            if same || builder.is_string(value) || builder.is_box(value) {
                value.clone()
            } else {
                let (boxed, instruction) = builder.box_of(value, ty.clone(), at);
                block.instrs.push(instruction);
                boxed
            }
        };
        let mut then_tail = then_tail;
        let mut else_tail = else_tail;
        let then_arg = arm(self, &mut then_tail, &then_value, then_expr.span);
        let else_arg = arm(self, &mut else_tail, &else_value, else_expr.span);
        let value = self.fresh_value("v");
        self.types.insert(value.clone(), ty.clone());
        if unknown {
            self.unknown.insert(value.clone());
        }
        // A string crosses each edge (AZ-0140): the parameter is a built
        // string the comparisons and the concatenations read; a box read from
        // a module-level slot alone keeps it unproved (the decision (556)).
        if proven {
            self.built_strings.insert(value.clone());
        } else if string {
            self.loaded_strings.insert(value.clone());
        }
        // The values the two edges pass: proved a string box on every path
        // when both are (AZ-0200).
        self.note_string_join(value.clone(), then_arg.clone(), else_arg.clone());
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(then_tail, jump(vec![then_arg]));
        self.close(else_tail, jump(vec![else_arg]));
        self.start(end);
        self.current.params = vec![Param {
            name: value.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, then_events, else_events, Vec::new(), at);
        Ok(value)
    }
    /// An operand of an arithmetic operation or a comparison on floats: an
    /// `int` becomes one with `i2f` (the conversion `as f64` of the
    /// interpreter), a `float` stays.
    pub(super) fn as_float(&mut self, operand: &ValueId, span: Span) -> Result<ValueId, Outside> {
        match self.type_of(operand) {
            Type::Float => Ok(operand.clone()),
            Type::Int => Ok(self.compute(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: operand.clone(),
                },
                span,
            )),
            ty => Err(Outside::new(
                &format!(
                    "an operand that is {}, where the operator takes an `int` or a `float`",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }
    /// `a ** b` on two `int` operands (slice R1d), as the interpreter decides
    /// it: a negative exponent gives the `float` `powf(a, b)`; otherwise the
    /// result is the wrapping power, an `int`. The verifier admits
    /// `ipow -> int` only for a constant exponent of at least 0 (V10), so two
    /// constants fold to their `const.int` and an exponent that is not a
    /// constant is refused by name.
    fn int_power(&mut self, lhs: ValueId, rhs: ValueId, span: Span) -> Result<ValueId, Outside> {
        let base = self.constants.get(&lhs).copied();
        let exponent = self.constants.get(&rhs).copied();
        match (base, exponent) {
            (Some(base), Some(exponent)) if exponent >= 0 => {
                Ok(self.compute("k", Op::ConstInt(wrapping_pow(base, exponent as u64)), span))
            }
            (_, Some(exponent)) if exponent < 0 => {
                let lhs = self.as_float(&lhs, span)?;
                let rhs = self.as_float(&rhs, span)?;
                Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::FPow,
                        lhs,
                        rhs,
                    },
                    span,
                ))
            }
            (_, Some(_)) => Ok(self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::IPow,
                    lhs,
                    rhs,
                },
                Type::Int,
                span,
            )),
            _ => Err(Outside::new(
                "the operator `**` on two ints whose exponent is not a constant: its result is an `int` or a `float`",
                span,
            )),
        }
    }
    /// `float(x)`, the conversion of the interpreter (slice R1d): of a string
    /// literal the `const.float` of the number it names, parsed as the
    /// interpreter parses it; of an `int` value its `i2f`; of a `float` the
    /// value itself. Anything else is refused by name.
    pub(super) fn float_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{FLOAT_CONVERSION}` with {} arguments, where the conversion takes one",
                    args.len()
                ),
                span,
            ));
        };
        if let ExprKind::Str(text) = &arg.node {
            return match text.trim().parse::<f64>() {
                Ok(value) => Ok(self.compute("k", Op::ConstFloat(value), span)),
                Err(_) => Err(Outside::new(
                    &format!(
                        "the conversion by `{FLOAT_CONVERSION}` of the string {text:?}, which names no number"
                    ),
                    span,
                )),
            };
        }
        let value = self.expr(arg, script)?;
        match self.type_of(&value) {
            Type::Float => Ok(value),
            Type::Int => Ok(self.compute(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: value,
                },
                span,
            )),
            // A string (AZ-0165): the parse of R59 at run time.
            Type::Str => {
                let boxed = self.boxed(&value, span);
                Ok(self.parse_float(boxed, span))
            }
            // A box the translation knows to hold a string: the same parse.
            Type::Dynamic if self.is_box(&value) && self.is_string(&value) => {
                Ok(self.parse_float(value, span))
            }
            ty => Err(Outside::new(
                &format!(
                    "the conversion by `{FLOAT_CONVERSION}` of {}",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }
    /// Records the error edge of a division or a modulo inside a `mem
    /// explicit` function (AZ-0145, section 3.6, rule 8; V2 of the review
    /// VERIFY-57): `/`, `//` and `%` lower to a row that tests its divisor
    /// and raises (`itrue_div`, `ifloor_div`, `imod`, `fdiv`, `ffloor_div`,
    /// `fmod`), so the ownership body holds a statement that may fail there,
    /// whose error edge carries the owners held across it to the ladder of
    /// the block of error handling. The operands were read before it: the
    /// statement reads nothing more. Only an explicit function is concerned:
    /// an ordinary one holds no owner.
    pub(super) fn division_edge(&self, op: BinOp, at: Position, script: &mut Script) {
        if self.explicit && matches!(op, BinOp::Div | BinOp::FloorDiv | BinOp::Mod) {
            script.divide(at);
        }
    }
    pub(super) fn binary(
        &mut self,
        op: BinOp,
        lhs: ValueId,
        rhs: ValueId,
        span: Span,
    ) -> Result<ValueId, Outside> {
        let op_ast = op;
        // An operand that is a box may be unboxed below (AZ-0099, slice 4c):
        // the operands are replaced in place, since the instruction is built
        // after the block that decides.
        let (mut lhs, mut rhs) = (lhs, rhs);
        // The native entry (slices R1c and R1d): `/` is the true division and
        // a float operand makes the arithmetic and the comparisons operations
        // on floats. Two ints divide through `itrue_div` and take their power
        // through `int_power`; otherwise each operand becomes a `float`. A
        // value whose type is open waits for the settled pass, like the
        // integer operators.
        if self.executable() && !self.unknown.contains(&lhs) && !self.unknown.contains(&rhs) {
            let lty = self.type_of(&lhs);
            let rty = self.type_of(&rhs);
            // The left operand is the box of a module-level binding of two
            // kinds, an `int` and a `str` (AZ-0361, T5): the member dispatch,
            // for the operations the first pass covers.
            if self.union_loads.contains(&lhs)
                && let Some(result) = self.member_dispatch(op, &lhs, &rhs, span)?
            {
                return Ok(result);
            }
            let numeric = |ty: &Type| matches!(ty, Type::Int | Type::Float);
            // Slice 3 (AZ-0099): `+` on two strings the translation knows
            // builds a string at run time on the managed heap: a `str`
            // value, or the result of an earlier concatenation. The two
            // operands must be string boxes the string plan proves; a box
            // read from the slot of a module-level binding is none.
            if matches!(op, BinOp::Add)
                && self.is_proven_string(&lhs)
                && self.is_proven_string(&rhs)
            {
                return self.string_concatenation(lhs, rhs, span);
            }
            // AZ-0164: `s * n` and `n * s` on a string the translation knows
            // and an `int` repeat the string through R55.
            if matches!(op, BinOp::Mul)
                && ((self.is_string(&lhs) && rty == Type::Int)
                    || (self.is_string(&rhs) && lty == Type::Int))
            {
                return self.string_repetition(&lhs, &rhs, lty == Type::Int, span);
            }
            // Slice R1e: the six comparisons on two `str` operands are the
            // string comparisons of the Typed IR; a `str` with a value of
            // another type falls through to the refusal by name.
            if lty == Type::Str
                && rty == Type::Str
                && let Some(row) = string_comparison(op)
            {
                return Ok(self.compute("t", Op::Binary { op: row, lhs, rhs }, span));
            }
            // AZ-0140: the six comparisons on two strings of which one is
            // built at run time (the `dynamic` result of a concatenation) are
            // the same rows on the two boxes, each `str` operand boxed as for
            // the concatenation; the backend lowers them through R22, the
            // comparison of two string boxes, which reads a managed string
            // through its handle. A `dynamic` operand must be a string box
            // the string plan proves: a box read from the slot of a
            // module-level binding is none.
            if let Some(row) = string_comparison(op)
                && self.is_proven_string(&lhs)
                && self.is_proven_string(&rhs)
            {
                // The side of the box the function may not prove, read before
                // the proved operand takes its box.
                let unproved = if self.type_of(&lhs) != Type::Str {
                    super::string_paths::Unproved::Left
                } else {
                    super::string_paths::Unproved::Right
                };
                let lhs = if self.type_of(&lhs) == Type::Str {
                    self.boxed_as(&lhs, Type::Dynamic, span)
                } else {
                    lhs
                };
                let rhs = if self.type_of(&rhs) == Type::Str {
                    self.boxed_as(&rhs, Type::Dynamic, span)
                } else {
                    rhs
                };
                let result = self.compute(
                    "t",
                    Op::Binary {
                        op: row,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    },
                    span,
                );
                // AZ-0359: a box the function may not prove a string box (a
                // merged value the translation marks built because one arm
                // is a string) takes a kind test once the function is built;
                // the other arm is `raise.type`.
                if !self.explicit {
                    self.note_string_service(
                        result.clone(),
                        super::string_paths::ServiceForm::Compare {
                            code: super::string_paths::comparison_code(op),
                            lhs,
                            rhs,
                            unproved,
                        },
                        span,
                    );
                }
                return Ok(result);
            }
            // AZ-0140, the contract of a built string across a function
            // boundary: a string the translation knows beside a `dynamic`
            // box it does not (the result of a call, typically) takes the
            // row on the two boxes, as two strings the translation knows do.
            // The verifier admits the `dynamic` operand only when the string
            // analysis of the module proves it a string box on every edge
            // (the result of a call of a function that returns one on every
            // exit) and refuses it otherwise by name; the lowering follows
            // the same plan for the concatenation. A box the translation
            // knows not to be a string is refused here, by its kind.
            let beside =
                |value: &ValueId, other: &ValueId| self.is_string(value) && self.is_box(other);
            if (beside(&lhs, &rhs) || beside(&rhs, &lhs))
                && (matches!(op, BinOp::Add) || string_comparison(op).is_some())
            {
                let other = if beside(&lhs, &rhs) { &rhs } else { &lhs };
                let unproved = if beside(&lhs, &rhs) {
                    super::string_paths::Unproved::Right
                } else {
                    super::string_paths::Unproved::Left
                };
                let kind = if self.lists.contains(other) {
                    Some("a list")
                } else if self.dicts.contains(other) {
                    Some("a dict")
                } else {
                    None
                };
                if let Some(kind) = kind {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on a string and {kind}",
                            crate::op_name(op)
                        ),
                        span,
                    ));
                }
                if matches!(op, BinOp::Add) {
                    return self.string_concatenation(lhs, rhs, span);
                }
                let lhs = if self.type_of(&lhs) == Type::Str {
                    self.boxed_as(&lhs, Type::Dynamic, span)
                } else {
                    lhs
                };
                let rhs = if self.type_of(&rhs) == Type::Str {
                    self.boxed_as(&rhs, Type::Dynamic, span)
                } else {
                    rhs
                };
                // AZ-0359: the box beside the string takes a kind test once
                // the function is built, unless it proves it a string box;
                // the other arm is `raise.type` with the operands as written.
                let row = string_comparison(op).expect("a comparison of strings");
                let result = self.compute(
                    "t",
                    Op::Binary {
                        op: row,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    },
                    span,
                );
                if !self.explicit {
                    self.note_string_service(
                        result.clone(),
                        super::string_paths::ServiceForm::Compare {
                            code: super::string_paths::comparison_code(op),
                            lhs,
                            rhs,
                            unproved,
                        },
                        span,
                    );
                }
                return Ok(result);
            }
            // AZ-0099, slice 4c: an operand that is a box (an element read from
            // a list) beside a scalar operand is unboxed to the type of that
            // operand; the lowering checks its kind through R16 first, so an
            // element of another kind fails with the recorded type error. The
            // operands are replaced, not shadowed: the instruction is built
            // after this block.
            let scalar = |ty: &Type| matches!(ty, Type::Int | Type::Float | Type::Bool);
            // AZ-0099, slice 4d: two boxed operands (two values read from a
            // dict, `d["a"] + d["b"]`) unbox to `int` for an arithmetic
            // operator; the lowering checks each kind through R16, so a value
            // of another kind fails with the recorded type error. The
            // equality and the inequality of two boxed values are the
            // comparison of two boxes below (slice 4e).
            let arithmetic = matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::Mod
            );
            // A value of a nullable type that no test narrowed is refused by
            // name (AZ-0208), before the operands are readied.
            for operand in [&lhs, &rhs] {
                if let Some(outside) = nullable::refusal(self, operand, span) {
                    return Err(outside);
                }
            }
            // `==` and `!=` on the null are the comparison of two boxes
            // (AZ-0212): the null is its box, a scalar beside it takes its
            // box, and R35 answers at run time: the recorded type error on
            // a null operand.
            if matches!(op, BinOp::Eq | BinOp::Ne) && (lty == Type::None || rty == Type::None) {
                if lty == Type::None {
                    lhs = self.boxed(&lhs, span);
                }
                if rty == Type::None {
                    rhs = self.boxed(&rhs, span);
                }
                if !self.is_box(&lhs) {
                    lhs = self.boxed(&lhs, span);
                }
                if !self.is_box(&rhs) {
                    rhs = self.boxed(&rhs, span);
                }
            }
            // Any other operator on the null value is refused by name
            // (AZ-0170): the arithmetic and the comparisons have no
            // operation for it, and the run time would refuse the box.
            if !matches!(op, BinOp::Eq | BinOp::Ne)
                && (matches!(lty, Type::None) || matches!(rty, Type::None))
            {
                return Err(Outside::new(
                    &format!(
                        "the operator `{}` on {}",
                        crate::op_name(op),
                        describe_type(&Type::None)
                    ),
                    span,
                ));
            }
            // AZ-0099, slice 4e: `==` and `!=` on two boxes are `dyn.binop`
            // with the code `AZOP_EQ` or `AZOP_NE`, which the backend lowers
            // through R35: the equality of two lists is element-wise, of two
            // dicts entry by entry, of two values that carry no handle their
            // values as the compiled `==` compares them (`1` is `1.0`). A box
            // beside a scalar keeps the unboxing below.
            if matches!(op, BinOp::Eq | BinOp::Ne) && self.is_box(&lhs) && self.is_box(&rhs) {
                let code = if op == BinOp::Eq {
                    OperatorCode::Eq
                } else {
                    OperatorCode::Ne
                };
                return Ok(self.compute_typed(
                    "t",
                    Op::DynBinop { op: code, lhs, rhs },
                    Type::Bool,
                    span,
                ));
            }
            // A function value is no operand of an operator: refused by name
            // before any unboxing (the decision on F2 of the review of
            // TYPES-23), not by the verifier of the Typed IR once the operand
            // is unboxed to `int`. Two function values compare above.
            for operand in [&lhs, &rhs] {
                if self.type_of(operand) == Type::Function {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on {}",
                            crate::op_name(op),
                            describe_type(&Type::Function)
                        ),
                        span,
                    ));
                }
            }
            // AZ-0354: an arithmetic operator on an operand that is a box the
            // translation does not prove (a value read from a collection, the
            // result of a call, a merged value) is `dyn.binop` on two boxes:
            // the other operand is boxed when it is a scalar, nothing is
            // unboxed through R16, and R12 decides at run time by the kinds.
            // The comparisons keep their form (the slice 4b of the plan).
            if let Some(code) = dynamic_code(op) {
                // Inside a `mem explicit` function the arithmetic keeps its
                // unboxing (the path of the base): a dynamic operation is a
                // call of a service of the runtime, which the call path of
                // such a function holds none of.
                if !self.explicit && (self.is_box(&lhs) || self.is_box(&rhs)) {
                    let lhs = if self.is_box(&lhs) {
                        lhs
                    } else {
                        self.boxed(&lhs, span)
                    };
                    let rhs = if self.is_box(&rhs) {
                        rhs
                    } else {
                        self.boxed(&rhs, span)
                    };
                    return Ok(self.compute_typed(
                        "t",
                        Op::DynBinop { op: code, lhs, rhs },
                        Type::Dynamic,
                        span,
                    ));
                }
            }
            if arithmetic && self.is_box(&lhs) && self.is_box(&rhs) {
                lhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: lhs.clone(),
                    },
                    Type::Int,
                    span,
                );
            }
            if self.is_box(&lhs) && scalar(&rty) {
                lhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: lhs.clone(),
                    },
                    rty.clone(),
                    span,
                );
            }
            if self.is_box(&rhs) && scalar(&self.type_of(&lhs)) {
                rhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: rhs.clone(),
                    },
                    self.type_of(&lhs),
                    span,
                );
            }
            let lty = self.type_of(&lhs);
            let rty = self.type_of(&rhs);
            if matches!(op, BinOp::Pow) && lty == Type::Int && rty == Type::Int {
                return self.int_power(lhs, rhs, span);
            }
            let float_op = match op {
                BinOp::Add => Some(BinaryOp::FAdd),
                BinOp::Sub => Some(BinaryOp::FSub),
                BinOp::Mul => Some(BinaryOp::FMul),
                BinOp::Div => Some(BinaryOp::FDiv),
                BinOp::FloorDiv => Some(BinaryOp::FFloorDiv),
                BinOp::Mod => Some(BinaryOp::FMod),
                BinOp::Pow => Some(BinaryOp::FPow),
                BinOp::Eq => Some(BinaryOp::FEq),
                BinOp::Ne => Some(BinaryOp::FNe),
                BinOp::Lt => Some(BinaryOp::FLt),
                BinOp::Le => Some(BinaryOp::FLe),
                BinOp::Gt => Some(BinaryOp::FGt),
                BinOp::Ge => Some(BinaryOp::FGe),
                _ => None,
            };
            let both_ints = lty == Type::Int && rty == Type::Int;
            if let Some(ir_op) = float_op.filter(|_| numeric(&lty) && numeric(&rty) && !both_ints) {
                let lhs = self.as_float(&lhs, span)?;
                let rhs = self.as_float(&rhs, span)?;
                return Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: ir_op,
                        lhs,
                        rhs,
                    },
                    span,
                ));
            }
            if matches!(op, BinOp::Div) && both_ints {
                return Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::ITrueDiv,
                        lhs,
                        rhs,
                    },
                    span,
                ));
            }
        }
        let op = match binary_op(op) {
            Some(op) => Some(op),
            // The native entry lowers the bitwise operators and the shifts too.
            None if self.executable() => bitwise_op(op),
            None => None,
        }
        .ok_or_else(|| Outside::new(&format!("the operator `{}`", crate::op_name(op)), span))?;
        // The native entry lowers the integer operators on ints only; the
        // operators on floats went through the rules above.
        if self.executable() {
            // `==` and `!=` on two `bool`s build the rows `beq` and `bne`, as
            // `not` builds `beq` on the truthiness of a value (AZ-0209, the
            // decision (566)(3)): the language compares two `bool`s. A `bool`
            // beside a value of another kind stays refused by name below, a
            // static error of the contract.
            if matches!(op_ast, BinOp::Eq | BinOp::Ne)
                && self.type_of(&lhs) == Type::Bool
                && self.type_of(&rhs) == Type::Bool
            {
                let op = if op_ast == BinOp::Eq {
                    BinaryOp::BEq
                } else {
                    BinaryOp::BNe
                };
                return Ok(self.compute("t", Op::Binary { op, lhs, rhs }, span));
            }
            for operand in [&lhs, &rhs] {
                let ty = self.type_of(operand);
                if ty != Type::Int && !self.unknown.contains(operand) {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on {}",
                            crate::op_name(op_ast),
                            describe_type(&ty)
                        ),
                        span,
                    ));
                }
            }
            // A shift whose count is not a constant in `0..=63` is refused
            // by name, at the position of the shift (AZ-0321): a count
            // outside that range raises a value error whose edge goes
            // through R12, which the runtime does not implement. The count
            // is a constant as the lowering reads one: the `const.int` of a
            // literal, through the names that hold it. An operand whose type
            // is still open is no constant. The lowering keeps the same
            // check as a guard.
            if matches!(op, BinaryOp::IShl | BinaryOp::IShr)
                && !self
                    .constants
                    .get(&rhs)
                    .is_some_and(|count| (0..=63).contains(count))
            {
                return Err(Outside::new(SHIFT_COUNT, span));
            }
        }
        Ok(self.compute("t", Op::Binary { op, lhs, rhs }, span))
    }
    /// The member dispatch of the binary operation `op` whose left operand
    /// `lhs` is the box of a module-level binding of two kinds, an `int` and
    /// a `str` (AZ-0361; T5 of `TYPE_MODEL.md`; the decision (B-70)): `None`
    /// when the first pass does not cover the operation, which keeps the path
    /// it has. The right operand is evaluated; its box is made for the arm
    /// that raises. The open block tests the kind byte of the box — for
    /// `AZVK_INT` when the `int` member admits the pair (`+` and `-` beside an
    /// `int` or a `float`), for `AZVK_STR_STATIC` and `AZVK_STR`, joined by
    /// `bor`, when the `str` member admits it (`+` beside a string) — and
    /// branches: the edge of that kind reaches the arm of the kind, which
    /// receives the box as its parameter and holds the static form of the
    /// kind (the operation on an `int`, the concatenation of two string
    /// boxes); the other edge reaches a block ending with `raise.type` on the
    /// two boxes, which R10 lowers with the text of the retired interpreter.
    /// The other edge is right for the member that rejects the pair and for
    /// any other kind the box may hold. Inside a `mem explicit` function the
    /// dispatch is not built: its arm that raises calls a service.
    fn member_dispatch(
        &mut self,
        op: BinOp,
        lhs: &ValueId,
        rhs: &ValueId,
        span: Span,
    ) -> Result<Option<ValueId>, Outside> {
        if self.explicit {
            return Ok(None);
        }
        let numeric = matches!(self.type_of(rhs), Type::Int | Type::Float);
        // The member that admits the pair: the `int` beside a number, the
        // `str` beside a string under `+`. Every other operation stays on
        // its path (`*` beside a number is a repetition on the `str` member,
        // a service the slice does not name).
        let int_arm = match op {
            BinOp::Add | BinOp::Sub if numeric => true,
            BinOp::Add if self.is_proven_string(rhs) => false,
            _ => return Ok(None),
        };
        let code = if op == BinOp::Add {
            OperatorCode::Add
        } else {
            OperatorCode::Sub
        };
        let boxed_right = if self.is_box(rhs) {
            rhs.clone()
        } else {
            self.boxed(rhs, span)
        };
        let tested = lhs.clone();
        let kind_test = |builder: &mut Self, kind: azro_ir::Kind| {
            builder.compute_typed(
                "t",
                Op::KindTest {
                    operand: tested.clone(),
                    kind,
                },
                Type::Bool,
                span,
            )
        };
        let condition = if int_arm {
            kind_test(self, azro_ir::Kind::Int)
        } else {
            let static_test = kind_test(self, azro_ir::Kind::StrStatic);
            let built_test = kind_test(self, azro_ir::Kind::Str);
            self.compute(
                "t",
                Op::Binary {
                    op: BinaryOp::BOr,
                    lhs: static_test,
                    rhs: built_test,
                },
                span,
            )
        };
        let loc = self.lines.loc(span.start);
        let arm = self.fresh_label();
        let raise = self.fresh_label();
        let parameter = self.fresh_value("t");
        self.types.insert(parameter.clone(), Type::Dynamic);
        let pending = self.take(arm.clone());
        self.close(
            pending,
            Terminator::Br {
                cond: condition,
                then_edge: Edge {
                    target: arm.clone(),
                    args: vec![tested.clone()],
                },
                else_edge: Edge {
                    target: raise.clone(),
                    args: Vec::new(),
                },
                loc,
            },
        );
        self.current.params = vec![Param {
            name: parameter.clone(),
            ty: Type::Dynamic,
        }];
        // The arm that raises: the function is raising, its `err` block ends
        // the error return the lowering takes after R10.
        self.raising = true;
        self.blocks.push(azro_ir::Block {
            label: raise,
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RaiseType {
                op: code,
                lhs: tested.clone(),
                rhs: Some(boxed_right.clone()),
                loc,
            },
        });
        if int_arm {
            let unboxed =
                self.compute_typed("unbox.", Op::Unbox { operand: parameter }, Type::Int, span);
            Ok(Some(self.binary(op, unboxed, rhs.clone(), span)?))
        } else {
            Ok(Some(self.string_concatenation(
                parameter,
                boxed_right,
                span,
            )?))
        }
    }
    /// `a is b` and `a is not b`: `dyn.binop` with the code `AZOP_IS` or
    /// `AZOP_ISNOT` on the two boxes (AZ-0099, slice 4e), which the backend
    /// lowers through R34, the identity of two boxes: two handles name the
    /// same object when their slots hold the same reference at the call, and
    /// two values that carry no handle are the same when their words are.
    /// Each operand is a box: a scalar is boxed and the null value is its
    /// box. Inside a `mem explicit` function the form is refused by name, as
    /// a list construct is: the lowering calls a service of the runtime.
    pub(super) fn identity(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`is` on two boxes", "value of the managed heap"),
                span,
            ));
        }
        let lhs = self.element_box(left, script)?;
        let rhs = self.element_box(right, script)?;
        let code = if op == BinOp::Is {
            OperatorCode::Is
        } else {
            OperatorCode::IsNot
        };
        Ok(self.compute_typed("t", Op::DynBinop { op: code, lhs, rhs }, Type::Bool, span))
    }
    pub(super) fn expr(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let span = expr.span;
        match &expr.node {
            ExprKind::Int(value) => Ok(self.compute("k", Op::ConstInt(*value), span)),
            // A float literal is a value of the native entry (slice R1d), as
            // an int literal is; the verification keeps to its fragment.
            ExprKind::Float(value) if self.executable() => {
                Ok(self.compute("k", Op::ConstFloat(*value), span))
            }
            ExprKind::Bool(value) if self.executable() => {
                Ok(self.compute("k", Op::ConstBool(*value), span))
            }
            // A string literal is a value of the native entry (ABI 3.3): it
            // is returned, bound, or chosen by a branch.
            ExprKind::Str(text) if self.executable() => {
                Ok(self.compute("k", Op::ConstStr(text.clone()), span))
            }
            // `not x` is the negation of the truthiness of `x`: `beq` of the
            // condition and `false` (the verifier gives `bnot` an `int`
            // operand only, so the negation of a bool is a comparison).
            ExprKind::UnaryOp {
                op: UnaryOp::Not,
                operand,
            } if self.executable() => {
                let value = self.expr(operand, script)?;
                let truth = self.condition_of(value, operand.span)?;
                let no = self.compute("k", Op::ConstBool(false), span);
                Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::BEq,
                        lhs: truth,
                        rhs: no,
                    },
                    span,
                ))
            }
            ExprKind::UnaryOp {
                op: UnaryOp::BitNot,
                operand,
            } if self.executable() => {
                let value = self.expr(operand, script)?;
                let ty = self.type_of(&value);
                // A box the translation does not prove (AZ-0360): `dyn.unop`
                // with the code of `~`, decided by R11 at run time, in an
                // ordinary function alone (the decision (B-77)).
                if !self.explicit
                    && matches!(ty, Type::Dynamic | Type::Union(_))
                    && !self.unknown.contains(&value)
                {
                    return Ok(self.compute_typed(
                        "t",
                        Op::DynUnop {
                            op: OperatorCode::BitNot,
                            operand: value,
                        },
                        Type::Dynamic,
                        span,
                    ));
                }
                if ty != Type::Int && !self.unknown.contains(&value) {
                    return Err(Outside::new(
                        &format!("the operator `~` on {}", describe_type(&ty)),
                        span,
                    ));
                }
                Ok(self.compute(
                    "t",
                    Op::Unary {
                        op: IrUnaryOp::BNot,
                        operand: value,
                    },
                    span,
                ))
            }
            ExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } if self.executable() => self.if_expr(condition, then_expr, else_expr, span, script),
            ExprKind::Name(name) => self.name(name, span, script),
            ExprKind::UnaryOp {
                op: UnaryOp::Neg,
                operand,
            } => {
                // The negation of a literal is a literal, when it fits: an
                // int of the fragment, a float of the native entry.
                let literal = match (&operand.node, self.executable()) {
                    (ExprKind::Int(value), _) => value.checked_neg().map(Op::ConstInt),
                    (ExprKind::Float(value), true) => Some(Op::ConstFloat(-*value)),
                    _ => None,
                };
                if let Some(literal) = literal {
                    return Ok(self.compute("k", literal, span));
                }
                let operand = self.expr(operand, script)?;
                // A value of a type the unary `-` takes no instruction for
                // (a function value, a bool, a str, none) is refused by name,
                // as `~` above refuses its own, and not by the verifier of
                // the Typed IR once the instruction is built (AZ-0163: the
                // reduced case `-true` of the fuzz target of the front end).
                let ty = self.type_of(&operand);
                // A box the translation does not prove (AZ-0360): `dyn.unop`
                // with the code of `-`, decided by R11 at run time, in an
                // ordinary function alone (the decision (B-77)).
                if !self.explicit
                    && matches!(ty, Type::Dynamic | Type::Union(_))
                    && !self.unknown.contains(&operand)
                {
                    return Ok(self.compute_typed(
                        "t",
                        Op::DynUnop {
                            op: OperatorCode::Neg,
                            operand,
                        },
                        Type::Dynamic,
                        span,
                    ));
                }
                if !matches!(ty, Type::Int | Type::Float) && !self.unknown.contains(&operand) {
                    return Err(Outside::new(
                        &format!("the unary operator `-` on {}", describe_type(&ty)),
                        span,
                    ));
                }
                // The unary `-` of a float value is `fneg` (slice R1d).
                let op = if self.executable() && ty == Type::Float {
                    IrUnaryOp::FNeg
                } else {
                    IrUnaryOp::INeg
                };
                Ok(self.compute("t", Op::Unary { op, operand }, span))
            }
            // The null value (AZ-0170, the decision (564)): the constant,
            // which the lowering gives as the box `AZVK_NONE`.
            ExprKind::None if self.executable() => {
                // A null inside a `mem explicit` function is refused by name,
                // as a list construct is: the explicit domain holds owners and
                // references alone.
                if self.explicit {
                    return Err(Outside::new(
                        &managed_refusal("the null value", "value of the managed heap"),
                        expr.span,
                    ));
                }
                Ok(self.compute("k", Op::ConstNone, expr.span))
            }
            // `a ?? b`: a null test and never a truthiness.
            ExprKind::NullCoalesce { left, right } if self.executable() => {
                self.null_coalesce(left, right, expr.span, script)
            }
            // `x is null` and `x is not null`, the literal at one side: a
            // `kind.test` on the kind. Any other `is` operand keeps R34.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::Is | BinOp::IsNot),
                right,
            } if self.executable()
                && matches!(right.node, ExprKind::None) != matches!(left.node, ExprKind::None) =>
            {
                self.null_test(*op, left, right, expr.span, script)
            }
            ExprKind::BinOp { left, op, right }
                if self.executable() && matches!(op, BinOp::And | BinOp::Or) =>
            {
                self.logical(*op, left, right, span, script)
            }
            // `k in d` and `k not in d` on a dict the translation knows
            // (AZ-0099, slice 4d): `dict.has`.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::In | BinOp::NotIn),
                right,
            } if self.executable() => self.membership(*op, left, right, span, script),
            // `a is b` and `a is not b` (AZ-0099, slice 4e): `dyn.binop` with
            // the code `AZOP_IS` or `AZOP_ISNOT` on the two boxes, which the
            // backend lowers through R34.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::Is | BinOp::IsNot),
                right,
            } if self.executable() => self.identity(*op, left, right, span, script),
            ExprKind::BinOp { left, op, right } => {
                let lhs = self.expr(left, script)?;
                let rhs = self.expr(right, script)?;
                let value = self.binary(*op, lhs, rhs, span)?;
                self.division_edge(*op, self.lines.position(span.start), script);
                Ok(value)
            }
            // `a..b` (AZ-0066): the integers from `a` to `b` included, a list
            // built at run time; both operands are evaluated before the walk.
            ExprKind::Range { start, end } if self.executable() => {
                let first = self.expr(start, script)?;
                let last = self.expr(end, script)?;
                self.walk(first, last, 1, true, span)
            }
            ExprKind::Call { .. } => self.call(expr, script),
            // `x |> f(args)` and `x |> f` (AZ-0121, slice 2; AZ-0166): the
            // left operand becomes the first argument of the call,
            // `xs |> list.map(f)` being `list.map(xs, f)` and `x |> f` being
            // `f(x)`. The call is translated as it stands, after its left
            // operand, so it is refused as that call is.
            ExprKind::Pipeline {
                input,
                callee,
                extra_args,
            } if self.executable() => self.pipeline(input, callee, extra_args, span, script),
            // A lambda without captures (AZ-0066, slice 1): a function of the
            // module, named through `fn.ref`.
            ExprKind::Lambda { params, body } if self.executable() => {
                self.lambda(params, body, span, script)
            }
            // A list literal (AZ-0099, slice 4b): the boxes of its elements,
            // then `list.new`, which builds the list on the managed heap.
            ExprKind::List(items) if self.executable() => self.list_literal(items, span, script),
            // A tuple literal (AZ-0159): the boxes of its elements, then
            // `tuple.new`, which builds the tuple once on the managed heap.
            ExprKind::Tuple(items) if self.executable() => self.tuple_literal(items, span, script),
            // A dict literal (AZ-0099, slice 4d): the boxes of its keys and of
            // its values, then `dict.new`.
            ExprKind::Dict(entries) if self.executable() => {
                self.dict_literal(entries, span, script)
            }
            // The read by an index or by a key, `xs[i]` or `d[k]`: `list.get`
            // or `dict.get`, by what the translation knows the object to be.
            ExprKind::Index { object, index } if self.executable() => {
                self.collection_index(object, index, span, script)
            }
            // The attribute of a dict as a key, `d.name` (AZ-0099, slice 4d):
            // `d["name"]` through `dict.get`; the attribute of an instance,
            // `p.name` (AZ-0158), through `instance.get`; on anything else
            // the field access stays outside the subset.
            ExprKind::Attr { object, field } if self.executable() => {
                // `math.sqrt` or `math.pi` as a value (AZ-0121): the native
                // path calls the names of a module and binds no value to
                // them.
                if let ExprKind::Name(object) = &object.node
                    && !self.env.contains_key(object)
                    && let Some(Imported::Module(module)) = self.imports.get(object.as_str())
                {
                    return Err(Outside::new(
                        &format!(
                            "`{object}.{field}`, an attribute of the module `{module}`: the native \
                             path calls its names ({}) and gives no value to a module or to its \
                             functions",
                            module_calls(module, object.as_str())
                        ),
                        span,
                    ));
                }
                // The same through a module binding of a unit of the program
                // (AZ-0306).
                if let ExprKind::Name(object) = &object.node
                    && !self.env.contains_key(object)
                    && let Some(unit) = self.unit_module(object.as_str())
                {
                    return Err(self.unit_attribute(unit, object.as_str(), field, span));
                }
                self.attribute(object, field, span, script)
            }
            ExprKind::Slice {
                object,
                start,
                end,
                step,
            } => {
                // A slice of a `str` literal with literal bounds cannot fail
                // and costs one `const.str` (LANGUAGE_TRANSFORM, section 3).
                // Every other slice of the native entry is the slice of a
                // list (AZ-0066), a new list built at run time; the other
                // slices and the slices of the verification stay outside the
                // fragment, with the refusal of today.
                match fold_str_slice(object, start.as_deref(), end.as_deref(), step.as_deref()) {
                    Some(text) => Ok(self.compute("k", Op::ConstStr(text), span)),
                    // A tuple does not support slicing (AZ-0159): refused by
                    // name before the object is evaluated.
                    None if self.executable() && self.is_tuple(object) => {
                        Err(Outside::new("a slice of a tuple", object.span))
                    }
                    None if self.executable() => {
                        // A slice of a string the translation knows is
                        // `str.slice` (AZ-0164); anything else is a list.
                        let value = self.expr(object, script)?;
                        if self.is_string(&value) || self.type_of(&value) == Type::Str {
                            self.string_slice(
                                &value,
                                start.as_deref(),
                                end.as_deref(),
                                step.as_deref(),
                                span,
                                script,
                            )
                        } else {
                            self.list_slice_value(
                                object,
                                value,
                                start.as_deref(),
                                end.as_deref(),
                                step.as_deref(),
                                span,
                                script,
                            )
                        }
                    }
                    None => Err(Outside::new(&describe_expr(expr), span)),
                }
            }
            // `*o` or `*r` (AZ-0145, section 1.4): a read of the element of an
            // owner, directly, or through a reference. The operand is the name
            // of an owner or of a reference local; the read is a use of that
            // local in the facts, through which the analysis places the
            // release after the last use. The read raises nothing.
            ExprKind::Deref(inner) if self.executable() => {
                if !self.explicit {
                    return Err(mem_exit(describe_explicit_expr(expr), span));
                }
                let ExprKind::Name(name) = &inner.node else {
                    return Err(Outside::new(
                        "`*p` where `p` is not the name of an owner or of a reference",
                        inner.span,
                    ));
                };
                let pointer = if self.is_owner(name) {
                    self.owner_value(name, inner.span, script)?
                } else if self.references.contains(name) {
                    self.name(name, inner.span, script)?
                } else {
                    return Err(Outside::new(
                        &format!(
                            "`*{name}`, where `{name}` is neither an owner nor a reference of the explicit memory domain"
                        ),
                        inner.span,
                    ));
                };
                let element = match self.type_of(&pointer) {
                    Type::Own { element, .. } | Type::Ref { element } => *element,
                    _ => unreachable!("a reference local holds a reference"),
                };
                Ok(self.compute_typed("t", Op::MemBlockRead { pointer }, element, span))
            }
            // A borrow and an allocation are written only as the value that
            // binds a reference local or initializes an owner (D-W1); the
            // statement decides them.
            ExprKind::Borrow { .. } | ExprKind::Alloc { .. } if self.executable() => {
                Err(if self.explicit {
                    Outside::new(
                        &format!(
                            "{}, outside the binding of a reference local (`let r = &o`) or the initialization of an owner",
                            describe_explicit_expr(expr)
                        ),
                        span,
                    )
                } else {
                    mem_exit(describe_explicit_expr(expr), span)
                })
            }
            // An interpolated string (AZ-0161): built at run time from its
            // parts, in `translate/interpolation.rs`.
            ExprKind::InterpStr(parts) if self.executable() => {
                self.interpolation(parts, span, script)
            }
            _ => Err(Outside::new(&describe_expr(expr), span)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use azro_ast::StmtKind;

    /// `fn f(x: int) -> int:\n    return <expr>\n`: `x` is a name a bound can
    /// name.
    fn source(expr: &str) -> String {
        format!("fn f(x: int) -> int:\n    return {expr}\n")
    }

    /// The text the fold gives to the slice that the one function of `source`
    /// returns.
    fn folded(source: &str) -> Option<String> {
        let module = azro_parser::parse(source).expect("the source parses");
        let def = &module.functions()[0].def;
        let Some(stmt) = def.body.first() else {
            panic!("the body of the function is one statement: {source}");
        };
        let StmtKind::Return(Some(expr)) = &stmt.node else {
            panic!("the statement is a `return` with a value: {source}");
        };
        let ExprKind::Slice {
            object,
            start,
            end,
            step,
        } = &expr.node
        else {
            panic!("the value returned is a slice: {source}");
        };
        fold_str_slice(object, start.as_deref(), end.as_deref(), step.as_deref())
    }

    #[test]
    fn a_slice_of_a_str_literal_follows_the_interpreter() {
        // The three first cases are the corpus case `slice_string` of the
        // interpreter (its recorded output); the unit is the scalar value.
        let cases = [
            ("\"héllo\"[1:3]", Some("él")),
            ("\"héllo\"[-3:]", Some("llo")),
            ("\"héllo\"[::-1]", Some("olléh")),
            ("\"\"[1:]", Some("")),
            ("\"héllo\"[:]", Some("héllo")),
            ("\"héllo\"[::2]", Some("hlo")),
            ("\"héllo\"[4:1:-1]", Some("oll")),
            ("\"héllo\"[3:1]", Some("")),
            ("\"héllo\"[10:20]", Some("")),
            ("\"a😀b\"[::-1]", Some("b😀a")),
        ];
        for (expr, expected) in cases {
            assert_eq!(folded(&source(expr)), expected.map(str::to_owned), "{expr}");
        }
    }

    #[test]
    fn a_slice_the_interpreter_refuses_is_not_folded() {
        // A step of 0 raises `value error: slice step cannot be zero`.
        for expr in ["\"héllo\"[::0]", "\"héllo\"[1:3:0]"] {
            assert_eq!(folded(&source(expr)), None, "{expr}");
        }
    }

    #[test]
    fn a_slice_that_is_not_all_literal_is_not_folded() {
        for expr in [
            "\"héllo\"[x:3]",
            "\"héllo\"[1:x]",
            "\"héllo\"[::x]",
            "\"héllo\"[1 + 1:3]",
            "\"héllo\"[x * 2:]",
            "\"héllo\"[true:2]",
            "\"héllo\"[1.0:2]",
            "x[1:2]",
            "[1, 2][0:1]",
            "5[0:1]",
            "(\"a\" + \"b\")[0:1]",
        ] {
            assert_eq!(folded(&source(expr)), None, "{expr}");
        }
    }

    #[test]
    fn the_walk_stops_when_the_next_index_overflows() {
        // `1 + step` does not fit in the 64-bit signed integer: the walk
        // gives the index 1 and stops.
        let source = source("\"héllo\"[1:3:9223372036854775807]");
        assert_eq!(folded(&source), Some("é".to_owned()));
    }

    #[test]
    fn a_negation_that_does_not_fit_is_not_a_literal() {
        let span = Span::new(0, 0);
        let text = Expr::new(ExprKind::Str("abc".to_owned()), span);
        let negated = |value| {
            Expr::new(
                ExprKind::UnaryOp {
                    op: UnaryOp::Neg,
                    operand: Box::new(Expr::new(ExprKind::Int(value), span)),
                },
                span,
            )
        };
        // The negation that fits is the literal: the string is reversed.
        assert_eq!(
            fold_str_slice(&text, None, None, Some(&negated(1))),
            Some("cba".to_owned())
        );
        // `-(-9223372036854775808)` does not fit: the step is not a literal,
        // and the slice is not folded.
        assert_eq!(int_literal(&negated(i64::MIN)), None);
        assert_eq!(
            fold_str_slice(&text, None, None, Some(&negated(i64::MIN))),
            None
        );
    }
}
