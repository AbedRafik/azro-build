//! The condition of a control-flow construct and the box of a value: the truthiness of a value
//! (`condition`, `condition_of`), the short-circuit `and` and `or` (`logical`), the null test and
//! `??` (`null_test`, `null_coalesce`), the box of a value of the union of two types (`boxed`,
//! `boxed_as`, `box_of`, `is_box`) and the choice between two values (`choose_int`). It hands these
//! methods to the translation; it reads the types, the unknown values, the built strings and the
//! flags of `Builder`.

use azro_ast::{BinOp, Expr, ExprKind, Span};
use azro_ir::{BinaryOp, Edge, Instruction, Op, Param, Terminator, Type, ValueId};

use super::{Builder, Outside, Script, describe_type, managed_refusal, nullable, raises, union_of};

impl<'a> Builder<'a> {
    /// Whether `value` is a box already.
    pub(super) fn is_box(&self, value: &ValueId) -> bool {
        // A function value is a box too (AZ-0066): the print and the list
        // literal take it as one.
        matches!(
            self.type_of(value),
            Type::Dynamic | Type::Union(_) | Type::Function
        )
    }
    /// The condition of a control-flow construct of the native entry: a
    /// `bool` as is, an `int` or a `str` through `truthy`, as the interpreter
    /// decides truthiness; a value of another type is outside the subset.
    pub(super) fn condition(
        &mut self,
        expr: &Expr,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        // A condition of a nullable type that no test narrowed is refused by
        // name (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, expr.span) {
            return Err(outside);
        }
        // The verification keeps the value of the condition as it is.
        if self.results.is_none() {
            return Ok(value);
        }
        self.condition_of(value, expr.span)
    }
    /// `a and b` or `a or b` (the native entry): the left operand decides,
    /// and the right one is evaluated only when it gives the result, as the
    /// interpreter does. The value is one of the operands: the scalar of
    /// their common type when they have one, and a box of the union of
    /// their two types otherwise (the fixture `logic_short_circuit`).
    pub(super) fn logical(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let lhs = self.expr(left, script)?;
        // The condition of the left operand: `false` for the null box, which
        // is never truthy (R15; `condition_of` decides it once).
        let cond = self.condition_of(lhs.clone(), left.span)?;
        // The null value is its box (AZ-0170), false-y.
        let null_left = self.type_of(&lhs) == Type::None;
        let lhs = if null_left {
            self.boxed(&lhs, left.span)
        } else {
            lhs
        };
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let right_label = self.fresh_label();
        let short_label = self.fresh_label();
        let end = self.fresh_label();
        let (then_label, else_label) = if matches!(op, BinOp::And) {
            (right_label.clone(), short_label.clone())
        } else {
            (short_label.clone(), right_label.clone())
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_label,
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_label,
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(right_label);
        let rhs = self.expr(right, script)?;
        // The null value on the right is its box too.
        let null_right = self.type_of(&rhs) == Type::None;
        let rhs = if null_right {
            self.boxed(&rhs, right.span)
        } else {
            rhs
        };
        // A function value is no operand of a logical operator either: the
        // left one is refused by `condition_of`, and the right one by name
        // here, as beside a binary operator, and not by the verifier of the
        // Typed IR once the side is boxed (AZ-0163: `x or f`, the reduced
        // case of the fuzz target of the front end).
        if self.type_of(&rhs) == Type::Function {
            return Err(Outside::new(
                &format!(
                    "the operator `{}` on {}",
                    crate::op_name(op),
                    describe_type(&Type::Function)
                ),
                span,
            ));
        }
        let lhs_unknown = self.unknown.contains(&lhs);
        let rhs_unknown = self.unknown.contains(&rhs);
        let lhs_ty = self.type_of(&lhs);
        let rhs_ty = self.type_of(&rhs);
        let same = !lhs_unknown && !rhs_unknown && lhs_ty == rhs_ty;
        // The null value enters as its box: the paths give two boxes of two
        // kinds, and the result is a box (AZ-0170).
        let ty = if same {
            lhs_ty.clone()
        } else if lhs_unknown || rhs_unknown || null_left || null_right {
            Type::Dynamic
        } else {
            union_of(
                &[lhs_ty.clone(), rhs_ty.clone()],
                "a logical operator on a boxed value",
            )
            .map_err(|mut outside| {
                outside.span = span;
                outside
            })?
        };
        let right_arg = if same || null_right {
            rhs.clone()
        } else {
            self.boxed_as(&rhs, ty.clone(), right.span)
        };
        let after_right = self.fresh_label();
        let right_tail = self.take(after_right);
        let right_events = script.cut(mark);
        self.start(short_label);
        let short_arg = if same || null_left {
            lhs.clone()
        } else {
            self.boxed_as(&lhs, ty.clone(), left.span)
        };
        let after_short = self.fresh_label();
        let short_tail = self.take(after_short);
        let short_events = script.cut(mark);
        let value = self.fresh_value("v");
        self.types.insert(value.clone(), ty.clone());
        if lhs_unknown || rhs_unknown {
            self.unknown.insert(value.clone());
        }
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(right_tail, jump(vec![right_arg]));
        self.close(short_tail, jump(vec![short_arg]));
        self.start(end);
        self.current.params = vec![Param {
            name: value.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, right_events, short_events, Vec::new(), at);
        Ok(value)
    }
    pub(super) fn condition_of(&mut self, value: ValueId, span: Span) -> Result<ValueId, Outside> {
        match self.type_of(&value) {
            Type::Bool => Ok(value),
            Type::Int => {
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            // The null box is never truthy (R15): its condition is `false`
            // (AZ-0170).
            Type::None => Ok(self.compute("k", Op::ConstBool(false), span)),
            // The truthiness of a `str` is `len != 0`: an empty string is
            // false (AZ-0213, the decision (571)); `not`, `and` and `or` take
            // this condition, computed here alone. A `str` constant held in
            // the function is the borrowed pair the lowering decides through
            // one `truthy`. Any other `str` (a parameter, a block parameter,
            // a call result, a string built at run time) is its box: its
            // length goes through `str.len` (R54), a raising row; `truthy`
            // raises nothing, so the box never goes through it. Inside a
            // `mem explicit` function that read is refused by name, as `len`.
            Type::Str if self.is_str_constant(&value) => {
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            Type::Str => {
                let length = self.string_len(&value, span)?;
                let zero = self.compute("k", Op::ConstInt(0), span);
                Ok(self.compute_typed(
                    "t",
                    Op::Binary {
                        op: BinaryOp::INe,
                        lhs: length,
                        rhs: zero,
                    },
                    Type::Bool,
                    span,
                ))
            }
            Type::Dynamic if self.unknown.contains(&value) => {
                // Open in a provisional pass; the final pass decides.
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            // A box the translation does not prove (AZ-0360; R15): the
            // service decides at run time by the kind of the box, in an
            // ordinary function alone (the decision (B-77)).
            Type::Dynamic if !self.explicit => {
                Ok(self.compute_typed("t", Op::DynTruthy { operand: value }, Type::Bool, span))
            }
            // A value of a union type is a box every kind of whose members
            // R15 tests: the same service. A
            // nullable union that no test narrowed keeps the refusal of the
            // nullables.
            Type::Union(_) if !self.explicit => {
                if let Some(outside) = nullable::refusal(self, &value, span) {
                    return Err(outside);
                }
                Ok(self.compute_typed("t", Op::DynTruthy { operand: value }, Type::Bool, span))
            }
            ty => Err(Outside::new(
                &format!(
                    "a condition that is {}, where a condition is an `int`, a `bool` or a `str`",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }
    pub(super) fn boxed_as(&mut self, value: &ValueId, ty: Type, span: Span) -> ValueId {
        let (boxed, instruction) = self.box_of(value, ty, span);
        self.current.instrs.push(instruction);
        boxed
    }
    /// The box of `value` written with the type `ty`: its result and its
    /// instruction, which the caller emits where it belongs. The open block
    /// for `boxed_as`; the block of the arm itself for a conditional
    /// expression, whose arms are both closed by the time their common type
    /// is known (AZ-0140; F3 of VERIFY-51: a box emitted into the open block
    /// there was lost, and the edge passed a value nothing defined).
    pub(super) fn box_of(
        &mut self,
        value: &ValueId,
        ty: Type,
        span: Span,
    ) -> (ValueId, Instruction) {
        let boxed = self.fresh_value("t");
        self.types.insert(boxed.clone(), ty.clone());
        let op = Op::Box {
            operand: value.clone(),
        };
        self.raising |= raises(&op);
        let instruction = Instruction {
            result: Some(boxed.clone()),
            ty: Some(ty),
            op,
            loc: self.lines.loc(span.start),
        };
        (boxed, instruction)
    }
    /// `%b = box %v -> dynamic`: the box of a value which is not one. The
    /// written result type selects the lowering (R1).
    pub(super) fn boxed(&mut self, value: &ValueId, span: Span) -> ValueId {
        let boxed = self.fresh_value("t");
        self.types.insert(boxed.clone(), Type::Dynamic);
        self.emit(
            Some(boxed.clone()),
            Some(Type::Dynamic),
            Op::Box {
                operand: value.clone(),
            },
            span,
        );
        boxed
    }
    /// `x is null` and `x is not null`, the literal at one side (AZ-0170,
    /// the decision (564)): a `kind.test` on the kind `AZVK_NONE` of the box
    /// of the other operand, negated by `is not`. Any other `is` keeps R34
    /// ([`Self::identity`]). Inside a `mem explicit` function the form is
    /// refused by name, as `is` on two boxes is.
    pub(super) fn null_test(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`is null`", "value of the managed heap"),
                span,
            ));
        }
        let other = if matches!(right.node, ExprKind::None) {
            left
        } else {
            right
        };
        let operand = self.element_box(other, script)?;
        let test = self.compute_typed(
            "t",
            Op::KindTest {
                operand,
                kind: azro_ir::Kind::None,
            },
            Type::Bool,
            span,
        );
        if op == BinOp::Is {
            return Ok(test);
        }
        // The negation of a bool is a comparison with `false`, as `not x` is.
        let no = self.compute("k", Op::ConstBool(false), span);
        Ok(self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::BEq,
                lhs: test,
                rhs: no,
            },
            span,
        ))
    }
    /// `a ?? b` (AZ-0170, the decision (564)): a null test and never a
    /// truthiness. A left operand whose type is known and is neither the null
    /// value nor a box is the result, without a test. Otherwise `kind.test`
    /// on the box of the left value branches: the right operand is evaluated
    /// on the path of the null alone, and the two paths give their boxes to
    /// the block of the end, as a logical operator does ([`Self::logical`]).
    pub(super) fn null_coalesce(
        &mut self,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`??` on a box", "value of the managed heap"),
                span,
            ));
        }
        let value = self.expr(left, script)?;
        let lhs_unknown = self.unknown.contains(&value);
        // The null is certain on the path (AZ-0208): a left operand of type
        // `none` is the null value, and `??` is its right operand, typed as
        // that operand is.
        if !lhs_unknown && self.type_of(&value) == Type::None {
            return self.expr(right, script);
        }
        // A left operand of a nullable type `T?` narrows on the path that is
        // not the null: an `unbox` to `T` (AZ-0208).
        let narrowed = if lhs_unknown {
            None
        } else {
            nullable::member_of(&self.type_of(&value))
        };
        let null_or_box = matches!(
            self.type_of(&value),
            Type::None | Type::Dynamic | Type::Union(_)
        );
        if !lhs_unknown && !null_or_box {
            return Ok(value);
        }
        let lhs = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, left.span)
        };
        let test = self.compute_typed(
            "t",
            Op::KindTest {
                operand: lhs.clone(),
                kind: azro_ir::Kind::None,
            },
            Type::Bool,
            span,
        );
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".coalesce");
        script.local(&cond_local, at);
        let right_label = self.fresh_label();
        let short_label = self.fresh_label();
        let end = self.fresh_label();
        self.terminate(Terminator::Br {
            cond: test,
            then_edge: Edge {
                target: right_label.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: short_label.clone(),
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(right_label);
        let rhs = self.expr(right, script)?;
        let rhs_unknown = self.unknown.contains(&rhs);
        // The right operand stays a scalar when it is `T`: the end block
        // takes an `int`, with the `unbox` of the other path.
        let typed = narrowed.is_some() && !rhs_unknown && Some(self.type_of(&rhs)) == narrowed;
        let rhs = if self.is_box(&rhs) || typed {
            rhs
        } else {
            self.boxed(&rhs, right.span)
        };
        let after_right = self.fresh_label();
        let right_tail = self.take(after_right);
        let right_events = script.cut(mark);
        self.start(short_label);
        // The path that is not the null gives the member `T` (AZ-0208).
        let unboxed = narrowed.clone().map(|member| {
            self.compute_typed(
                "unbox.",
                Op::Unbox {
                    operand: lhs.clone(),
                },
                member,
                span,
            )
        });
        let after_short = self.fresh_label();
        let short_tail = self.take(after_short);
        let short_events = script.cut(mark);
        let merged = self.fresh_value("v");
        let ty = if typed {
            self.type_of(&rhs)
        } else {
            Type::Dynamic
        };
        self.types.insert(merged.clone(), ty.clone());
        if lhs_unknown || rhs_unknown {
            self.unknown.insert(merged.clone());
        }
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(right_tail, jump(vec![rhs]));
        self.close(short_tail, jump(vec![unboxed.unwrap_or(lhs)]));
        self.start(end);
        self.current.params = vec![Param {
            name: merged.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, right_events, short_events, Vec::new(), at);
        Ok(merged)
    }
    /// The `int` chosen by a `bool`: `then_value` when `condition` holds and
    /// `else_value` otherwise, through a branch into the block that receives
    /// the chosen value (the lowering has no `select`). The two values are
    /// computed before the branch: neither raises.
    pub(super) fn choose_int(
        &mut self,
        condition: ValueId,
        then_value: ValueId,
        else_value: ValueId,
        span: Span,
    ) -> ValueId {
        let loc = self.lines.loc(span.start);
        let yes = self.fresh_label();
        let no = self.fresh_label();
        let end = self.fresh_label();
        let chosen = self.fresh_value("t");
        self.types.insert(chosen.clone(), Type::Int);
        self.terminate(Terminator::Br {
            cond: condition,
            then_edge: Edge {
                target: yes.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: no.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(yes);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![then_value],
            loc,
        });
        self.start(no);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![else_value],
            loc,
        });
        self.start(end);
        self.current.params = vec![Param {
            name: chosen.clone(),
            ty: Type::Int,
        }];
        chosen
    }
}
