//! The slice of a list (AZ-0066): a new list built at run time from the
//! bounds settled on its length (`list_slice_value`, `slice_bound`,
//! `slice_walk`, `slice_settled`, `slice_clamp`), with the bounds as the
//! interpreter computes them ([`slice_bounds`]), shared with the fold of a
//! slice of a `str` literal. The step of a slice is decided by `slice_step`.
//! It hands these methods and `slice_bounds` to the translation; it reads the
//! types, the lists and the constants of `Builder`.

use azro_ast::{Expr, Span};
use azro_ir::{BinaryOp, Edge, Op, Param, Terminator, Type, ValueId};

use super::{Builder, Outside, Script, describe_type, nullable};

/// The first index and the exclusive stop of a slice of `n` elements for a
/// step that is not 0, as the interpreter computes them (`slice_bounds`,
/// interp:777-795): an omitted start is 0 or `n - 1`, an omitted end is `n`
/// or `-1`; a negative bound counts from the end, then is clamped to `0..=n`
/// for a positive step and to `-1..=n - 1` for a negative one. No bound
/// raises.
pub(super) fn slice_bounds(n: i64, start: Option<i64>, end: Option<i64>, step: i64) -> (i64, i64) {
    let (low, high) = if step > 0 { (0, n) } else { (-1, n - 1) };
    let clamp = |bound: i64| {
        // No overflow: `bound` is negative and `n` is a length.
        let bound = if bound < 0 { bound + n } else { bound };
        bound.clamp(low, high)
    };
    let first = match start {
        Some(bound) => clamp(bound),
        None if step > 0 => 0,
        None => n - 1,
    };
    let stop = match end {
        Some(bound) => clamp(bound),
        None if step > 0 => n,
        None => -1,
    };
    (first, stop)
}

impl<'a> Builder<'a> {
    /// `xs[a:b]` and `xs[a:b:step]` on a list the translation knows
    /// (AZ-0066): a NEW list, never a view, that [`Self::slice_walk`] builds
    /// at run time. The operand, then each written bound, is evaluated once,
    /// in source order. The operand is a value the translation knows to be a
    /// list: on anything else the slice is refused by name, since no service
    /// of the runtime answers the slicing error of another kind of value. The
    /// step is a non-zero integer literal, as the step of `range(a, b, step)`
    /// is: its sign decides the walk. A step of zero raises at run time, after
    /// the bounds were read (`slice_step`, the decision (500)).
    /// The slice of a list on an operand already evaluated once, as the index
    /// of a string the translation knows and a list are told apart after one
    /// evaluation of the object (AZ-0164): the bounds are read before the
    /// step is decided and a step of zero raises at run time (`slice_step`,
    /// the decision (500)).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn list_slice_value(
        &mut self,
        object: &Expr,
        list: ValueId,
        start: Option<&Expr>,
        end: Option<&Expr>,
        step: Option<&Expr>,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a slice of a list", span)?;
        if !self.is_list(&list) {
            let construct = if self.is_dict(&list) {
                "a slice of a dict".to_owned()
            } else if self.is_string(&list) || self.type_of(&list) == Type::Str {
                "a slice of a `str` value, which builds a string at run time".to_owned()
            } else if self.is_box(&list) {
                "a slice of a value the translation does not know to be a list".to_owned()
            } else {
                format!("a slice of {}", describe_type(&self.type_of(&list)))
            };
            return Err(Outside::new(&construct, object.span));
        }
        // The bounds are read before the step is decided: a step of zero
        // raises after they were evaluated (the decision (500)).
        let start = match start {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let end = match end {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let step = self.slice_step(step)?;
        if self.dead {
            // The path ended with the raise: the block that follows is dead
            // code, and its value is a placeholder nothing reads.
            return Ok(self.compute("k", Op::ConstNone, span));
        }
        Ok(self.slice_walk(&list, start, end, step, span))
    }
    /// A written bound of a slice as an `int`: the rule of an operand of a
    /// range ([`Self::int_operand`]), an `int` as it is, 0 or 1 for a `bool`
    /// and any other value unboxed through R16, which raises the recorded
    /// `type error: expected int, got <kind>`. A `str`, the null value and a
    /// function are refused by name, as the rule of the subset asks.
    pub(super) fn slice_bound(
        &mut self,
        bound: &Expr,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.expr(bound, script)?;
        let ty = self.type_of(&value);
        // A value of a nullable type that no test narrowed (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, bound.span) {
            return Err(outside);
        }
        if matches!(ty, Type::Str | Type::None | Type::Function) {
            return Err(Outside::new(
                &format!(
                    "a slice whose bound is {}, where a bound is an `int`",
                    describe_type(&ty)
                ),
                bound.span,
            ));
        }
        self.int_operand(value, bound.span)
    }
    /// The walk of a slice of the list `list` (AZ-0066), from the written
    /// bounds (already `int` values, `None` when omitted) and a non-zero
    /// constant `step`. The bounds are settled on the length `n` of the list,
    /// read once through R24, as the language computes them (`slice_bounds`):
    /// a negative bound counts from the end, then is clamped to `0..=n` for a
    /// positive step and to `-1..=n-1` for a negative one; an omitted start
    /// is 0 or `n - 1`, an omitted end is `n` or `-1`. No bound raises. The
    /// result is one `list.new` of no element; the body reads `list[i]`
    /// through R25 and appends the box through R27, then steps. An index the
    /// body reads is in `0..n`, so R25 raises nothing there. A step of more
    /// than one ends the walk when its increment wraps, so a wrapped index is
    /// never compared nor read.
    fn slice_walk(
        &mut self,
        list: &ValueId,
        start: Option<ValueId>,
        end: Option<ValueId>,
        step: i64,
        span: Span,
    ) -> ValueId {
        let n = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
        let (first, stop) = self.slice_settled(n, start, end, step, span);
        let ascending = step > 0;
        let result = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(result.clone());
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let step_value = self.compute("k", Op::ConstInt(step), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![first],
            loc,
        });
        self.start(head.clone());
        let index = self.fresh_value("i");
        self.types.insert(index.clone(), Type::Int);
        self.current.params = vec![Param {
            name: index.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: if ascending {
                    BinaryOp::ILt
                } else {
                    BinaryOp::IGt
                },
                lhs: index.clone(),
                rhs: stop,
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond: inside,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: last.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(body);
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: result.clone(),
                value: element,
            },
            span,
        );
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index.clone(),
                rhs: step_value,
            },
            Type::Int,
            span,
        );
        let out = Edge {
            target: last.clone(),
            args: Vec::new(),
        };
        let back = Edge {
            target: head.clone(),
            args: vec![next.clone()],
        };
        // An index of the body is in `0..n`, so a step of one or minus one
        // cannot wrap there.
        if step != 1 && step != -1 {
            let wrapped = self.compute_typed(
                "t",
                Op::Binary {
                    op: if ascending {
                        BinaryOp::ILt
                    } else {
                        BinaryOp::IGt
                    },
                    lhs: next,
                    rhs: index,
                },
                Type::Bool,
                span,
            );
            self.terminate(Terminator::Br {
                cond: wrapped,
                then_edge: out,
                else_edge: back,
                loc,
            });
        } else {
            self.terminate(Terminator::Jump {
                target: head,
                args: vec![next],
                loc,
            });
        }
        self.start(last);
        result
    }
    /// The inclusive first index and the exclusive stop of a slice on the
    /// length `n` of its operand, from the written bounds (already `int`
    /// values, `None` when omitted) and a non-zero constant `step`, as the
    /// language computes them (`slice_bounds`): a negative bound counts from
    /// the end, then is clamped to `0..=n` for a positive step and to
    /// `-1..=n-1` for a negative one; an omitted start is 0 or `n - 1`, an
    /// omitted end is `n` or `-1`. No bound raises. The walk of the list
    /// slice and the `str.slice` of a string share it.
    pub(super) fn slice_settled(
        &mut self,
        n: ValueId,
        start: Option<ValueId>,
        end: Option<ValueId>,
        step: i64,
        span: Span,
    ) -> (ValueId, ValueId) {
        let ascending = step > 0;
        // The clamp range of a written bound: `0..=n` for a positive step,
        // `-1..=n-1` for a negative one.
        let (low, high) = if ascending {
            (0, n.clone())
        } else {
            let one = self.compute("k", Op::ConstInt(1), span);
            let last = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ISub,
                    lhs: n.clone(),
                    rhs: one,
                },
                Type::Int,
                span,
            );
            (-1, last)
        };
        // The inclusive first index and the exclusive stop: an omitted start
        // is 0 or the last index, an omitted end is `n` or `-1`.
        let first = match start {
            Some(bound) => self.slice_clamp(bound, &n, low, high.clone(), span),
            None if ascending => self.compute("k", Op::ConstInt(0), span),
            None => high.clone(),
        };
        let stop = match end {
            Some(bound) => self.slice_clamp(bound, &n, low, high, span),
            None if ascending => n,
            None => self.compute("k", Op::ConstInt(-1), span),
        };
        (first, stop)
    }
    /// A written bound of a slice on the length `n` of its list: a negative
    /// bound counts from the end (`bound + n`, which cannot wrap since the
    /// bound is negative and `n` a length; a bound that is a non-negative
    /// constant is taken as it is), and the result is clamped to
    /// `low..=high`. Each choice is a branch into the block that receives the
    /// chosen `int`.
    fn slice_clamp(
        &mut self,
        bound: ValueId,
        n: &ValueId,
        low: i64,
        high: ValueId,
        span: Span,
    ) -> ValueId {
        let from_end = if self.constants.get(&bound).is_some_and(|value| *value >= 0) {
            bound
        } else {
            let zero = self.compute("k", Op::ConstInt(0), span);
            let negative = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ILt,
                    lhs: bound.clone(),
                    rhs: zero,
                },
                Type::Bool,
                span,
            );
            let shifted = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: bound.clone(),
                    rhs: n.clone(),
                },
                Type::Int,
                span,
            );
            self.choose_int(negative, shifted, bound, span)
        };
        let low_value = self.compute("k", Op::ConstInt(low), span);
        let below = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: from_end.clone(),
                rhs: low_value.clone(),
            },
            Type::Bool,
            span,
        );
        let raised = self.choose_int(below, low_value, from_end, span);
        let above = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IGt,
                lhs: raised.clone(),
                rhs: high.clone(),
            },
            Type::Bool,
            span,
        );
        self.choose_int(above, high, raised, span)
    }
}
