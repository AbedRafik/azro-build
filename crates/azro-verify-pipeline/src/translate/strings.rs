//! The services of a string the translation builds (AZ-0164): the index,
//! the slice, the repetition with `*` and `len`, as the Typed IR forms the
//! backend lowers to R52 to R55. The unit of every one is the Unicode scalar
//! value.
//!
//! The operand is a string the translation knows ([`Builder::is_string`]): a
//! literal, a concatenation, a `value.text`, a slice, a repetition, or a
//! parameter annotated `str`, the set the string plan admits. Each form is
//! refused by name inside a `mem explicit` function, which creates a managed
//! object (E-MEM-MANAGED), as the concatenation is. The index of a box of
//! unstated kind follows the rule of a list today: admitted by the
//! translation and read at run time by the lowering's dispatch on the kind
//! byte; a slice of a box of unstated kind is refused by name, as the slice
//! of such a box is for a list.

use azro_ast::{Expr, Span};
use azro_ir::{Op, Type, ValueId};

use super::{Builder, Outside, Script, mem_managed};

/// The refusal of a step that is not an integer literal, as for the slice of
/// a list (`Builder::list_slice`): the native path decides the walk from a
/// constant step. A step of zero is a literal, and the slice of a string
/// takes it as the slice of a list does: the error 9 is raised at run time.
const STEP_NOT_LITERAL: &str = "a slice whose step is not an integer literal: the native path \
                                decides the walk from a constant step";

impl Builder<'_> {
    /// The operand of the string forms as a box: a `str` value boxed there,
    /// a built string as it is.
    fn string_box(&mut self, string: &ValueId, span: Span) -> ValueId {
        if self.type_of(string) == Type::Str {
            self.boxed_as(string, Type::Dynamic, span)
        } else {
            string.clone()
        }
    }

    /// `len(s)` of a string the translation knows: `str.len` through R54,
    /// the count of scalar values.
    pub(super) fn string_len(&mut self, string: &ValueId, span: Span) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("`len` of a string", span));
        }
        let string = self.string_box(string, span);
        Ok(self.compute_typed("t", Op::StrLen { string }, Type::Int, span))
    }

    /// `s[i]` of a string the translation knows: the index as an `int` (0 or 1
    /// for a `bool`, any other value unboxed through R16, which raises the
    /// recorded type error, as the index of a list), then `str.get` through
    /// R52, whose result is a built string.
    pub(super) fn string_index(
        &mut self,
        string: &ValueId,
        index: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("an index of a string", span));
        }
        let read = self.expr(index, script)?;
        let index = self.int_operand(read, index.span)?;
        let string = self.string_box(string, span);
        let result = self.compute_typed("t", Op::StrGet { string, index }, Type::Dynamic, span);
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// `s[a:b]` and `s[a:b:step]` of a string the translation knows: the
    /// scheme of the slice of a list. The operand, then each written bound, is
    /// evaluated once; the bounds are settled by the lowered code on the
    /// length read through R54 ([`Builder::slice_settled`], the settling of
    /// the list slice), then one `str.slice` through R53 builds the result.
    /// The step is an integer literal and a bound is an `int`, as for a list.
    /// A step of zero is the rule of both slices (AZ-0180, the decision
    /// (537)): the translation refuses it no longer; the bounds are evaluated
    /// as above, then R53 raises the code 9, `value error: slice step cannot
    /// be zero`, and the program stops, as a slice of a list stops. A slice
    /// never raises the error 17.
    pub(super) fn string_slice(
        &mut self,
        string: &ValueId,
        start: Option<&Expr>,
        end: Option<&Expr>,
        step: Option<&Expr>,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("a slice of a string", span));
        }
        let step = match step {
            None => 1,
            Some(step) => match super::int_literal(step) {
                Some(step) => step,
                None => return Err(Outside::new(STEP_NOT_LITERAL, step.span)),
            },
        };
        let start = match start {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let end = match end {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let string = self.string_box(string, span);
        let n = self.compute_typed(
            "t",
            Op::StrLen {
                string: string.clone(),
            },
            Type::Int,
            span,
        );
        let (first, stop) = self.slice_settled(n, start, end, step, span);
        let step_value = self.compute("k", Op::ConstInt(step), span);
        let result = self.compute_typed(
            "t",
            Op::StrSlice {
                string,
                start: first,
                stop,
                step: step_value,
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// `"s" * n` and `n * "s"`: `str.repeat` through R55; `count_is_lhs`
    /// names the side that holds the count.
    pub(super) fn string_repetition(
        &mut self,
        lhs: &ValueId,
        rhs: &ValueId,
        count_is_lhs: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("the repetition of a string with `*`", span));
        }
        let (string, count) = if count_is_lhs { (rhs, lhs) } else { (lhs, rhs) };
        let string = self.string_box(string, span);
        let result = self.compute_typed(
            "t",
            Op::StrRepeat {
                string,
                count: count.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        Ok(result)
    }
}
