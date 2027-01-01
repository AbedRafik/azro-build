//! The step of zero of a slice of a list (AZ-0155, the decision (500)):
//! `xs[a:b:0]` raises at run time, at the position of the slice, after its
//! bounds were evaluated, as the retired interpreter did.
//! [`Builder::slice_step`] is the one place that decides the step of a slice
//! of a list. The slice of a string never calls it since AZ-0180: it takes
//! its literal step as it stands, and a step of zero is answered by R53 at
//! run time with the same error 9 (AZ-0195). The path ends with `raise.err`
//! of the code 9
//! `AZ_ERR_VALUE` and the static text `value error: slice step cannot be
//! zero`; the statements after it are dead code. A step that is not an
//! integer literal stays refused by name.

use azro_ast::Expr;

use super::{Builder, int_literal, raise_text::VALUE_ERROR};
use crate::Outside;

/// The detail of the error of a step of zero: the text of the retired
/// interpreter, which R44 spells `value error: <detail>`.
pub(super) const STEP_ZERO: &str = "value error: slice step cannot be zero";

impl<'a> Builder<'a> {
    /// The step of a slice: 1 when none is written, a non-zero integer
    /// literal otherwise. A step that is not an integer literal is refused
    /// by name (the native path decides the walk from a constant step); a
    /// step of zero ends the path with the raise of the decision (500) and
    /// sets the builder dead: the caller returns a placeholder and the
    /// statements after are dead code.
    pub(super) fn slice_step(&mut self, step: Option<&Expr>) -> Result<i64, Outside> {
        let Some(step) = step else {
            return Ok(1);
        };
        match int_literal(step) {
            Some(0) => {
                let text = self.static_text(STEP_ZERO, step.span);
                self.raise_err_text(VALUE_ERROR, text, step.span);
                self.dead = true;
                Ok(0)
            }
            Some(step) => Ok(step),
            None => Err(Outside::new(
                "a slice whose step is not an integer literal: the native path decides the \
                 walk from a constant step",
                step.span,
            )),
        }
    }
}
