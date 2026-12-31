//! The bare right side of a pipeline (AZ-0166, the decision (503)): `x |> f`
//! and `xs |> list.sum` translate as the call of the right side with the
//! left value as its only argument, `f(x)` and `list.sum(xs)`. The call is
//! translated as it stands ([`Builder::call`]), after its left operand: a
//! name that is a function of the file is a static call, a binding that holds
//! a function value is the dynamic call R13, an attribute chain of a known
//! module is the call of the imported function; a literal, an expression
//! that is no call and a name that is no function are refused by the rule
//! of the call, with its construct.

use azro_ast::{Expr, ExprKind, Span, Spanned};

use super::{Builder, Script};
use crate::Outside;

/// The call `callee(input, extra_args...)` the pipeline translates to,
/// written without parentheses at the span of the pipeline.
fn bare_call(callee: &Expr, input: &Expr, extra_args: &[Expr], span: Span) -> Expr {
    let mut args = Vec::with_capacity(extra_args.len() + 1);
    args.push(input.clone());
    args.extend(extra_args.iter().cloned());
    Spanned::new(
        ExprKind::Call {
            callee: Box::new(callee.clone()),
            args,
            kwargs: Vec::new(),
        },
        span,
    )
}

impl<'a> Builder<'a> {
    /// `x |> f`, `x |> f(args)`: the right side is called with the left
    /// operand as its first argument, the extra arguments after it.
    pub(super) fn pipeline(
        &mut self,
        input: &Expr,
        callee: &Expr,
        extra_args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<azro_ir::ValueId, Outside> {
        let call = bare_call(callee, input, extra_args, span);
        self.expr(&call, script)
    }
}
