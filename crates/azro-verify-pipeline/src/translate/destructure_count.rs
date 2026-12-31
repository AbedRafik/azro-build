//! The destructuring of a list whose length is known at run time alone
//! (AZ-0155, the decision (502)): `let [a, b] = xs` on a name, a parameter,
//! a call or a slice. The value is evaluated once, its length read through
//! R24 once ([`Builder::destructure_count`]), and a count that differs from
//! the pattern ends the path with `raise.err` of the code 9 `AZ_ERR_VALUE`
//! and the text of the retired interpreter, `list destructuring expected N
//! value(s), got M` (`at least N` before a rest), spelled at run time as a
//! built string: the head a `const.str`, the count through R51, joined
//! through R18. The names are then bound as on a literal, and a rest to a new
//! list built from the length read once.

use azro_ast::Span;
use azro_ir::{BinaryOp, Edge, Op, Terminator, Type, ValueId};

use super::{Builder, Script, raise_text::VALUE_ERROR};
use crate::Outside;

impl<'a> Builder<'a> {
    /// The list pattern on `list`, a list the translation knows or a box R24
    /// refuses at run time when it is no list: the count check, then each
    /// name to `list.get` at its index, then the rest.
    pub(super) fn destructure_runtime(
        &mut self,
        list: &ValueId,
        names: &[String],
        rest: Option<&str>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let n = self.destructure_count(list, names.len(), rest.is_some(), span)?;
        self.bind_names(list, names, span, script);
        if let Some(rest) = rest {
            let tail = self.rest_walk(list, &n, names.len(), span);
            self.bind_destructured(rest, tail, span, script);
        }
        Ok(())
    }

    /// Reads the length of `list` once through R24 and ends the path with the
    /// raise of the interpreter's text when the count of the pattern differs:
    /// exactly `names` without a rest, at least `names` with one. The path
    /// that continues is the block the branch opens; the length is returned
    /// so that the rest is built without a second read.
    pub(super) fn destructure_count(
        &mut self,
        list: &ValueId,
        names: usize,
        rest: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        let n = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
        let expected = self.compute("k", Op::ConstInt(names as i64), span);
        let enough = self.compute_typed(
            "t",
            Op::Binary {
                op: if rest { BinaryOp::IGe } else { BinaryOp::IEq },
                lhs: n.clone(),
                rhs: expected,
            },
            Type::Bool,
            span,
        );
        let raise = self.fresh_label();
        let keep = self.fresh_label();
        self.terminate(Terminator::Br {
            cond: enough,
            then_edge: Edge {
                target: keep.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: raise.clone(),
                args: Vec::new(),
            },
            loc: self.lines.loc(span.start),
        });
        self.start(raise);
        let head = format!(
            "value error: list destructuring expected {} value(s), got ",
            if rest {
                format!("at least {names}")
            } else {
                names.to_string()
            }
        );
        let head = self.compute("k", Op::ConstStr(head), span);
        let count = self.boxed(&n, span);
        let spelled =
            self.compute_typed("t", Op::ValueText { operand: count }, Type::Dynamic, span);
        let text = self.string_concatenation(head, spelled, span)?;
        self.raise_err_text(VALUE_ERROR, text, span);
        self.start(keep);
        Ok(n)
    }
}
