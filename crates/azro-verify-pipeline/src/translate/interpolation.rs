//! The interpolated string of the translation (AZ-0161): `$"Hello, $name!"`
//! and `$"1 + 2 = ${1 + 2}"`.
//!
//! The parser keeps the text of a part unparsed ([`part_expression`] parses
//! it as the expression it spells, with every span rewritten to the span of
//! the string, so a refusal names the string). The translation is a left
//! fold over the parts ([`Builder::interpolation`]): a literal part is a
//! `const.str`, a part is its expression as a box, its own box when the
//! translation knows a string box the string plan proves (a `str` value or a
//! built string, never a box read from a module-level slot) and otherwise
//! `value.text`, and each piece joins the ones before through the
//! concatenation. The same helper serves
//! the walk of the names a lambda reads, which a part of the body reaches.

use azro_ast::{AssignTarget, Expr, ExprKind, InterpPart, Span, StmtKind};
use azro_ir::{Op, Type, ValueId};

use super::{Builder, Script, describe_type, mem_managed};
use crate::Outside;

/// The name of the binding the text of a part is parsed as the value of.
const PART_BINDING: &str = "__interp_expr__";

/// The expression the text of a part spells, every span rewritten to `span`:
/// the value of the first statement of `__interp_expr__ = <text>`. A text
/// the parser refuses is an error whose message names the text and the
/// diagnostic of the parser.
pub(super) fn part_expression(text: &str, span: Span) -> Result<Expr, String> {
    let source = format!("{PART_BINDING} = {text}");
    let module = azro_parser::parse(&source).map_err(|error| {
        format!("an interpolation expression the parser refuses: '{text}': {error}")
    })?;
    let value = match module.stmts.first().map(|stmt| &stmt.node) {
        Some(StmtKind::Assign {
            target: AssignTarget::Name(name),
            value,
        }) if name == PART_BINDING => value.clone(),
        _ => {
            return Err(format!(
                "an interpolation expression the parser refuses: '{text}': no expression"
            ));
        }
    };
    let mut value = value;
    retitle(&mut value, span);
    Ok(value)
}

/// Rewrites the span of `expr` and of every expression inside it to `span`.
fn retitle(expr: &mut Expr, span: Span) {
    expr.span = span;
    match &mut expr.node {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::None
        | ExprKind::Name(_) => {}
        ExprKind::BinOp { left, right, .. }
        | ExprKind::Range {
            start: left,
            end: right,
        } => {
            retitle(left, span);
            retitle(right, span);
        }
        ExprKind::UnaryOp { operand, .. }
        | ExprKind::Await(operand)
        | ExprKind::Deref(operand)
        | ExprKind::Borrow { place: operand }
        | ExprKind::Alloc { value: operand, .. } => retitle(operand, span),
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } => {
            retitle(callee, span);
            for arg in args {
                retitle(arg, span);
            }
            for (_, value) in kwargs {
                retitle(value, span);
            }
        }
        ExprKind::Attr { object, .. } => retitle(object, span),
        ExprKind::Index { object, index } => {
            retitle(object, span);
            retitle(index, span);
        }
        ExprKind::Slice {
            object,
            start,
            end,
            step,
        } => {
            retitle(object, span);
            for bound in [start, end, step].into_iter().flatten() {
                retitle(bound, span);
            }
        }
        ExprKind::List(items) | ExprKind::Tuple(items) => {
            for item in items {
                retitle(item, span);
            }
        }
        ExprKind::Dict(entries) => {
            for (key, value) in entries {
                retitle(key, span);
                retitle(value, span);
            }
        }
        ExprKind::Lambda { params, body } => {
            for param in params {
                if let Some(default) = &mut param.default {
                    retitle(default, span);
                }
            }
            retitle(body, span);
        }
        ExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            retitle(condition, span);
            retitle(then_expr, span);
            retitle(else_expr, span);
        }
        // A nested interpolated string spells its parts as text.
        ExprKind::InterpStr(_) => {}
        ExprKind::Pipeline {
            input,
            callee,
            extra_args,
        } => {
            retitle(input, span);
            retitle(callee, span);
            for arg in extra_args {
                retitle(arg, span);
            }
        }
        ExprKind::NullCoalesce { left, right } => {
            retitle(left, span);
            retitle(right, span);
        }
    }
}

impl<'a> Builder<'a> {
    /// The interpolated string `parts` spell (AZ-0161): a left fold over
    /// the parts in source order, each piece joined to the ones before
    /// through [`Builder::string_concatenation`]. A literal part is a
    /// `const.str`; a part is its expression as a box, its own box when the
    /// translation knows it to be a string, and otherwise the `value.text`
    /// of that box. The result is a built string: it prints, concatenates,
    /// compares and crosses a function boundary as one. Inside a `mem
    /// explicit` function the string is refused by name, before any part is
    /// evaluated: it creates a managed object.
    pub(super) fn interpolation(
        &mut self,
        parts: &[InterpPart],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("an interpolated string", span));
        }
        let mut pieces: Vec<ValueId> = Vec::new();
        for part in parts {
            match part {
                InterpPart::Lit(text) if !text.is_empty() => {
                    pieces.push(self.compute("k", Op::ConstStr(text.clone()), span));
                }
                InterpPart::Lit(_) => {}
                InterpPart::Var(text) => {
                    let expr = part_expression(text, span)
                        .map_err(|message| Outside::new(&message, span))?;
                    let value = self.element_box(&expr, script)?;
                    let ty = self.type_of(&value);
                    if ty.is_explicit() {
                        return Err(Outside::new(
                            &format!(
                                "an interpolated string whose part holds {}: the text service spells a box, and a value of that domain never becomes one",
                                describe_type(&ty)
                            ),
                            span,
                        ));
                    }
                    // A string box the string plan proves joins as it is; a
                    // box the plan proves nothing of, the read of a
                    // module-level binding that holds a string (the decisions
                    // (556) and (561)),
                    // takes the rule of any other value: its text.
                    if self.is_proven_string(&value) {
                        pieces.push(value);
                    } else {
                        pieces.push(self.compute_typed(
                            "t",
                            Op::ValueText { operand: value },
                            Type::Dynamic,
                            span,
                        ));
                    }
                }
            }
        }
        let Some(mut joined) = pieces.pop() else {
            return Ok(self.compute("k", Op::ConstStr(String::new()), span));
        };
        while let Some(piece) = pieces.pop() {
            joined = self.string_concatenation(piece, joined, span)?;
        }
        Ok(joined)
    }
}
