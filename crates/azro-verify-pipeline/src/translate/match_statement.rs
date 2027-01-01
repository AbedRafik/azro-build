//! A `match` statement with literal arms and an optional `else` (AZ-0169,
//! the decision (566)): a chain of comparisons on one evaluated subject.
//!
//! `match expr:` evaluates `expr` once, in the block the statement starts
//! in: every comparison block is reached only through the false edge of the
//! one before it, so the definition of the subject dominates each of its
//! reads (V1), and no local is bound for it. Each arm compares the subject
//! with its literal pattern through `Builder::binary` on `==` — the
//! comparison the language builds for the equality, row by row — and
//! branches through the join an `if` reads ([`Builder::branch_join`]): the
//! body of the arm on the true edge, the next arm or the `else` on the false
//! edge, the two paths joined at every level. The first arm whose comparison
//! holds runs its block and the statement ends; `else` runs when no arm
//! does; without `else` the statement ends with nothing done, the subject
//! having been evaluated all the same.
//!
//! The refusals. The parser refuses a `match` without any arm, an arm
//! without a body, two arms `else`, a binding (`let x:`, `@x:`), a guard and
//! `match` as an expression. The translation refuses `else` alone, a
//! pattern that is not a literal of the subset (a name — the wildcard `_`
//! included —, an operator, a call, a collection literal, a conditional
//! expression), and what `==` refuses: a `bool` beside a subject of another
//! kind (two `bool`s compare since AZ-0209). A `null` pattern lowers as the
//! comparison of the subject with the box of the null, which R35 refuses at
//! run time (AZ-0212): the arm stops the program when it is reached. `_`
//! adds nothing over `else`; several literals in one arm and a binding in a
//! pattern wait for their slice. A local bound in
//! one arm only is refused at the join, as for an `if`; a `match` inside a
//! `mem explicit` function is refused by name: the ownership facts of its
//! arms wait for a later slice. The top level keeps the refusal of the gate.

use azro_ast::{BinOp, Expr, ExprKind, MatchArm, Span, Stmt, UnaryOp};
use azro_ir::ValueId;

use super::{Builder, Header, Outside, Rest, Script};

/// The refusal of a `match` whose `else` stands alone.
const NO_ARM: &str = "a `match` statement with no arm: the `else` body alone";

/// The refusal of a `match` inside a `mem explicit` function.
pub(super) const IN_EXPLICIT: &str = "a `match` statement, which the first slice refuses inside a \
                                      `mem explicit` function: the ownership facts of its arms wait \
                                      for a later slice";

/// What the refusal of a pattern that is not a literal names.
const NOT_A_LITERAL: &str = "a pattern that is not a literal: ";

/// The refusal of the wildcard, which the interpreter read as a name.
const WILDCARD: &str = "the pattern `_`: the arm that always matches is `else`";

/// The local of one path only, as the refusal of the join names it.
const ONE_PATH: &str = "defined in one arm of a `match` only";

/// Why the pattern of an arm is not a literal of the subset, as a refusal
/// names it; `None` for a literal: a constant of `int`, `float`, `bool` or
/// `str`, the null value, or a unary minus on a number (the negation of a
/// literal is a literal, which the translation folds).
fn not_a_literal(pattern: &Expr) -> Option<String> {
    match &pattern.node {
        ExprKind::Name(name) if name == "_" => Some(WILDCARD.to_owned()),
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::None => None,
        ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } if matches!(operand.node, ExprKind::Int(_) | ExprKind::Float(_)) => None,
        ExprKind::Name(_) => Some(format!("{NOT_A_LITERAL}a name")),
        ExprKind::BinOp { op, .. } => Some(format!(
            "{NOT_A_LITERAL}the operator `{}`",
            crate::op_name(*op)
        )),
        ExprKind::Call { .. } => Some(format!("{NOT_A_LITERAL}a call")),
        ExprKind::List(_) => Some(format!("{NOT_A_LITERAL}a list literal")),
        ExprKind::Tuple(_) => Some(format!("{NOT_A_LITERAL}a tuple literal")),
        ExprKind::Dict(_) => Some(format!("{NOT_A_LITERAL}a dict literal")),
        ExprKind::IfExpr { .. } => Some(format!("{NOT_A_LITERAL}a conditional expression")),
        _ => Some(format!("{NOT_A_LITERAL}{}", super::describe_expr(pattern))),
    }
}

impl<'a> Builder<'a> {
    /// The statement `match expr:` with its arms and its optional `else`
    /// (AZ-0169): the subject is evaluated once, then the chain of the arms
    /// is built from the first, each arm through [`Self::match_arm`].
    pub(super) fn match_statement(
        &mut self,
        expr: &Expr,
        arms: &[MatchArm],
        else_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if arms.is_empty() {
            return Err(Outside::new(NO_ARM, span));
        }
        // Every pattern is a literal before any comparison is built.
        for arm in arms {
            if let Some(named) = not_a_literal(&arm.pattern) {
                return Err(Outside::new(&named, arm.pattern.span));
            }
        }
        let subject = self.expr(expr, script)?;
        self.match_arm(&subject, arms, 0, else_body, span, script)
    }

    /// The arm `index` of a `match` on `subject`: the comparison of the
    /// subject with the literal of the pattern, `==` with the location of
    /// the arm, the body of the arm on the true edge, the next arm or the
    /// `else` on the false edge, and the join of the two paths.
    pub(super) fn match_arm(
        &mut self,
        subject: &ValueId,
        arms: &[MatchArm],
        index: usize,
        else_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let arm = &arms[index];
        let pattern = &arm.pattern;
        let header_at = self.point();
        let literal = self.expr(pattern, script)?;
        let cond = self.binary(BinOp::Eq, subject.clone(), literal, pattern.span)?;
        let next = index + 1;
        self.branch_join(
            cond,
            Header {
                expr: pattern,
                at: header_at,
                inverted: false,
            },
            &arm.body,
            Rest::Arms {
                subject,
                arms,
                next,
                else_body,
            },
            ONE_PATH,
            span,
            script,
        )
    }
}
