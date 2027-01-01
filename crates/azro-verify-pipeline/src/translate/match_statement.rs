//! A `match` statement and its forms (AZ-0169, the decision (566); AZ-0217,
//! the decision (577)): a chain of comparisons on one evaluated subject.
//!
//! `match expr:` evaluates `expr` once, in the block the statement starts
//! in: every comparison block is reached only through the false edge of the
//! one before it, so the definition of the subject dominates each of its
//! reads (V1), and no local is bound for it. Each arm compares the subject
//! with its pattern through `Builder::binary` on `==` — the comparison the
//! language builds for the equality, row by row — and branches through the
//! join an `if` reads ([`Builder::branch_join`]): the body of the arm on the
//! true edge, the next arm or the `else` on the false edge, the two paths
//! joined at every level. The first arm whose comparison holds and whose
//! guard is true runs its block and the statement ends; `else` runs when no
//! arm does; without `else` the statement ends with nothing done, the
//! subject having been evaluated all the same.
//!
//! The forms of AZ-0217 follow the rule of the reference (Python 3.10+):
//! - several patterns, `1 | 2:` — the alternation is the `|` expression of
//!   the language; its leaves are compared with the one subject in the order
//!   of the source and the results join in a block of decision taking one
//!   `bool` parameter, built as the `or` of two `bool`s is
//!   ([`Builder::logical`]); that `bool` decides the join of the arm. The
//!   body is built once.
//! - a guard, `1 if b > 0:` — an `if` nested in the arm ([`Then::Guard`]):
//!   read once the pattern matched, in the true block of its comparison; the
//!   body on its true edge, an empty path on its false one, the next arms
//!   after the join of the arm. The guard is the header of its join, so a
//!   null test in it narrows the name it tests in the body.
//! - the wildcard, `_` — a pattern that matches anything: with a guard it is
//!   the join of the guard alone; without one it lowers as `else` (its body
//!   in the open block, nothing compared) and must be the last arm.
//!
//! The refusals. The parser refuses a `match` without any arm, an arm
//! without a body, two arms `else`, a binding (`let x:`, `@x:`), a bare
//! conditional expression in a pattern or in a guard, `1, 2` and `match` as
//! an expression. The translation refuses `else` alone; a leaf of a pattern
//! that is not a literal of the subset (a name, an operator, a call, a
//! collection literal, a conditional expression), at the leaf; the wildcard
//! among several patterns and the wildcard without a guard followed by an
//! arm or by an `else`; and what `==` refuses: a `bool` beside a subject of
//! another kind (two `bool`s compare since AZ-0209). A `null` leaf lowers as
//! the comparison of the subject with the box of the null, which R35 refuses
//! at run time (AZ-0212): the arm stops the program when it is reached. A
//! local bound in one arm only is refused at the join, as for an `if`; a
//! `match` inside a `mem explicit` function is refused by name: the ownership
//! facts of its arms wait for a later slice. A binding in a pattern waits
//! for its slice. The top level keeps the refusal of the gate.

use azro_ast::{BinOp, Expr, ExprKind, MatchArm, Span, Stmt, UnaryOp};
use azro_ir::{Edge, Param, Terminator, Type, ValueId};
use azro_ownership::Position;

use super::{Builder, Header, Outside, Rest, Script, Then};

/// The refusal of a `match` whose `else` stands alone.
const NO_ARM: &str = "a `match` statement with no arm: the `else` body alone";

/// The refusal of a `match` inside a `mem explicit` function.
pub(super) const IN_EXPLICIT: &str = "a `match` statement, which the first slice refuses inside a \
                                      `mem explicit` function: the ownership facts of its arms wait \
                                      for a later slice";

/// What the refusal of a leaf of a pattern that is not a literal names.
const NOT_A_LITERAL: &str = "a pattern that is not a literal: ";

/// The refusal of a wildcard among several patterns.
const WILDCARD_AMONG: &str =
    "the pattern `_` among several patterns: it matches anything; write it alone";

/// The refusal of a wildcard without a guard that is not the last arm or that
/// an `else` follows.
const WILDCARD_FOLLOWS: &str =
    "the pattern `_`, which matches anything: an arm or an `else` after it never runs";

/// The local of one path only, as the refusal of the join names it.
const ONE_PATH: &str = "defined in one arm of a `match` only";

/// Whether the expression is the wildcard `_`, a pattern that matches
/// anything.
fn is_wildcard(expr: &Expr) -> bool {
    matches!(&expr.node, ExprKind::Name(name) if name == "_")
}

/// The leaves of a pattern: the alternatives of a chain of `|` (the
/// parentheses add no node), in the order of the source; the pattern itself
/// when it holds no `|`.
fn leaves(pattern: &Expr) -> Vec<&Expr> {
    let mut leaves = Vec::new();
    let mut pending = vec![pattern];
    while let Some(expr) = pending.pop() {
        if let ExprKind::BinOp {
            op: BinOp::BitOr,
            left,
            right,
        } = &expr.node
        {
            pending.push(right);
            pending.push(left);
        } else {
            leaves.push(expr);
        }
    }
    leaves
}

/// Why a leaf of a pattern is not a literal of the subset, as a refusal names
/// it; `None` for a literal: a constant of `int`, `float`, `bool` or `str`, the
/// null value, or a unary minus on a number (the negation of a literal is a
/// literal, which the translation folds).
fn not_a_literal(leaf: &Expr) -> Option<String> {
    match &leaf.node {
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
        _ => Some(format!("{NOT_A_LITERAL}{}", super::describe_expr(leaf))),
    }
}

/// The check of an arm, before the subject is evaluated: every leaf of its
/// pattern is a literal of the subset or the wildcard, the wildcard alone
/// in its pattern, and — without a guard, which lowers as `else` — the last
/// arm of a `match` without an `else`. Every refusal stands at the leaf.
fn check_arm(arm: &MatchArm, last: bool, has_else: bool) -> Result<(), Outside> {
    let leaves = leaves(&arm.pattern);
    if let Some(wildcard) = leaves.iter().find(|leaf| is_wildcard(leaf)) {
        if leaves.len() > 1 {
            return Err(Outside::new(WILDCARD_AMONG, wildcard.span));
        }
        if arm.guard.is_none() && !(last && !has_else) {
            return Err(Outside::new(WILDCARD_FOLLOWS, wildcard.span));
        }
        return Ok(());
    }
    for leaf in leaves {
        if let Some(named) = not_a_literal(leaf) {
            return Err(Outside::new(&named, leaf.span));
        }
    }
    Ok(())
}

impl<'a> Builder<'a> {
    /// The statement `match expr:` with its arms and its optional `else`:
    /// every arm is checked, the subject is evaluated once, then the chain
    /// of the arms is built from the first, each arm through
    /// [`Self::match_arm`].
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
        // Every leaf of every pattern is a literal before any comparison is
        // built.
        for (index, arm) in arms.iter().enumerate() {
            check_arm(arm, index + 1 == arms.len(), else_body.is_some())?;
        }
        let subject = self.expr(expr, script)?;
        self.match_arm(&subject, arms, 0, else_body, span, script)
    }

    /// The arm `index` of a `match` on `subject`. A pattern is compared with
    /// the subject — one literal through one comparison, several through
    /// their disjunction ([`Self::decision`]) — and the join of the arm
    /// opens: the body of the arm on the true edge, the next arm or the
    /// `else` on the false edge. A guard is an `if` nested in the true path
    /// of the join ([`Then::Guard`]). The wildcard with a guard is the join
    /// of the guard alone; without one it lowers as `else`.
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
        let rest = Rest::Arms {
            subject,
            arms,
            next: index + 1,
            else_body,
        };
        if is_wildcard(pattern) {
            let Some(guard) = &arm.guard else {
                // `_:` without a guard lowers as `else`: its body in the open
                // block, nothing compared; it is the last arm (checked
                // above), so the statement ends here. The body is an arm
                // still: a destructuring `let` is refused in it as in any.
                self.arms += 1;
                let result = self.conditional_body(&arm.body, script);
                self.arms -= 1;
                return result;
            };
            let at = self.point();
            let cond = self.condition(guard, script)?;
            return self.branch_join(
                cond,
                Header {
                    expr: guard,
                    at,
                    inverted: false,
                },
                Then::Body(&arm.body),
                rest,
                None,
                ONE_PATH,
                span,
                script,
            );
        }
        let header_at = self.point();
        let cond = self.decision(subject, pattern, span, script)?;
        // A guarded arm is an `if` that ends at its join before the chain
        // goes on: its false edge is empty and the next arms continue after
        // the join, reached by the false edge of the comparison and by the
        // false edge of the guard alike.
        let (then, false_edge, after) = match &arm.guard {
            Some(guard) => (
                Then::Guard {
                    expr: guard,
                    body: &arm.body,
                },
                Rest::Elifs {
                    elifs: &[],
                    else_body: None,
                },
                Some(rest),
            ),
            None => (Then::Body(&arm.body), rest, None),
        };
        self.branch_join(
            cond,
            Header {
                expr: pattern,
                at: header_at,
                inverted: false,
            },
            then,
            false_edge,
            after,
            ONE_PATH,
            span,
            script,
        )
    }

    /// The value that decides whether the arm of `pattern` matches `subject`:
    /// the one comparison of a single pattern, the disjunction of several
    /// patterns joined by `|` ([`Self::disjunction`]).
    fn decision(
        &mut self,
        subject: &ValueId,
        pattern: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let leaves = leaves(pattern);
        if let [leaf] = &leaves[..] {
            return self.comparison(subject, leaf, script);
        }
        self.disjunction(subject, &leaves, span, script)
    }

    /// `subject == leaf`: `==` with the position of the leaf.
    fn comparison(
        &mut self,
        subject: &ValueId,
        leaf: &Expr,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let literal = self.expr(leaf, script)?;
        self.binary(BinOp::Eq, subject.clone(), literal, leaf.span)
    }

    /// The disjunction of the comparisons of `subject` with the `leaves` of
    /// a pattern of several patterns (AZ-0217), built as the `or` of two
    /// `bool`s is: each comparison branches to the block of decision with
    /// its own result and opens the next comparison on its false edge; the
    /// last one jumps to the block with its result. The block of decision
    /// takes one `bool` parameter and holds nothing else: the join of the
    /// arm reads it. The comparisons bind no name: the events of the
    /// ownership facts nest one branch per comparison, nothing merged.
    fn disjunction(
        &mut self,
        subject: &ValueId,
        leaves: &[&Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let loc = self.lines.loc(span.start);
        let decision = self.fresh_label();
        let mut opened: Vec<(String, usize, Position)> = Vec::new();
        let last = leaves.len() - 1;
        for (index, leaf) in leaves.iter().enumerate() {
            let cond = self.comparison(subject, leaf, script)?;
            if index == last {
                self.terminate(Terminator::Jump {
                    target: decision.clone(),
                    args: vec![cond],
                    loc,
                });
                break;
            }
            let at = self.lines.position(leaf.span.start);
            let cond_local = self.fresh_name(".cond");
            script.local(&cond_local, at);
            let mark = script.mark();
            let next = self.fresh_label();
            self.terminate(Terminator::Br {
                cond: cond.clone(),
                then_edge: Edge {
                    target: decision.clone(),
                    args: vec![cond],
                },
                else_edge: Edge {
                    target: next.clone(),
                    args: Vec::new(),
                },
                loc,
            });
            self.start(next);
            opened.push((cond_local, mark, at));
        }
        // The block of decision: every edge into it carries a comparison.
        let hit = self.fresh_value("hit.");
        self.types.insert(hit.clone(), Type::Bool);
        self.start(decision);
        self.current.params = vec![Param {
            name: hit.clone(),
            ty: Type::Bool,
        }];
        // The branch of each comparison holds the comparisons after it on
        // its false edge, nothing on its true one.
        for (cond_local, mark, at) in opened.into_iter().rev() {
            let otherwise = script.cut(mark);
            script.branch(&cond_local, Vec::new(), otherwise, Vec::new(), at);
        }
        Ok(hit)
    }
}
