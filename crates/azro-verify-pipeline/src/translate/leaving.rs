//! The signals that leave the blocks of a `try` (AZ-0157): a `return`, a
//! `break`, a `continue`, and in the body of a `finally` a `raise`. The body
//! of a `try` is lifted into a function of its own, so a signal of the body
//! would end that function and skip the `finally`; a signal of the `catch`
//! clause would end the caught path, skipping a `finally` of the `try`; the
//! `finally` runs on the two paths of its `try`, so a signal of its body
//! would end both, and the merge of the two paths when both die is outside
//! this slice.
//!
//! [`signal_leaving`] walks the statements of a block and names the first
//! signal that leaves it, with the block the signal stands in; the refusal
//! is spelled once for the three blocks ([`Leaving::refusal`]).

use azro_ast::{Span, Stmt, StmtKind};

/// The block of a `try` whose statements the walk is over: the nearest one
/// around the statement, so the three blocks of a `try` nested in another
/// are walked as their own.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Block {
    /// The lifted body: a `raise` there reaches the clause, or continues
    /// outward through the re-raise of the `try`, and leaves nothing.
    Body,
    /// The `catch` clause: a `raise` there ends the caught path alone.
    Catch,
    /// The `finally` body: a `raise` there ends the two paths of the `try`.
    Finally,
}

/// A signal that leaves a block of a `try`: how it is written, the block it
/// stands in and its position.
pub(super) struct Leaving {
    pub(super) signal: &'static str,
    pub(super) block: Block,
    pub(super) at: Span,
}

/// The first signal of `list` that leaves it, with its span: a `return` at
/// any depth; a `break` or a `continue` outside a loop of `list`; a `raise`
/// in the body of a `finally` ([`Block::Finally`]) at any depth. The loops
/// of `list` take the `break` and the `continue` of their own body; the
/// three blocks of a `try` of `list` are walked as theirs.
pub(super) fn signal_leaving(list: &[Stmt], in_loop: bool, block: Block) -> Option<Leaving> {
    list.iter().find_map(|stmt| {
        let at = stmt.span;
        let leaves = |signal| Some(Leaving { signal, block, at });
        match &stmt.node {
            StmtKind::Return(_) => leaves("a `return`"),
            StmtKind::Break if !in_loop => leaves("a `break`"),
            StmtKind::Continue if !in_loop => leaves("a `continue`"),
            StmtKind::Raise(_) if block == Block::Finally => leaves("a `raise`"),
            StmtKind::If {
                then_body,
                elif_clauses,
                else_body,
                ..
            } => signal_leaving(then_body, in_loop, block)
                .or_else(|| {
                    elif_clauses
                        .iter()
                        .find_map(|(_, body)| signal_leaving(body, in_loop, block))
                })
                .or_else(|| {
                    else_body
                        .as_deref()
                        .and_then(|body| signal_leaving(body, in_loop, block))
                }),
            StmtKind::Unless {
                body, else_body, ..
            } => signal_leaving(body, in_loop, block).or_else(|| {
                else_body
                    .as_deref()
                    .and_then(|body| signal_leaving(body, in_loop, block))
            }),
            StmtKind::While { body, .. }
            | StmtKind::Until { body, .. }
            | StmtKind::Repeat { body, .. }
            | StmtKind::For { body, .. } => signal_leaving(body, true, block),
            StmtKind::Match {
                arms, else_body, ..
            } => arms
                .iter()
                .find_map(|arm| signal_leaving(&arm.body, in_loop, block))
                .or_else(|| {
                    else_body
                        .as_deref()
                        .and_then(|body| signal_leaving(body, in_loop, block))
                }),
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => signal_leaving(body, in_loop, Block::Body)
                .or_else(|| {
                    catch_clause
                        .as_ref()
                        .and_then(|catch| signal_leaving(&catch.body, in_loop, Block::Catch))
                })
                .or_else(|| {
                    finally_body
                        .as_deref()
                        .and_then(|body| signal_leaving(body, in_loop, Block::Finally))
                }),
            _ => None,
        }
    })
}

impl Leaving {
    /// The refusal by name: the signal, the block it stands in, what the
    /// signal would end or skip, and the limit it meets. A `break` or a
    /// `continue` names that it stands outside a loop of the block.
    pub(super) fn refusal(&self) -> String {
        let keyword = self.signal;
        let outside = match self.signal {
            "a `break`" | "a `continue`" => ", outside a loop of the block",
            _ => "",
        };
        match self.block {
            Block::Body => format!(
                "{keyword} inside the body of a `try`{outside}: the body is lifted into a function \
                 of its own, so the `return` would end that function and a `break` or a `continue` \
                 would name no loop of it, and the `finally` would be skipped; a signal that \
                 crosses a `try` is outside this slice"
            ),
            Block::Catch => format!(
                "{keyword} inside the body of a `catch`{outside}: the clause stands on the caught \
                 path of its `try`, and the signal would end that path, skipping a `finally` of \
                 the `try` and its merge; a signal that crosses a `try` is outside this slice"
            ),
            Block::Finally => format!(
                "{keyword} inside the body of a `finally`{outside}: the `finally` runs on the two \
                 paths of its `try`, and the signal would end both; the merge of the two paths \
                 when both die is outside this slice"
            ),
        }
    }
}
