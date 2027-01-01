//! The proof that a value is a string box on every path reaching a use
//! (AZ-0200, the decision (559)): the admission of `len(x)` and of an index
//! `x[i]` on a value typed `dynamic`.
//!
//! The verifier proves a string box only where a typed operation consumes a
//! `dynamic` value (the six comparisons, an argument of a parameter typed
//! `str`), through the string plan of the Typed IR; the services of a string
//! take a box and ask nothing (R5). So `len` and the index decided on the
//! optimistic set of the built strings: a value one path alone made a string
//! took R54 or R52 and met another kind at run time, and a string box read
//! through the environment of a lambda took R24 and R25, which refuse it.
//! The one predicate here decides both forms: proved on every path, the string
//! forms; a candidate the proof refuses, a refusal by name with the cause and
//! the form; no candidate, the rule of a list, as before.
//!
//! # The rules
//!
//! A value is a string box on every path reaching here when:
//!
//! 1. it is typed `str`: the lowering boxes it as a static string box where
//!    an edge passes it;
//! 2. it is the box of a `str` value captured by a lambda or a nested
//!    function, read through its environment: a fact of the type of the
//!    capture, which the string plan proves nothing of (it never proves the
//!    result of a `closure.get`);
//! 3. it is a built string by construction: the result of a concatenation, of
//!    `str.get`, `str.slice`, `str.repeat`, `value.text` or of a method of a
//!    string;
//! 4. it is the box of a module-level binding typed `str` that a function
//!    reads (AZ-0201, the decision (556)): a string for the services, which
//!    the plan proves nothing of;
//! 5. it is a join of two paths and both values its edges pass it are one;
//! 6. it is a parameter of a loop and the value its entry passes it and every
//!    value a back edge passes it are one; its exit parameter when, besides,
//!    every `break` passes one.
//!
//! Rule 6 is decided once the function is built: a use inside the loop is
//! recorded ([`StringPaths::uses`]) and answered at its end
//! ([`Builder::refuse_unproven_string_uses`]). A value no rule proves is
//! refused by name: no default to a service of a list, no test at run time.

use std::collections::{HashMap, HashSet};

use azro_ast::{Expr, ExprKind, Span};
use azro_ir::{Type, ValueId};

use crate::Outside;

use super::Builder;

/// Whether a value is a string box on every path reaching here.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Proof {
    Yes,
    No,
    /// A parameter of a loop: decided when the loop ended, so once the
    /// function is built for a use inside its body.
    Unknown,
}

/// Two proofs under a join: one when both are one, none when either is none.
fn conjunction(left: Proof, right: Proof) -> Proof {
    match (left, right) {
        (Proof::Yes, Proof::Yes) => Proof::Yes,
        (Proof::No, _) | (_, Proof::No) => Proof::No,
        _ => Proof::Unknown,
    }
}

/// The parameters of a loop of the native entry: those of its header and of
/// its exit, the values its entry passes them, and the values every back
/// edge and every `break` passes them, in the order of the carried names.
struct LoopStrings {
    head: Vec<ValueId>,
    exit: Vec<ValueId>,
    entries: Vec<ValueId>,
    back_edges: Vec<Vec<ValueId>>,
    breaks: Vec<Vec<ValueId>>,
}

/// A use of a loop parameter whose proof waits for the end of the loop.
struct StringUse {
    value: ValueId,
    message: String,
    span: Span,
}

/// The values the rules 5 and 6 decide, and the facts of the rules 2 and 4
/// the plan cannot see.
#[derive(Default)]
pub(super) struct StringPaths {
    /// The two values the edges of a join pass a parameter of a block: the
    /// merge of the two arms of an `if`, the two arms of a conditional
    /// expression.
    joins: HashMap<ValueId, (ValueId, ValueId)>,
    /// The boxes of `str` values captured by a lambda or a nested function.
    captured: HashSet<ValueId>,
    /// Every parameter of every loop of the function.
    parameters: HashSet<ValueId>,
    /// The loops still being translated, innermost last.
    open: Vec<LoopStrings>,
    /// The loops ended.
    closed: Vec<LoopStrings>,
    /// The uses of a loop parameter decided when the function is built.
    uses: Vec<StringUse>,
}

impl StringPaths {
    /// The proof of `value` under `resolved`, the parameters of the loops
    /// once their proof is settled, when it is.
    fn proof(
        &self,
        builder: &Builder<'_>,
        value: &ValueId,
        resolved: Option<&HashMap<ValueId, bool>>,
    ) -> Proof {
        if let Some(proved) = resolved.and_then(|map| map.get(value)) {
            return if *proved { Proof::Yes } else { Proof::No };
        }
        // Rules 1 and 2.
        if builder.type_of(value) == Type::Str || self.captured.contains(value) {
            return Proof::Yes;
        }
        // Rule 5.
        if let Some((left, right)) = self.joins.get(value) {
            return conjunction(
                self.proof(builder, left, resolved),
                self.proof(builder, right, resolved),
            );
        }
        // Rule 6.
        if self.parameters.contains(value) {
            return Proof::Unknown;
        }
        // Rules 3 and 4: a built string by construction, or the box of a
        // module-level binding typed `str`.
        if builder.is_string(value) {
            return Proof::Yes;
        }
        Proof::No
    }
}

/// The refusal of a use of `operand`, whose value is not proved: the cause
/// and what binds it as a string.
fn unproven(form: &str, operand: &Expr) -> String {
    match &operand.node {
        ExprKind::Name(name) => format!(
            "{form} of `{name}`, whose value the compiler cannot prove a string on every path: \
             bind it as a string (a parameter or a local typed `str`, a call of a `-> str` \
             function)"
        ),
        _ => format!(
            "{form} of a value the compiler cannot prove a string on every path: bind it as a \
             string (a parameter or a local typed `str`, a call of a `-> str` function)"
        ),
    }
}

impl Builder<'_> {
    /// The one predicate read where `len` and the index translate (AZ-0200,
    /// the decision (559)): whether the services of a string take `value`,
    /// the operand `operand` of the form `form`. A value the translation
    /// knows to be a string and no rule proves a string box on every path
    /// is refused by name, at `span`; a value the translation does not take
    /// for a string keeps the rule of a list (`false`). Inside a `mem
    /// explicit` function the refusal of the domain answers first.
    pub(super) fn string_service_operand(
        &mut self,
        value: &ValueId,
        operand: &Expr,
        form: &str,
        span: Span,
    ) -> Result<bool, Outside> {
        if !self.is_string(value) && !self.string_paths.captured.contains(value) {
            return Ok(false);
        }
        match self.string_proof(value) {
            Proof::Yes => Ok(true),
            Proof::No if self.explicit => Ok(true),
            Proof::No => Err(Outside::new(&unproven(form, operand), span)),
            Proof::Unknown => {
                let message = unproven(form, operand);
                self.string_paths.uses.push(StringUse {
                    value: value.clone(),
                    message,
                    span,
                });
                Ok(true)
            }
        }
    }

    /// The proof that `value` is a string box on every path reaching here.
    fn string_proof(&self, value: &ValueId) -> Proof {
        self.string_paths.proof(self, value, None)
    }

    /// The two values the edges of a join pass its parameter `value`.
    pub(super) fn note_string_join(&mut self, value: ValueId, left: ValueId, right: ValueId) {
        self.string_paths.joins.insert(value, (left, right));
    }

    /// The box of a `str` value read through the environment of a lambda or
    /// of a nested function.
    pub(super) fn note_captured_string(&mut self, value: ValueId) {
        self.string_paths.captured.insert(value);
    }

    /// The loop whose header parameters, exit parameters and entry values
    /// are given, in the order of its carried names, is being translated.
    pub(super) fn open_string_loop(
        &mut self,
        head: Vec<ValueId>,
        exit: Vec<ValueId>,
        entries: Vec<ValueId>,
    ) {
        self.string_paths.parameters.extend(head.iter().cloned());
        self.string_paths.parameters.extend(exit.iter().cloned());
        self.string_paths.open.push(LoopStrings {
            head,
            exit,
            entries,
            back_edges: Vec::new(),
            breaks: Vec::new(),
        });
    }

    /// The innermost loop receives a back edge passing `args` to the
    /// parameters of its header.
    pub(super) fn note_string_back_edge(&mut self, args: Vec<ValueId>) {
        self.string_paths
            .open
            .last_mut()
            .expect("a loop is being translated")
            .back_edges
            .push(args);
    }

    /// The innermost loop receives a `break` passing `args` to the
    /// parameters of its exit.
    pub(super) fn note_string_break(&mut self, args: Vec<ValueId>) {
        self.string_paths
            .open
            .last_mut()
            .expect("a loop is being translated")
            .breaks
            .push(args);
    }

    /// The innermost loop ended.
    pub(super) fn close_string_loop(&mut self) {
        let loop_strings = self
            .string_paths
            .open
            .pop()
            .expect("a loop is being translated");
        self.string_paths.closed.push(loop_strings);
    }

    /// Rule 6, once the function is built: every parameter of every loop is
    /// proved or not, from its entry and its back edges, and every use of one
    /// that waited is answered. The proof of a parameter may read the proof
    /// of another, or its own through the value a back edge passes: every
    /// parameter is assumed one, and a contradiction withdraws it, as the
    /// string plan does for a block.
    pub(super) fn refuse_unproven_string_uses(&mut self) -> Result<(), Outside> {
        let mut paths = std::mem::take(&mut self.string_paths);
        let result = paths.resolve(self);
        self.string_paths = paths;
        result
    }
}

impl StringPaths {
    fn resolve(&mut self, builder: &Builder<'_>) -> Result<(), Outside> {
        let mut settled: HashMap<ValueId, bool> = HashMap::new();
        for loopy in &self.closed {
            for value in loopy.head.iter().chain(&loopy.exit) {
                settled.insert(value.clone(), true);
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for loopy in &self.closed {
                for index in 0..loopy.head.len() {
                    let head = self.proof(builder, &loopy.entries[index], Some(&settled))
                        == Proof::Yes
                        && loopy.back_edges.iter().all(|args| {
                            self.proof(builder, &args[index], Some(&settled)) == Proof::Yes
                        });
                    let exit = head
                        && loopy.breaks.iter().all(|args| {
                            self.proof(builder, &args[index], Some(&settled)) == Proof::Yes
                        });
                    for (value, proved) in [(&loopy.head[index], head), (&loopy.exit[index], exit)]
                    {
                        if proved {
                            continue;
                        }
                        if let Some(settled) = settled.get_mut(value)
                            && *settled
                        {
                            *settled = false;
                            changed = true;
                        }
                    }
                }
            }
        }
        for string_use in &self.uses {
            if self.proof(builder, &string_use.value, Some(&settled)) != Proof::Yes {
                return Err(Outside::new(&string_use.message, string_use.span));
            }
        }
        self.uses.clear();
        Ok(())
    }
}
