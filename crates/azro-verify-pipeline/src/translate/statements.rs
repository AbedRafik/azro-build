//! The statements of a function body: the dispatch (`stmt`, `one_statement`, `stmts`), the
//! binding of a name (`let_binding`, with the forms of the explicit memory domain), the chain of
//! `if` and the join of two paths (`if_chain`, `branch_join`, `merge_paths`, on the headers
//! [`Header`], [`Then`] and [`Rest`]), and the end of a path (`raise_value`, `return_value`,
//! `string_returned`). It hands these methods and the three types to the translation; it reads the
//! environment, the types, the blocks and the facts of the function of `Builder`.

use std::collections::HashMap;

use azro_ast::{AssignTarget, Expr, ExprKind, MatchArm, Span, Stmt, StmtKind};
use azro_ir::{Edge, Label, Op, Param, Terminator, Type, ValueId};

use super::{
    Builder, CLASS_IN_A_BLOCK, Outside, Pending, Script, describe_explicit_expr, describe_stmt,
    describe_type, explicit::mem_exit, explicit_statement, loops::Head, managed_path_refusal,
    match_statement, nullable,
};

/// The cause that the refusal of a store to a name which is not a local of the
/// function names (AZ-0190; the decision (547)): the verified fragment
/// declares a local by `let` alone, where the native entry defines a name
/// nothing defined yet. Both refusals read it, inside the parenthesis that
/// follows their noun phrase.
const NOT_A_LOCAL_OF_A_VERIFIED_FILE: &str =
    "a name of a verified file is declared by `let` before its first assignment";

/// The head of a branch: the expression read to decide — the condition of
/// an `if` or of an `unless`, the pattern of an arm of a `match` — with the
/// point of the IR taken before its value was computed, for the ownership
/// tables of a `mem explicit` function ([`Builder::header`]), and whether the
/// construct runs its body when the condition is false: an `unless` swaps
/// the two edges.
pub(super) struct Header<'e> {
    pub(super) expr: &'e Expr,
    pub(super) at: crate::IrPoint,
    pub(super) inverted: bool,
}

/// What the true edge of a branch holds: the body of the construct, or the
/// `if` of a guard on an arm of a `match` (AZ-0217) — the condition of the
/// guard and the body of the arm on its true edge, an empty path on its
/// false one, joined in their turn inside the arm.
pub(super) enum Then<'e> {
    Body(&'e [Stmt]),
    Guard { expr: &'e Expr, body: &'e [Stmt] },
}

/// What the false edge of a branch continues with.
pub(super) enum Rest<'e> {
    /// The `elif` clauses and the optional `else` of an `if`; an `unless`
    /// holds no clause and its `else`.
    Elifs {
        elifs: &'e [(Expr, Vec<Stmt>)],
        else_body: Option<&'e [Stmt]>,
    },
    /// The arm `next` of a `match` on `subject`, then the optional `else`
    /// when `next` is past the last arm.
    Arms {
        subject: &'e ValueId,
        arms: &'e [MatchArm],
        next: usize,
        else_body: Option<&'e [Stmt]>,
    },
}

impl<'e> Rest<'e> {
    /// Translates the continuation in the open block: the false edge of a
    /// branch, or the block of the join after a guarded arm of a `match`.
    fn translate(
        self,
        builder: &mut Builder<'_>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        match self {
            Rest::Elifs { elifs, else_body } => match elifs.split_first() {
                Some((first, rest)) => {
                    builder.if_chain(&first.0, &first.1, rest, else_body, span, script, false)
                }
                None => match else_body {
                    Some(body) => builder.conditional_body(body, script),
                    None => Ok(()),
                },
            },
            Rest::Arms {
                subject,
                arms,
                next,
                else_body,
            } => {
                if next < arms.len() {
                    builder.match_arm(subject, arms, next, else_body, span, script)
                } else {
                    match else_body {
                        Some(body) => builder.conditional_body(body, script),
                        None => Ok(()),
                    }
                }
            }
        }
    }
}

impl<'a> Builder<'a> {
    pub(super) fn stmts(&mut self, list: &[Stmt], script: &mut Script) -> Result<(), Outside> {
        for stmt in list {
            if self.dead {
                return Ok(());
            }
            let at = self.point();
            let refused = self.one_statement(stmt, script);
            self.refused_outside_it(stmt, refused)?;
            // A1: the two points of the statement, for the correspondence
            // with the positions of the ownership tables.
            if self.explicit {
                let after = match &self.last_exit {
                    Some(exit) if self.dead => exit.clone(),
                    _ => self.point(),
                };
                self.statements.push(crate::StatementPoint {
                    start: self.lines.position(stmt.span.start),
                    end: self.lines.position(stmt.span.end),
                    at,
                    after,
                });
            }
        }
        Ok(())
    }
    /// The result `refused` of the translation of the statement `stmt` of the
    /// module body: a refusal that stands outside the statement stands at
    /// the statement, its text kept (AZ-0363; the decision (B-57)). The
    /// helper of a default of a lambda written inside a function of the file
    /// is translated where a call needs the default, and its refusal carries
    /// the span of the default: inside the definition of the function, which
    /// is no statement of the module body. The pass that settles the bindings
    /// leaves the statement it refused out of the body it translates by that
    /// span ([`crate::skip_statement_at`]): holding no statement, the span
    /// kept the call in the body, the pass was refused again and published
    /// no binding. At the statement the pass leaves the call out alone and
    /// the other statements state their bindings; a default that reads a
    /// name no binding defines stays refused by its cause, at the statement
    /// of the module body that needs it. A refusal the statement holds, and
    /// every refusal inside a function, keeps its span.
    fn refused_outside_it(&self, stmt: &Stmt, refused: Result<(), Outside>) -> Result<(), Outside> {
        match refused {
            Err(outside)
                if self.module_body
                    && !(stmt.span.start <= outside.span.start
                        && outside.span.end <= stmt.span.end) =>
            {
                Err(Outside::new(&outside.construct, stmt.span))
            }
            other => other,
        }
    }
    /// The statements of a body that no path has to run: an arm of an `if`,
    /// the body of a loop. Every construct that translates such a body goes
    /// through here, since a store by index into a list reads the depth
    /// ([`Builder::store_element`]).
    pub(super) fn conditional_body(
        &mut self,
        list: &[Stmt],
        script: &mut Script,
    ) -> Result<(), Outside> {
        self.conditional += 1;
        let result = self.stmts(list, script);
        self.conditional -= 1;
        result
    }
    fn one_statement(&mut self, stmt: &Stmt, script: &mut Script) -> Result<(), Outside> {
        match &stmt.node {
            StmtKind::Pass => {}
            // The parser turns the implicit return into a `return`; a bare
            // expression that remains is evaluated and its value dropped.
            StmtKind::Expr(expr) => {
                // The print service whose value is dropped is the
                // statement of the listings: the instruction alone.
                if let Some(args) = self.print_call(expr) {
                    self.print(expr, args, script)?;
                } else if let Some(place) = self.release_call(expr) {
                    self.release(stmt.span, place, script)?;
                } else {
                    self.expr(expr, script)?;
                }
            }
            _ => self.stmt(stmt, script)?,
        }
        Ok(())
    }
    /// `let name [: int] = value` (AZ-0145: with the forms of the explicit
    /// domain, inside a `mem explicit` function only).
    fn let_binding(
        &mut self,
        name: &str,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let at = self.lines.position(span.start);
        if self.explicit && self.is_owner(name) {
            return Err(Outside::new(
                &format!("a `let` that rebinds the owner `{name}`"),
                span,
            ));
        }
        match &value.node {
            ExprKind::Alloc { .. } => {
                return Err(if self.explicit {
                    Outside::new(
                        "`alloc T(v)` outside the initialization of an owner (`own o = alloc T(v)` or `o = alloc T(v)`)",
                        value.span,
                    )
                } else {
                    mem_exit(describe_explicit_expr(value), value.span)
                });
            }
            ExprKind::Borrow { place } => {
                if !self.explicit {
                    return Err(mem_exit(describe_explicit_expr(value), value.span));
                }
                return self.borrow_into(name, place, value.span, script);
            }
            // A4: an owner is never copied into another local; the IR has no
            // form for a move between owners and the slot of the target
            // would be released without having been written.
            ExprKind::Name(source) if self.explicit && self.is_owner(source) => {
                return Err(Outside::new(
                    &format!(
                        "the owner `{source}` read as a value into `{name}`: an owner is moved \
                         between owners by no form of this slice (a move between owners is refused)"
                    ),
                    value.span,
                ));
            }
            ExprKind::Name(source) if self.explicit && self.references.contains(source) => {
                let value = self.env[source].clone();
                return self.copy_reference(name, source, value, span, script);
            }
            _ => {}
        }
        let bound = self.expr(value, script)?;
        if self.explicit && self.references.contains(name) {
            return Err(Outside::new(
                &format!(
                    "a value that is not a reference bound to `{name}`, which is a reference local"
                ),
                span,
            ));
        }
        self.store_module_binding(name, &bound, span);
        self.env.insert(name.to_owned(), bound);
        script.local(name, at);
        Ok(())
    }
    pub(super) fn stmt(&mut self, stmt: &Stmt, script: &mut Script) -> Result<(), Outside> {
        let span = stmt.span;
        let at = self.lines.position(span.start);
        match &stmt.node {
            StmtKind::OwnAlloc {
                name,
                ty,
                value,
                align,
            } if self.explicit => {
                let element = Self::element_type(ty, *align, span)?;
                let value = self.element_value(value, &element, span, script)?;
                self.declare_owner(name, Some(element.clone()), span, script)?;
                self.bind_owner(name, value, element, span, script)
            }
            StmtKind::OwnDecl { name, ty } if self.explicit => {
                let element = match ty {
                    None => None,
                    Some(written) => Some(Self::element_type(written, None, span)?),
                };
                self.declare_owner(name, element, span, script)
            }
            // An owner outside a `mem explicit` function: E-MEM-EXIT.
            StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => {
                Err(mem_exit(explicit_statement(stmt), span))
            }
            StmtKind::Let { name, ty, value } => {
                if self.is_parameter(name) {
                    return Err(Outside::new(
                        &format!("a `let` that shadows the parameter `{name}`"),
                        span,
                    ));
                }
                // The annotation of a `let` (AZ-0208): `int` and `string` are
                // admitted and decide nothing; `T?` declares the name.
                let declared = nullable::let_type(ty, span)?;
                if let Some(declared) = declared {
                    self.declared.insert(name.clone(), declared);
                }
                self.let_binding(name, value, span, script)?;
                nullable::check_stored(self, name, &self.env[name], span)
            }
            StmtKind::Assign { target, value } => {
                let AssignTarget::Name(name) = target else {
                    // `xs[i] = v` (AZ-0099, slice 4b): `list.set`; `d[k] = v`
                    // (slice 4d): `dict.set`.
                    let AssignTarget::Index { object, index } = target else {
                        // `d.name = v` on a dict the translation knows (AZ-0099,
                        // slice 4d): `d["name"] = v` through `dict.set`;
                        // `p.x = v` on an instance (AZ-0158) through R49.
                        let AssignTarget::Attr { object, field } = target else {
                            return Err(Outside::new("an assignment to a field", span));
                        };
                        return self.attribute_assign(object, field, value, span, script);
                    };
                    return self.collection_index_assign(object, index, value, span, script);
                };
                // The native entry defines a name nothing defined yet, as the
                // interpreter does (`x = 1` at the top level of a file).
                if !self.env.contains_key(name) && !self.executable() {
                    return Err(Outside::new(
                        &format!(
                            "an assignment to `{name}`, which is not a local of the function \
                             ({NOT_A_LOCAL_OF_A_VERIFIED_FILE}: `let {name} = …`)"
                        ),
                        span,
                    ));
                }
                // VERIFY-24, F4.2: an owner holds a block of the explicit
                // domain alone; the allocation is the one assignment it takes
                // (a move between owners is refused below, A4).
                let moves_an_owner =
                    matches!(&value.node, ExprKind::Name(source) if self.is_owner(source));
                if self.explicit
                    && self.is_owner(name)
                    && !matches!(value.node, ExprKind::Alloc { .. })
                    && !moves_an_owner
                {
                    return Err(Outside::new(
                        &format!(
                            "a value of another kind assigned to the owner `{name}`: \
                             an owner holds a block of the explicit domain alone, allocated by \
                             `own {name} = alloc T(v)` or `{name} = alloc T(v)`"
                        ),
                        span,
                    ));
                }
                match &value.node {
                    // The explicit domain (AZ-0145): an allocation into an
                    // owner declared alone, a borrow into a reference.
                    ExprKind::Alloc {
                        ty,
                        value: init,
                        align,
                    } => {
                        if !self.explicit {
                            return Err(mem_exit(describe_explicit_expr(value), value.span));
                        }
                        let element = Self::element_type(ty, *align, value.span)?;
                        let init = self.element_value(init, &element, value.span, script)?;
                        if !self.is_owner(name) {
                            return Err(Outside::new(
                                &format!(
                                    "an allocation into `{name}`, which is not an owner declared with `own`"
                                ),
                                span,
                            ));
                        }
                        return self.bind_owner(name, init, element, span, script);
                    }
                    ExprKind::Borrow { place } => {
                        if !self.explicit {
                            return Err(mem_exit(describe_explicit_expr(value), value.span));
                        }
                        return self.borrow_into(name, place, span, script);
                    }
                    // A parameter is assigned as a local is (decision D0024):
                    // its name then names the new value on the paths that follow.
                    ExprKind::Name(source) => {
                        // A4: a move between owners is refused by name.
                        if self.explicit && self.is_owner(source) {
                            return Err(Outside::new(
                                &format!(
                                    "a move of the owner `{source}` into `{name}`: a move between owners \
                                     is refused in this slice (the Typed IR has no form for it, and the \
                                     slot of `{name}` would be released without having been written)"
                                ),
                                span,
                            ));
                        }
                        if self.explicit && self.references.contains(source) {
                            let value = self.env[source].clone();
                            return self.copy_reference(name, source, value, span, script);
                        }
                        let defined = self.is_defined(name);
                        let source_value = self.name(source, value.span, script)?;
                        if self.explicit && self.references.contains(name) {
                            return Err(Outside::new(
                                &format!(
                                    "a value that is not a reference assigned to `{name}`, which is a reference local"
                                ),
                                span,
                            ));
                        }
                        nullable::check_stored(self, name, &source_value, span)?;
                        self.store_module_binding(name, &source_value, span);
                        self.env.insert(name.clone(), source_value);
                        if !defined {
                            script.local(name, at);
                        } else if self.holds_a_place(source) {
                            script.copy(name, source, at);
                        } else {
                            // The source is a module-level binding: the local
                            // is written with a value that is no place of the
                            // frame.
                            script.write(name, at);
                        }
                    }
                    _ => {
                        let defined = self.is_defined(name);
                        let value = self.expr(value, script)?;
                        if self.explicit && self.references.contains(name) {
                            return Err(Outside::new(
                                &format!(
                                    "a value that is not a reference assigned to `{name}`, which is a reference local"
                                ),
                                span,
                            ));
                        }
                        nullable::check_stored(self, name, &value, span)?;
                        self.store_module_binding(name, &value, span);
                        self.env.insert(name.clone(), value);
                        self.assigned(name, defined, script, at);
                    }
                }
                Ok(())
            }
            StmtKind::AugAssign { target, op, value } => {
                let Some(current) = self.env.get(target).cloned() else {
                    return Err(Outside::new(
                        &format!(
                            "an augmented assignment to `{target}`, which is not a local of the \
                             function ({NOT_A_LOCAL_OF_A_VERIFIED_FILE})"
                        ),
                        span,
                    ));
                };
                script.read(target, at);
                let rhs = self.expr(value, script)?;
                let result = self.binary(*op, current, rhs, span)?;
                self.division_edge(*op, at, script);
                nullable::check_stored(self, target, &result, span)?;
                self.store_module_binding(target, &result, span);
                self.env.insert(target.clone(), result);
                script.write(target, at);
                Ok(())
            }
            StmtKind::Return(value) => self.return_value(value.as_ref(), script, span),
            // A `match` with literal arms and an optional `else` (AZ-0169): the
            // native entry alone, a function alone — the top level keeps the
            // refusal of the gate, and the verification keeps its refusal by
            // name. Inside a `mem explicit` function the statement is refused
            // by name, as a loop is: the ownership facts of its arms wait.
            StmtKind::Match { .. } if self.explicit => {
                Err(Outside::new(match_statement::IN_EXPLICIT, span))
            }
            StmtKind::Match {
                expr,
                arms,
                else_body,
            } if self.executable() && !self.module_body => {
                self.match_statement(expr, arms, else_body.as_deref(), span, script)
            }
            StmtKind::If {
                condition,
                then_body,
                elif_clauses,
                else_body,
            } => self.if_chain(
                condition,
                then_body,
                elif_clauses,
                else_body.as_deref(),
                span,
                script,
                false,
            ),
            // AZ-0145, section 3.6 rule 8: the ownership facts of the native
            // entry are straight-line until a later slice records a loop as
            // the builder's `loop_`, so a loop inside an explicit function is
            // refused by name: a release placed from those facts could land
            // inside the body of the loop.
            StmtKind::While { .. } | StmtKind::Until { .. } | StmtKind::Repeat { .. }
                if self.explicit =>
            {
                Err(Outside::new(
                    &format!(
                        "{}, which the first slice refuses inside a `mem explicit` function: the \
                         ownership facts of a loop wait for a later slice",
                        describe_stmt(stmt)
                    ),
                    span,
                ))
            }
            StmtKind::While { condition, body } if self.executable() => self.loop_shape(
                Head::Condition {
                    condition,
                    inverted: false,
                },
                body,
                span,
                script,
            ),
            StmtKind::Until { condition, body } if self.executable() => self.loop_shape(
                Head::Condition {
                    condition,
                    inverted: true,
                },
                body,
                span,
                script,
            ),
            StmtKind::Repeat { count, body } if self.executable() => {
                self.loop_shape(Head::Count(count), body, span, script)
            }
            // `for name in xs` over a list the translation knows (AZ-0099,
            // slice 4c): the shape of `repeat`, with the count read once through
            // R24 and the element read through R25 at the start of the body.
            // The loop variable lives in the body alone, so one that already
            // names a local is refused: a read after the loop would find the
            // old value. Any other iterable keeps the refusal by name, which
            // names a name it could not take and its kind (`for_refused`).
            StmtKind::For { name, iter, body } if self.executable() => {
                match self.for_list(iter, script)? {
                    Some(list) => {
                        // The head the loop takes, which the refusal of the
                        // loop variable names (the decision (550)).
                        let string = self.is_string(&list);
                        if self.env.contains_key(name) {
                            return Err(Outside::new(
                                &format!(
                                    "the loop variable `{name}` of a `for` loop over {}, which is \
                                     already a local of the function: the loop variable lives in the \
                                     body of the loop alone in this slice",
                                    if string { "a string" } else { "a list" }
                                ),
                                span,
                            ));
                        }
                        let given = if string {
                            Head::String {
                                string: list.clone(),
                                name: name.clone(),
                            }
                        } else {
                            Head::List {
                                list,
                                name: name.clone(),
                            }
                        };
                        self.loop_shape(given, body, span, script)
                    }
                    None => Err(Outside::new(
                        &self
                            .for_refused(iter)
                            .unwrap_or_else(|| describe_stmt(stmt)),
                        span,
                    )),
                }
            }
            // `unless cond: body else: other` is an `if` whose edges are swapped.
            StmtKind::Unless {
                condition,
                body,
                else_body,
            } if self.executable() => self.if_chain(
                condition,
                body,
                &[],
                else_body.as_deref(),
                span,
                script,
                true,
            ),
            StmtKind::Break if self.executable() => self.leave_loop(true, span),
            StmtKind::Continue if self.executable() => self.leave_loop(false, span),
            // A destructuring assignment (AZ-0156), with `let` or without.
            StmtKind::LetDestruct { pattern, value } if self.executable() => {
                self.destructure(pattern, value, span, script)
            }
            // A class declared at the top level of the file (AZ-0158): the
            // module body declares it. The verification refuses it by name,
            // as the body of a function refuses a class declared inside it.
            StmtKind::ClassDef(class) => {
                if !self.module_body {
                    return Err(Outside::new("a class definition inside a function", span));
                }
                // The verification refuses a class of the top level by the
                // name the gate gives it.
                if !self.executable() {
                    return Err(Outside::new("a class definition", span));
                }
                if !self
                    .classes
                    .is_some_and(|classes| classes.declares_at(span))
                {
                    return Err(Outside::new(CLASS_IN_A_BLOCK, span));
                }
                self.class_declaration(class, span, script)
            }
            // A `try` statement with its clauses and a `raise` (AZ-0157): the
            // native entry alone; the verification keeps its refusal by name.
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } if self.executable() => self.try_statement(
                body,
                catch_clause.as_ref(),
                finally_body.as_deref(),
                span,
                script,
            ),
            StmtKind::Raise(expr) if self.executable() => self.raise_value(expr, script, span),
            // A function defined inside a function (AZ-0168): the native
            // entry alone; the verification, and the module body (a function
            // is declared at the top level of the file alone), keep the
            // refusal by name.
            StmtKind::FnDef(def) if self.executable() && !self.module_body => {
                self.nested_function(def, span, script)
            }
            _ => Err(Outside::new(&describe_stmt(stmt), span)),
        }
    }
    /// `raise v` (AZ-0157): the value is boxed unless it is a box already,
    /// and `raise.value` ends the path with it. R44 stores the code 8 and
    /// `type error: <v>`, where `<v>` is the value as the print service
    /// spells it; the error edge follows, and an uncaught `raise` ends the
    /// program with that text and the status 1. A body that raised is left
    /// where a `return` leaves it: the statements after it are dead code.
    /// Inside a `mem explicit` function the statement is refused by name
    /// (E-MEM-MANAGED).
    fn raise_value(&mut self, expr: &Expr, script: &mut Script, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_path_refusal(
                    "a `raise` statement inside a `mem explicit` function",
                    "the error it raises is taken up by the error services of the runtime, whose \
                     texts are managed strings on the managed heap",
                ),
                span,
            ));
        }
        let value = self.expr(expr, script)?;
        // A value of the explicit domain is never boxed (V12).
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "{}, raised: a value of the explicit memory domain is never boxed",
                    describe_type(&ty)
                ),
                expr.span,
            ));
        }
        let boxed = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, expr.span)
        };
        self.raising = true;
        self.terminate(Terminator::RaiseValue {
            value: boxed,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
    }
    fn return_value(
        &mut self,
        expr: Option<&Expr>,
        script: &mut Script,
        span: Span,
    ) -> Result<(), Outside> {
        // A path that returns no value is not a path whose `result` an
        // `ensures` clause could state.
        if expr.is_none() && self.result_required {
            return Err(Outside::new(
                "a `return` without a value, in a function that has an `ensures` clause",
                span,
            ));
        }
        // `return print(x)` returns the null value (PRN-1): the print is
        // emitted, and the native entry has no constant for the value.
        let printed = match expr {
            Some(expr) if self.executable() && self.print_call(expr).is_some() => {
                let args = self.print_call(expr).expect("a call of `print`");
                self.print(expr, args, script)?;
                true
            }
            _ => false,
        };
        let mut value = match expr {
            Some(expr) if !printed => {
                let value = self.expr(expr, script)?;
                // A value of the explicit domain does not leave its function
                // (V12): an owner or a reference returned is refused by name.
                let ty = self.type_of(&value);
                if ty.is_explicit() {
                    return Err(Outside::new(
                        &format!(
                            "{}, returned: a value of the explicit memory domain does not cross a \
                             function boundary",
                            describe_type(&ty)
                        ),
                        expr.span,
                    ));
                }
                // A function whose result is annotated `list` returns a list
                // on some path (VERIFY-49, F2): a scalar returned where no
                // path returns a list is a type error by name, decided at
                // the end of the function (`translate_in`). A scalar returned
                // beside a list is boxed at its `ret` (RTMEM-29).
                // A tuple where the result is annotated `list` or `dict`
                // (the decision (504)): `return a, b` returns a tuple.
                if self.list_result && self.tuples.contains(&value) {
                    return Err(Outside::new(
                        &format!(
                            "a tuple returned in a function whose result is annotated `{}`: \
                             `return a, b` returns a tuple, which is no {}",
                            self.result_kind, self.result_kind
                        ),
                        expr.span,
                    ));
                }
                if self.list_result && !self.is_box(&value) {
                    self.scalar_return.get_or_insert((expr.span, ty.clone()));
                } else if self.list_result {
                    self.list_returned = true;
                }
                Some(value)
            }
            _ => None,
        };
        // The function this `return` names (AZ-0357; the decision (B-71)): a
        // lambda is the function it is lifted into, and a name that resolves
        // to a function of the file is that function. A call, a parameter, a
        // local, a value read from a module-level binding or any other
        // expression names none: a function one of whose `return`s is one of
        // them keeps `dyn.call` for the calls through its result.
        let named = match (expr.filter(|_| !printed), &value) {
            (Some(expr), Some(value)) => match &expr.node {
                ExprKind::Lambda { .. } => self.function_of.get(value).cloned(),
                ExprKind::Name(name)
                    if !self.env.contains_key(name) && self.is_function_of_file(name) =>
                {
                    Some(name.clone())
                }
                _ => None,
            },
            _ => None,
        };
        // The declared result decides (AZ-0208): a value of a nullable type
        // that no test narrowed, or the null, is refused where the result is
        // not nullable; a member scalar of a declared `T?` crosses its `ret`
        // as the box of the union.
        if let Some(declared) = self.declared_result.clone()
            && let Some(returned) = value.as_ref()
            && !self.unknown.contains(returned)
        {
            if let Some(message) =
                nullable::return_refusal(&self.type_of(returned), &declared, &self.function)
            {
                return Err(Outside::new(&message, span));
            }
            if nullable::member_returned(&self.type_of(returned), &declared) {
                value = Some(self.boxed_as(returned, declared, span));
            }
        }
        // In a function annotated `-> int`, the annotation is a checked
        // contract for a box, in a method as in a function of the top level:
        // a `return` of a box gives an `int`
        // through one `unbox -> int`, whose kind test R16 raises at run time
        // on a box of another kind (`type error: expected int, got <kind>`);
        // the dynamic arithmetic on two fields the class does not state
        // to hold an `int` crosses the annotation that way. A box that never
        // gives an `int` — a union with no `int` member, a function value —
        // is refused by name. Inside a `mem explicit` function the kind test
        // is a service call, which the domain refuses: the box is refused by
        // name there too. A value whose type is open waits for the pass that
        // settles it.
        if self.int_result
            && let Some(returned) = value.as_ref()
            && !self.unknown.contains(returned)
            && self.is_box(returned)
        {
            let ty = self.type_of(returned);
            let no_int_member =
                matches!(&ty, Type::Union(members) if !members.contains(&Type::Int));
            let gives_an_int =
                matches!(ty, Type::Dynamic) || matches!(&ty, Type::Union(_)) && !no_int_member;
            if !gives_an_int || self.explicit {
                let cause = if self.explicit {
                    "a box does not cross it inside a `mem explicit` function, where the kind \
                     test is a call of a service"
                } else if no_int_member {
                    "no member of the union is an `int`, so a box of it never gives an `int`"
                } else {
                    "a value of this type is never an `int`"
                };
                return Err(Outside::new(
                    &format!(
                        "`return` of {} in `{}`, a function annotated `-> int`: every `return` of \
                         the function gives an `int`; the annotation is a checked contract, and \
                         {cause}",
                        describe_type(&ty),
                        self.function
                    ),
                    span,
                ));
            }
            value = Some(self.compute_typed(
                "unbox.",
                Op::Unbox {
                    operand: returned.clone(),
                },
                Type::Int,
                span,
            ));
        }
        let at = self.lines.position(span.start);
        // A bare name that is a local of the function is returned by its
        // name. A module-level binding is no local of the function: its
        // return is recorded as the return of any other expression is.
        match expr.filter(|_| !printed).map(|expr| &expr.node) {
            Some(ExprKind::Name(name)) if self.holds_a_place(name) => {
                script.return_(Some(name), at)
            }
            Some(_) => {
                let temp = self.fresh_name(".ret");
                script.local(&temp, at);
                script.return_(Some(&temp), at);
            }
            None => script.return_(None, at),
        }
        // Every `return` of a function annotated `-> str` gives a `str` (AZ-0191,
        // the decision (544)).
        if self.str_result {
            value = self.string_returned(value, span)?;
        }
        match &value {
            Some(value) if self.unknown.contains(value) => {
                self.returned_unknown = true;
                self.returned_functions.push(None);
            }
            Some(value) => {
                self.returned.push(self.type_of(value));
                self.returned_functions.push(named);
            }
            None => self.returned_none = true,
        }
        self.record_return();
        self.terminate(Terminator::Ret {
            value,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
    }
    /// Every `return` of a function annotated `-> str` gives a `str` (AZ-0191,
    /// the decision (544)): a literal, a parameter or local typed `str`, a
    /// call of a `-> str` function; a value whose type is open is read as a
    /// `str`. A computed string (a concatenation, an interpolation, a slice
    /// or a repeat) is a string box the Typed IR types `dynamic`: it is
    /// returned as a `str`, and the verifier admits the box at the `ret`
    /// when the string analysis proves it (AZ-0199, the decision (554)).
    /// A value of another type, and a `return` without a value, are refused
    /// by name at their position.
    fn string_returned(
        &mut self,
        value: Option<ValueId>,
        span: Span,
    ) -> Result<Option<ValueId>, Outside> {
        let Some(value) = value else {
            return Err(Outside::new(
                &format!(
                    "a `return` without a value in `{}`, a function annotated `-> str`: every \
                     `return` of the function gives a `str`",
                    self.function
                ),
                span,
            ));
        };
        if self.type_of(&value) == Type::Str {
            return Ok(Some(value));
        }
        if self.unknown.contains(&value) {
            self.types.insert(value.clone(), Type::Str);
            return Ok(Some(value));
        }
        if self.is_string(&value) {
            // A computed string crosses the boundary as the result of a `-> str`
            // function (AZ-0199, the decision (554)): the verifier admits the
            // `dynamic` box at the `ret` when the string analysis proves it,
            // as it proves an argument of a `str` parameter (AZ-0140).
            self.types.insert(value.clone(), Type::Str);
            return Ok(Some(value));
        }
        Err(Outside::new(
            &format!(
                "`return` of {} in `{}`, a function annotated `-> str`: every `return` of the \
                 function gives a `str`",
                describe_type(&self.type_of(&value)),
                self.function
            ),
            span,
        ))
    }
    /// `if cond: body elif ..: .. else: ..`, and `unless cond: body else: ..`
    /// whose two edges are swapped: the head reads the condition, then the
    /// join of the two paths is [`Self::branch_join`], read by an `if`, an
    /// `unless` and a `match` alike.
    #[allow(clippy::too_many_arguments)]
    fn if_chain(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        elifs: &[(Expr, Vec<Stmt>)],
        else_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
        unless: bool,
    ) -> Result<(), Outside> {
        let header_at = self.point();
        let cond = self.condition(condition, script)?;
        self.branch_join(
            cond,
            Header {
                expr: condition,
                at: header_at,
                inverted: unless,
            },
            Then::Body(then_body),
            Rest::Elifs { elifs, else_body },
            None,
            "defined in one arm of an `if` only",
            span,
            script,
        )
    }
    /// The join of the two paths of a branch, the one skeleton read by the
    /// `if`, the `unless` and the arms of a `match` (AZ-0169): the edge
    /// `br cond` ends the open block; the true edge opens `then` — the body
    /// of the construct, or the `if` of a guard ([`Then`], AZ-0217) — and
    /// the false edge the continuation `rest`; each path is translated with
    /// the names the statement started with, its tail and its events of the
    /// ownership facts are taken, and the two paths join at `merge` through
    /// [`Self::merge_paths`], whose refusal of a local of one path only names
    /// `one_path`. `after` continues in the block of the join once the two
    /// paths are merged: the next arms of a `match` after a guarded arm,
    /// whose two false edges — the one of the comparison and the one of the
    /// guard — both reach them; `None` when the construct ends at its join.
    /// A repair of the join reaches every construct. `header` gives the
    /// position of the expression read to decide, for the ownership tables,
    /// and `span` the position of the statement for the branch event.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn branch_join(
        &mut self,
        cond: ValueId,
        header: Header<'_>,
        then: Then<'_>,
        rest: Rest<'_>,
        after: Option<Rest<'_>>,
        one_path: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let Header {
            expr,
            at: header_at,
            inverted,
        } = header;
        self.header(expr, header_at);
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let then_label = self.fresh_label();
        let else_label = self.fresh_label();
        let merge = self.fresh_label();
        // An `unless` runs its body when the condition is false: the two edges
        // are swapped.
        let (then_target, else_target) = if inverted {
            (else_label.clone(), then_label.clone())
        } else {
            (then_label.clone(), else_label.clone())
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_target,
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_target,
                args: Vec::new(),
            },
            loc,
        });
        // A null test on a name narrows it in each arm (AZ-0208): the null
        // where the test holds, an `unbox` to `T` where it does not. The
        // test is read before the arms rebind the names.
        let narrowed = nullable::null_test(self, expr);
        let before = self.env.clone();
        let mark = script.mark();
        self.arms += 1;

        self.start(then_label);
        if let Some(test) = narrowed.as_ref() {
            nullable::narrow(self, test, test.null_when_true != inverted, expr.span)?;
        }
        let then_result = match then {
            Then::Body(body) => self.conditional_body(body, script),
            Then::Guard { expr: guard, body } => {
                // The guard of an arm is an `if` nested in the true path of
                // the comparison of its pattern (AZ-0217): its condition is
                // read once here, the body of the arm runs on its true edge
                // and an empty path answers its false edge; the two paths
                // join, and the next arms continue after the join of the
                // arm (`after`), as a statement follows an `if`: a pattern
                // that matched and a guard that failed reach them as a
                // pattern that did not. The guard is the header of its join,
                // so a null test in it narrows the name it tests in the body.
                let guard_at = self.point();
                let guard_cond = self.condition(guard, script)?;
                self.branch_join(
                    guard_cond,
                    Header {
                        expr: guard,
                        at: guard_at,
                        inverted: false,
                    },
                    Then::Body(body),
                    Rest::Elifs {
                        elifs: &[],
                        else_body: None,
                    },
                    None,
                    one_path,
                    span,
                    script,
                )
            }
        };
        let env_then = std::mem::replace(&mut self.env, before.clone());
        let next = self.fresh_label();
        let then_tail = self.take(next);
        let then_events = script.cut(mark);
        let then_dead = self.dead;

        self.start(else_label);
        if let Some(test) = narrowed.as_ref() {
            nullable::narrow(self, test, test.null_when_true == inverted, expr.span)?;
        }
        let else_result = rest.translate(self, span, script);
        let env_else = std::mem::replace(&mut self.env, before.clone());
        self.arms -= 1;
        let next = self.fresh_label();
        let else_tail = self.take(next);
        let else_events = script.cut(mark);
        let else_dead = self.dead;

        then_result?;
        else_result?;

        let merged_names = self.merge_paths(
            env_then, env_else, then_tail, else_tail, then_dead, else_dead, merge, one_path, span,
        )?;
        script.branch(&cond_local, then_events, else_events, merged_names, at);
        // The continuation after the join runs in the merge block.
        if let Some(after) = after {
            return after.translate(self, span, script);
        }
        Ok(())
    }
    /// Joins the two paths of a construct at the block `merge`, a label the
    /// caller took before it translated the paths: the arms of an `if`
    /// ([`Self::if_chain`]) or the normal path and the catch path of a `try`
    /// ([`Self::try_statement`]). `left_tail` and `right_tail` are the open
    /// blocks the two paths ended in; a path is dead when it ended with a
    /// `return` or a `raise` and reaches nothing. The tails end with a jump
    /// to `merge`, whose parameters carry every name the two paths bind to
    /// different values, typed as the two values when they agree and
    /// `dynamic` otherwise — save a name declared `T?`, which takes its
    /// declared union ([`nullable::join_type`]); a name the two paths bind to
    /// the same value keeps it. A module-level binding annotated `T?` one
    /// path narrowed while the other holds no entry for it is read anew
    /// after the join, as its declared union. The builder continues in the
    /// merge block. Returns the names the paths write at the join, for the
    /// ownership facts; `one_path` names, in the refusal, a local that one
    /// path alone defines while the other reaches the join.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn merge_paths(
        &mut self,
        left_env: HashMap<String, ValueId>,
        right_env: HashMap<String, ValueId>,
        left_tail: Pending,
        right_tail: Pending,
        left_dead: bool,
        right_dead: bool,
        merge: Label,
        one_path: &str,
        span: Span,
    ) -> Result<Vec<String>, Outside> {
        let loc = self.lines.loc(span.start);
        let mut names: Vec<String> = left_env.keys().chain(right_env.keys()).cloned().collect();
        names.sort();
        names.dedup();
        let mut params = Vec::new();
        let mut left_args = Vec::new();
        let mut right_args = Vec::new();
        let mut merged = Vec::new();
        // The sides boxed for a declared union (AZ-0208): the side, the index
        // of its argument, its value and the union.
        let mut boxed_sides: Vec<(bool, (usize, ValueId), Type)> = Vec::new();
        for name in names {
            // A path holds no entry for a module-level binding annotated `T?`
            // where no test narrowed it. When the other path is dead, or is
            // live and holds a narrowing of the name, nothing merges: the
            // name is read anew after the join, as its declared union — never
            // `dynamic`, never refused as a local of one path. A narrowing of
            // the one live path is kept when the other is dead, and a store
            // of a live path is kept always, as the arms below decide
            // ([`nullable::read_anew`]).
            let binding = nullable::declared_binding(self, &name);
            let (left_entry, right_entry) =
                match (left_env.get(&name), right_env.get(&name), binding.as_ref()) {
                    (Some(left_value), None, Some(_))
                        if left_dead || nullable::read_anew(self, left_value, right_dead) =>
                    {
                        continue;
                    }
                    (None, Some(right_value), Some(_))
                        if right_dead || nullable::read_anew(self, right_value, left_dead) =>
                    {
                        continue;
                    }
                    (left_entry, right_entry, _) => (left_entry.cloned(), right_entry.cloned()),
                };
            match (&left_entry, &right_entry) {
                // A local assigned the same value in both arms keeps that value
                // after the merge (VERIFY-49, F6): the value is defined before
                // the `if`, no block parameter is needed, and the name is bound
                // at the join as the names the edges carry are.
                (Some(left_value), Some(right_value)) if left_value == right_value => {
                    merged.push((name.clone(), left_value.clone()));
                }
                // A dead path binds nothing at the join (AZ-0218, the decision
                // (576)): when one path returned, raised or left the loop, the
                // name keeps the binding of the live path, as a test narrowed
                // it in the arm — no union and no second `unbox`. A local of
                // the explicit domain keeps its merge (the ownership facts).
                (Some(_), Some(right_value)) if left_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), right_value.clone()));
                }
                (Some(left_value), Some(_)) if right_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), left_value.clone()));
                }
                (Some(left_value), Some(right_value)) => {
                    let value = self.fresh_value(&format!("{name}."));
                    // The parameter has the type of the two values when
                    // they agree, and `dynamic` otherwise.
                    let left_ty = self.type_of(left_value);
                    let right_ty = self.type_of(right_value);
                    // An owner or a reference of the explicit domain merges
                    // with a value of its own type only: it never becomes a
                    // box (V12).
                    if self.explicit
                        && left_ty != right_ty
                        && (left_ty.is_explicit() || right_ty.is_explicit())
                    {
                        return Err(Outside::new(
                            &format!(
                                "the local `{name}`, which holds {} in one arm of the `if` and {} in the other",
                                describe_type(&left_ty),
                                describe_type(&right_ty)
                            ),
                            span,
                        ));
                    }
                    // A declared nullable name merges two of its values — two
                    // of its members, or a member and the union itself — into
                    // its declared union (AZ-0208): the side that is not a box
                    // is boxed on its edge, in its own tail.
                    let declared =
                        nullable::join_type(&left_ty, &right_ty, self.declared.get(&name));
                    let ty = declared.clone().unwrap_or(if left_ty == right_ty {
                        left_ty.clone()
                    } else {
                        Type::Dynamic
                    });
                    let mut box_left = None;
                    let mut box_right = None;
                    // The null is its box already: it crosses as it is.
                    if declared.is_some() {
                        if !self.is_box(left_value) && self.type_of(left_value) != Type::None {
                            box_left = Some((left_args.len(), left_value.clone()));
                        }
                        if !self.is_box(right_value) && self.type_of(right_value) != Type::None {
                            box_right = Some((right_args.len(), right_value.clone()));
                        }
                    }
                    boxed_sides.extend(box_left.map(|side| (true, side, ty.clone())));
                    boxed_sides.extend(box_right.map(|side| (false, side, ty.clone())));
                    params.push(Param {
                        name: value.clone(),
                        ty: ty.clone(),
                    });
                    self.types.insert(value.clone(), ty);
                    // A built string that crosses the edge (AZ-0140): the
                    // parameter is a string when a path passes one; the
                    // verifier decides whether every edge into the block
                    // passes a string box. A box read from a module-level
                    // slot alone keeps the parameter unproved (the decision
                    // (556)).
                    if self.is_proven_string(left_value) || self.is_proven_string(right_value) {
                        self.built_strings.insert(value.clone());
                    } else if self.is_string(left_value) || self.is_string(right_value) {
                        self.loaded_strings.insert(value.clone());
                    }
                    // The two values the edges pass: proved a string box on
                    // every path when both are (AZ-0200).
                    self.note_string_join(value.clone(), left_value.clone(), right_value.clone());
                    left_args.push(left_value.clone());
                    right_args.push(right_value.clone());
                    // A2: a binding of an owner local is known to the lowering
                    // by the values bound to the local, the merged one included.
                    if let Some(index) = self.owner_index(&name) {
                        self.owners[index].values.push(value.clone());
                    }
                    merged.push((name, value));
                }
                // A2: an owner local bound in one arm only is neither refused
                // nor merged. The frame slot of the owner keeps what the arm
                // stored into it, and the releases the analysis placed under a
                // drop flag read that slot; the local has no value of the IR
                // after the join, so a use of it is refused where it is read.
                (Some(_), None) | (None, Some(_)) if self.explicit && self.is_owner(&name) => {}
                // A path that returns is dead (AZ-0140; F1 of VERIFY-58): no
                // edge of it reaches the merge, so the name the live path
                // defines alone merges as the live path bound it — unless it is
                // a local of the explicit domain (an owner or a reference):
                // that local is never merged (the arm above), and a reference
                // defined by the live path alone is refused like any local of
                // one path, since the replay declares it in that path only.
                (None, Some(right_value)) if left_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), right_value.clone()))
                }
                (Some(left_value), None) if right_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), left_value.clone()))
                }
                _ => {
                    return Err(Outside::new(
                        &format!("the local `{name}`, {one_path}"),
                        span,
                    ));
                }
            }
        }
        let jump = |args| Terminator::Jump {
            target: merge.clone(),
            args,
            loc,
        };
        let mut left_tail = left_tail;
        let mut right_tail = right_tail;
        // A scalar side of a declared union crosses as its box, in the tail
        // of its path when an edge leaves it (AZ-0208).
        for (is_left, (index, value), ty) in boxed_sides {
            let closes = if is_left {
                !left_dead || !left_tail.instrs.is_empty()
            } else {
                !right_dead || !right_tail.instrs.is_empty()
            };
            if !closes {
                continue;
            }
            let (boxed, instruction) = self.box_of(&value, ty, span);
            if is_left {
                left_tail.instrs.push(instruction);
                left_args[index] = boxed;
            } else {
                right_tail.instrs.push(instruction);
                right_args[index] = boxed;
            }
        }
        // The native entry: when both paths are dead, no edge reaches the
        // merge; the paths are left as they ended, and the function does not
        // end without a `return`.
        let all_dead = left_dead && right_dead && self.executable();
        if !all_dead {
            // A path that returns leaves a tail no edge reaches and that
            // holds nothing: the block `terminate` opened after its `ret`, or
            // the merge of a nested construct whose every path returns. It is
            // left out, as `finish` leaves the last block of a function out
            // (VERIFY-63, R1); a tail that holds instructions is closed.
            if !left_dead || !left_tail.instrs.is_empty() {
                self.close(left_tail, jump(left_args));
            }
            if !right_dead || !right_tail.instrs.is_empty() {
                self.close(right_tail, jump(right_args));
            }
        }
        self.start(merge);
        self.current.params = params;
        // The names the facts write at the join: the copied locals alone; an
        // owner or a reference keeps what its paths did (AZ-0145).
        let merged_names: Vec<String> = merged
            .iter()
            .map(|(name, _)| name.clone())
            .filter(|name| !(self.explicit && self.is_explicit_local(name)))
            .collect();
        for (name, value) in merged {
            self.env.insert(name, value);
        }
        if all_dead {
            self.dead = true;
        }
        Ok(merged_names)
    }
}
