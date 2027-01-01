//! The names a list of statements reads, calls and binds, at any depth:
//! what a loop carries across its iterations ([`assigned_in`]), what the
//! top level binds ([`bindings_of`]) and what the body reads and calls, a
//! capture of a lambda or a parameter called as a function ([`uses_of`],
//! [`uses_of_expression`]). Three walks of the syntax tree that decide
//! nothing about values. It hands these four functions to the translation;
//! it reads no field of `Builder`.

use std::collections::BTreeSet;

use azro_ast::{AssignTarget, DestructPattern, Expr, ExprKind, Span, Stmt, StmtKind};

use super::interpolation;

/// The names a list of statements assigns: the targets of `let`, of an
/// assignment and of an augmented assignment, in the arms of its `if`
/// statements and in the bodies of its loops. A `while` loop carries them
/// across its iterations.
pub(super) fn assigned_in(list: &[Stmt]) -> BTreeSet<String> {
    fn walk(list: &[Stmt], names: &mut BTreeSet<String>) {
        for stmt in list {
            match &stmt.node {
                StmtKind::Let { name, .. } => {
                    names.insert(name.clone());
                }
                StmtKind::Assign {
                    target: AssignTarget::Name(name),
                    ..
                } => {
                    names.insert(name.clone());
                }
                StmtKind::AugAssign { target, .. } => {
                    names.insert(target.clone());
                }
                // A destructuring assignment binds each name of its pattern
                // (AZ-0156), as an assignment binds its target.
                StmtKind::LetDestruct { pattern, .. } => match pattern {
                    DestructPattern::List { names: bound, rest } => {
                        names.extend(bound.iter().cloned());
                        names.extend(rest.iter().cloned());
                    }
                    DestructPattern::Dict { entries, rest } => {
                        names.extend(entries.iter().map(|(_, alias)| alias.clone()));
                        names.extend(rest.iter().cloned());
                    }
                },
                StmtKind::If {
                    then_body,
                    elif_clauses,
                    else_body,
                    ..
                } => {
                    walk(then_body, names);
                    for (_, body) in elif_clauses {
                        walk(body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::While { body, .. }
                | StmtKind::Until { body, .. }
                | StmtKind::Repeat { body, .. }
                | StmtKind::For { body, .. } => walk(body, names),
                StmtKind::Unless {
                    body, else_body, ..
                } => {
                    walk(body, names);
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                // The arms and the `else` of a `match` (AZ-0169): a loop
                // around one carries what its arms assign.
                StmtKind::Match {
                    arms, else_body, ..
                } => {
                    for arm in arms {
                        walk(&arm.body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                // The `catch` and `finally` clauses of a `try` stay inline in
                // the function (AZ-0157): a loop around the `try` carries what
                // they assign. The body of the `try` is lifted into a function
                // of its own and assigns no local of the enclosing function.
                StmtKind::Try {
                    catch_clause,
                    finally_body,
                    ..
                } => {
                    if let Some(catch) = catch_clause {
                        walk(&catch.body, names);
                    }
                    if let Some(body) = finally_body {
                        walk(body, names);
                    }
                }
                _ => {}
            }
        }
    }
    let mut names = BTreeSet::new();
    walk(list, &mut names);
    names
}

/// The names the statements `list` bind, at any depth, with the span of the
/// statement that binds each: the targets of every assignment form, the
/// variable of a `for` loop and the bodies of a nested `try` (AZ-0157). The
/// body of a `try` is lifted into a function of its own, so a name it binds
/// that is a local of the enclosing function is refused by name.
pub(super) fn bindings_of(list: &[Stmt]) -> Vec<(String, Span)> {
    fn walk(list: &[Stmt], names: &mut Vec<(String, Span)>) {
        for stmt in list {
            let span = stmt.span;
            match &stmt.node {
                StmtKind::Let { name, .. } => names.push((name.clone(), span)),
                StmtKind::Assign {
                    target: AssignTarget::Name(name),
                    ..
                }
                | StmtKind::AugAssign { target: name, .. } => names.push((name.clone(), span)),
                StmtKind::LetDestruct { pattern, .. } => match pattern {
                    DestructPattern::List { names: bound, rest } => {
                        names.extend(bound.iter().map(|name| (name.clone(), span)));
                        names.extend(rest.iter().map(|name| (name.clone(), span)));
                    }
                    DestructPattern::Dict { entries, rest } => {
                        names.extend(entries.iter().map(|(_, alias)| (alias.clone(), span)));
                        names.extend(rest.iter().map(|name| (name.clone(), span)));
                    }
                },
                StmtKind::For { name, body, .. } => {
                    names.push((name.clone(), span));
                    walk(body, names);
                }
                StmtKind::If {
                    then_body,
                    elif_clauses,
                    else_body,
                    ..
                } => {
                    walk(then_body, names);
                    for (_, body) in elif_clauses {
                        walk(body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::Unless {
                    body, else_body, ..
                } => {
                    walk(body, names);
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::While { body, .. }
                | StmtKind::Until { body, .. }
                | StmtKind::Repeat { body, .. } => walk(body, names),
                StmtKind::Match {
                    arms, else_body, ..
                } => {
                    for arm in arms {
                        walk(&arm.body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::Try {
                    body,
                    catch_clause,
                    finally_body,
                } => {
                    walk(body, names);
                    if let Some(catch) = catch_clause {
                        walk(&catch.body, names);
                    }
                    if let Some(body) = finally_body {
                        walk(body, names);
                    }
                }
                _ => {}
            }
        }
    }
    let mut names = Vec::new();
    walk(list, &mut names);
    names
}

/// The type of the result of `op` in the fragment: `int` for an integer
/// literal or an integer operation (the unary `-` of the fragment), `bool`
/// for a comparison, `str` for a `const.str`, `none` for a `const.none` and
/// `dynamic` for the result of a call, which the frontend does not know.
/// The names the statements `list` read and the names they call, at any
/// depth (AZ-0066, slice 1): every name of an expression, and every name
/// that is the callee of a call. A lambda's body counts too: a name of the
/// enclosing function that a lambda reads is a capture, which the lambda
/// refuses by name.
pub(super) fn uses_of(list: &[Stmt]) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut uses = (BTreeSet::new(), BTreeSet::new());
    for stmt in list {
        uses_of_statement(stmt, &mut uses);
    }
    uses
}

/// The names the expression `expr` reads and calls.
pub(super) fn uses_of_expression(expr: &Expr) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut uses = (BTreeSet::new(), BTreeSet::new());
    uses_of_expression_in(expr, &mut uses);
    uses
}

type Uses = (BTreeSet<String>, BTreeSet<String>);

fn uses_of_statements(list: &[Stmt], uses: &mut Uses) {
    for stmt in list {
        uses_of_statement(stmt, uses);
    }
}

fn uses_of_statement(stmt: &Stmt, uses: &mut Uses) {
    match &stmt.node {
        StmtKind::Let { value, .. } | StmtKind::LetDestruct { value, .. } => {
            uses_of_expression_in(value, uses);
        }
        StmtKind::Assign { target, value } => {
            match target {
                AssignTarget::Name(_) => {}
                AssignTarget::Index { object, index } => {
                    uses_of_expression_in(object, uses);
                    uses_of_expression_in(index, uses);
                }
                AssignTarget::Attr { object, .. } => uses_of_expression_in(object, uses),
            }
            uses_of_expression_in(value, uses);
        }
        StmtKind::AugAssign { value, .. } => uses_of_expression_in(value, uses),
        StmtKind::Return(value) => {
            if let Some(expr) = value {
                uses_of_expression_in(expr, uses);
            }
        }
        StmtKind::Expr(expr) => uses_of_expression_in(expr, uses),
        StmtKind::FnDef(def) => uses_of_statements(&def.body, uses),
        StmtKind::ClassDef(def) => uses_of_statements(&def.body, uses),
        StmtKind::If {
            condition,
            then_body,
            elif_clauses,
            else_body,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(then_body, uses);
            for (clause, body) in elif_clauses {
                uses_of_expression_in(clause, uses);
                uses_of_statements(body, uses);
            }
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Unless {
            condition,
            body,
            else_body,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(body, uses);
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::While { condition, body } | StmtKind::Until { condition, body } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::For { iter, body, .. } => {
            uses_of_expression_in(iter, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::Repeat { count, body } => {
            uses_of_expression_in(count, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::Match {
            expr,
            arms,
            else_body,
        } => {
            uses_of_expression_in(expr, uses);
            for arm in arms {
                uses_of_expression_in(&arm.pattern, uses);
                // The guard is a condition of the function, as the condition
                // of an `if`: what it calls, the body calls (AZ-0217).
                if let Some(guard) = &arm.guard {
                    uses_of_expression_in(guard, uses);
                }
                uses_of_statements(&arm.body, uses);
            }
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            uses_of_statements(body, uses);
            if let Some(catch) = catch_clause {
                uses_of_statements(&catch.body, uses);
            }
            if let Some(body) = finally_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Raise(expr) => uses_of_expression_in(expr, uses),
        StmtKind::OwnAlloc { value, .. } => uses_of_expression_in(value, uses),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Pass
        | StmtKind::Import { .. }
        | StmtKind::FromImport { .. }
        | StmtKind::Export { .. }
        | StmtKind::OwnDecl { .. } => {}
    }
}

fn uses_of_optional(expr: &Option<Box<Expr>>, uses: &mut Uses) {
    if let Some(expr) = expr {
        uses_of_expression_in(expr, uses);
    }
}

fn uses_of_expression_in(expr: &Expr, uses: &mut Uses) {
    match &expr.node {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::None => {}
        ExprKind::Name(name) => {
            uses.0.insert(name.clone());
        }
        ExprKind::BinOp { left, right, .. } => {
            uses_of_expression_in(left, uses);
            uses_of_expression_in(right, uses);
        }
        ExprKind::Range { start, end } => {
            uses_of_expression_in(start, uses);
            uses_of_expression_in(end, uses);
        }
        ExprKind::UnaryOp { operand, .. }
        | ExprKind::Await(operand)
        | ExprKind::Deref(operand)
        | ExprKind::Borrow { place: operand }
        | ExprKind::Alloc { value: operand, .. } => uses_of_expression_in(operand, uses),
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } => {
            if let ExprKind::Name(name) = &callee.node {
                uses.1.insert(name.clone());
            }
            uses_of_expression_in(callee, uses);
            for arg in args {
                uses_of_expression_in(arg, uses);
            }
            for (_, value) in kwargs {
                uses_of_expression_in(value, uses);
            }
        }
        ExprKind::Attr { object, .. } => uses_of_expression_in(object, uses),
        ExprKind::Index { object, index } => {
            uses_of_expression_in(object, uses);
            uses_of_expression_in(index, uses);
        }
        ExprKind::Slice {
            object,
            start,
            end,
            step,
        } => {
            uses_of_expression_in(object, uses);
            uses_of_optional(start, uses);
            uses_of_optional(end, uses);
            uses_of_optional(step, uses);
        }
        ExprKind::List(items) | ExprKind::Tuple(items) => {
            for item in items {
                uses_of_expression_in(item, uses);
            }
        }
        ExprKind::Dict(entries) => {
            for (key, value) in entries {
                uses_of_expression_in(key, uses);
                uses_of_expression_in(value, uses);
            }
        }
        ExprKind::Lambda { body, .. } => uses_of_expression_in(body, uses),
        ExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_expression_in(then_expr, uses);
            uses_of_expression_in(else_expr, uses);
        }
        // A part of an interpolated string is parsed as the expression it
        // spells (AZ-0161): its names are the ones the lambda reads.
        ExprKind::InterpStr(parts) => {
            for part in parts {
                if let azro_ast::InterpPart::Var(text) = part
                    && let Ok(expr) = interpolation::part_expression(text, expr.span)
                {
                    uses_of_expression_in(&expr, uses);
                }
            }
        }
        ExprKind::Pipeline {
            input,
            callee,
            extra_args,
            ..
        } => {
            uses_of_expression_in(input, uses);
            uses_of_expression_in(callee, uses);
            for arg in extra_args {
                uses_of_expression_in(arg, uses);
            }
        }
        ExprKind::NullCoalesce { left, right } => {
            uses_of_expression_in(left, uses);
            uses_of_expression_in(right, uses);
        }
    }
}
