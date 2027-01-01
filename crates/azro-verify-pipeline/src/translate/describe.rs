//! The name of a construct as a refusal names it: a statement of the
//! syntax outside the fragment ([`describe_stmt`]), an expression
//! ([`describe_expr`]), a type of the Typed IR ([`describe_type`]) or a
//! written type ([`type_text`]), and the forms of the explicit memory
//! domain ([`explicit_statement`], [`describe_explicit_expr`],
//! [`explicit_type`]). It hands these functions to the translation and
//! `describe_stmt` and `describe_expr` to the crate; it reads no field of
//! `Builder`.

use azro_ast::{Expr, ExprKind, Stmt, StmtKind, TypeExpr, UnaryOp};
use azro_ir::Type;

use super::{MEM_EXIT, nullable};

/// Whether a written type is a type of the explicit domain, `own<T, A>` or
/// `ref<T>`, and how a refusal names it.
pub(super) fn explicit_type(ty: &TypeExpr) -> Option<&'static str> {
    match ty {
        TypeExpr::Generic { base, .. } if base == "own" => Some("an owner `own<T, A>`"),
        TypeExpr::Generic { base, .. } if base == "ref" => Some("a reference `ref<T>`"),
        _ => None,
    }
}

/// A written type as the source shows it, for a diagnostic.
pub(super) fn type_text(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Name(name) => name.clone(),
        TypeExpr::Generic { base, args } => format!(
            "{base}<{}>",
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
        TypeExpr::Optional(inner) => format!("{}?", type_text(inner)),
        TypeExpr::Fn { params, ret } => format!(
            "({}) -> {}",
            params.iter().map(type_text).collect::<Vec<_>>().join(", "),
            type_text(ret)
        ),
    }
}

/// The name of a statement that declares or initializes an owner of the
/// explicit domain, as a refusal of the verification names it.
pub(super) fn explicit_statement(stmt: &Stmt) -> &'static str {
    match &stmt.node {
        StmtKind::OwnAlloc { .. } => {
            "`own name = alloc T(v)`, an owner of the explicit memory domain"
        }
        StmtKind::OwnDecl { .. } => "`own name`, an owner declared and not initialized",
        _ => unreachable!("an owner declaration"),
    }
}

/// Names the construct of a statement outside the fragment.
pub fn describe_stmt(stmt: &Stmt) -> String {
    match &stmt.node {
        StmtKind::While { .. } => "a `while` loop",
        StmtKind::Until { .. } => "an `until` loop",
        StmtKind::For { .. } => "a `for` loop",
        StmtKind::Repeat { .. } => "a `repeat` loop",
        StmtKind::Unless { .. } => "an `unless` statement",
        StmtKind::Match { .. } => "a `match` statement",
        StmtKind::Try { .. } => "a `try` statement",
        StmtKind::Break => "a `break`",
        StmtKind::Continue => "a `continue`",
        StmtKind::Raise(_) => "a `raise` statement",
        StmtKind::Import { .. } | StmtKind::FromImport { .. } | StmtKind::Export { .. } => {
            "an import or an export inside a function"
        }
        StmtKind::ClassDef(_) => "a class definition inside a function",
        StmtKind::FnDef(_) => "a nested function definition",
        StmtKind::LetDestruct { .. } => "a destructuring `let`",
        // The owners of the explicit domain (AZ-0145): the verification of a
        // function that holds one waits for a later slice.
        StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => explicit_statement(stmt),
        StmtKind::Let { .. }
        | StmtKind::Assign { .. }
        | StmtKind::AugAssign { .. }
        | StmtKind::Return(_)
        | StmtKind::Expr(_)
        | StmtKind::If { .. }
        | StmtKind::Pass => "a statement outside the fragment",
    }
    .to_owned()
}

/// A type as a refusal names it.
pub(super) fn describe_type(ty: &Type) -> String {
    match ty {
        Type::Int => "an `int`".to_owned(),
        Type::Float => "a `float`".to_owned(),
        Type::Bool => "a `bool`".to_owned(),
        Type::Str => "a `str`".to_owned(),
        Type::None => "the null value".to_owned(),
        Type::Function => "a function".to_owned(),
        Type::Dynamic => "a boxed value".to_owned(),
        Type::Union(_) => nullable::nullable_name(ty)
            .map(|name| format!("an `{name}`"))
            .unwrap_or_else(|| "a value of several possible types".to_owned()),
        Type::Own { element, .. } => {
            format!("an owner `{ty}` of the explicit memory domain, which holds a `{element}`")
        }
        Type::Ref { element } => {
            format!(
                "a reference `{ty}` into an owner of the explicit memory domain, which holds a `{element}`"
            )
        }
    }
}

/// The name of an expression of the explicit domain, as a refusal names it.
pub(super) fn describe_explicit_expr(expr: &Expr) -> &'static str {
    match &expr.node {
        ExprKind::Alloc { .. } => "`alloc T(v)`, an allocation of the explicit memory domain",
        ExprKind::Borrow { .. } => "`&p`, a borrow of the explicit memory domain",
        ExprKind::Deref(_) => "`*p`, a read of the explicit memory domain",
        _ => unreachable!("an expression of the explicit domain"),
    }
}

/// Whether the right side of the pipeline `expr` was written as a call
/// (`x |> f(args)`), as the parser stores it (`parse_pipeline`): the callee
/// of a call keeps its own span, which ends before its parentheses, while a
/// bare right side (`x |> f`) is stored as the callee with the span of the
/// whole right side, which ends where the pipeline ends.
fn pipeline_called(expr: &Expr) -> bool {
    match &expr.node {
        ExprKind::Pipeline { callee, .. } => callee.span.end != expr.span.end,
        _ => unreachable!("a pipeline"),
    }
}

/// Names the construct of an expression outside the fragment.
pub fn describe_expr(expr: &Expr) -> String {
    match &expr.node {
        ExprKind::Float(_) => "a float literal",
        ExprKind::Bool(_) => "a boolean literal",
        ExprKind::Str(_) => "a string",
        ExprKind::None => "the value `null`",
        ExprKind::Name(_) => "a name that is neither a parameter nor a local of the function",
        ExprKind::BinOp { op, .. } => return format!("the operator `{}`", crate::op_name(*op)),
        ExprKind::UnaryOp { op, .. } => {
            return match op {
                UnaryOp::Not => "the operator `not`".to_owned(),
                UnaryOp::BitNot => "the operator `~`".to_owned(),
                UnaryOp::Neg => "the unary `-` of a boolean".to_owned(),
            };
        }
        ExprKind::Call { callee, kwargs, .. } => {
            return if !kwargs.is_empty() {
                "a call with keyword arguments".to_owned()
            } else if !matches!(callee.node, ExprKind::Name(_)) {
                "a call whose callee is not a name".to_owned()
            } else {
                "a call".to_owned()
            };
        }
        ExprKind::Attr { .. } => "a field access",
        ExprKind::Index { .. } => "an index",
        // A slice allocates: outside the fragment of slice 0, except a slice of
        // a `str` literal with literal bounds, which `Builder::expr` folds to
        // one `const.str` before it can fail closed here.
        ExprKind::Slice { .. } => "a slice",
        // A range allocates a list: it is outside the fragment of slice 0 and
        // fails closed here, where the construct is named before the file is refused.
        ExprKind::Range { .. } => "a range",
        ExprKind::List(_) => "a list",
        ExprKind::Dict(_) => "a dict",
        ExprKind::Tuple(_) => "a tuple",
        ExprKind::Lambda { .. } => "a lambda",
        ExprKind::IfExpr { .. } => "a conditional expression",
        ExprKind::Await(_) => "an `await`",
        ExprKind::InterpStr(_) => "an interpolated string",
        ExprKind::Pipeline { .. } => {
            if pipeline_called(expr) {
                "a pipeline"
            } else {
                "a pipeline whose right side is not a call"
            }
        }
        ExprKind::NullCoalesce { .. } => "a null-coalescing expression",
        ExprKind::Int(_) => "an integer literal",
        // The forms of the explicit domain (AZ-0145): the translation decides
        // them itself, with the identifier E-MEM-EXIT outside a `mem explicit`
        // function; a clause never holds one.
        ExprKind::Alloc { .. } | ExprKind::Borrow { .. } | ExprKind::Deref(_) => {
            return format!(
                "{}, outside a `mem explicit` function ({MEM_EXIT})",
                describe_explicit_expr(expr)
            );
        }
    }
    .to_owned()
}
