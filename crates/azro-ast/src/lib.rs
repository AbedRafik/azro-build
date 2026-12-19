// azro-ast — AST types
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}
impl Span {
    pub fn new(s: usize, e: usize) -> Self {
        Self { start: s, end: e }
    }
    pub fn merge(self, o: Span) -> Span {
        Span {
            start: self.start.min(o.start),
            end: self.end.max(o.end),
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}
impl<T> Spanned<T> {
    pub fn new(n: T, s: Span) -> Self {
        Self { node: n, span: s }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    pub stmts: Vec<Stmt>,
}
pub type Stmt = Spanned<StmtKind>;

#[derive(Debug, Clone, PartialEq)]
pub enum StmtKind {
    Let {
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
    },
    /// Destructuring let: `let [a, b, c] = list` or `let {k1, k2} = dict`
    LetDestruct {
        pattern: DestructPattern,
        value: Expr,
    },
    Assign {
        target: AssignTarget,
        value: Expr,
    },
    AugAssign {
        target: String,
        op: BinOp,
        value: Expr,
    },
    Return(Option<Expr>),
    Expr(Expr),
    FnDef(FnDef),
    ClassDef(ClassDef),
    If {
        condition: Expr,
        then_body: Vec<Stmt>,
        elif_clauses: Vec<(Expr, Vec<Stmt>)>,
        else_body: Option<Vec<Stmt>>,
    },
    Unless {
        condition: Expr,
        body: Vec<Stmt>,
        else_body: Option<Vec<Stmt>>,
    },
    While {
        condition: Expr,
        body: Vec<Stmt>,
    },
    Until {
        condition: Expr,
        body: Vec<Stmt>,
    },
    For {
        name: String,
        iter: Expr,
        body: Vec<Stmt>,
    },
    Repeat {
        count: Expr,
        body: Vec<Stmt>,
    },
    Match {
        expr: Expr,
        arms: Vec<MatchArm>,
        else_body: Option<Vec<Stmt>>,
    },
    Break,
    Continue,
    Pass,
    Try {
        body: Vec<Stmt>,
        catch_clause: Option<TryCatch>,
        finally_body: Option<Vec<Stmt>>,
    },
    Raise(Expr),
    Import {
        path: Vec<String>,
        alias: Option<String>,
    },
    FromImport {
        path: Vec<String>,
        name: String,
        alias: Option<String>,
    },
    /// `export name` or `export fn name(...)` — marks a binding as exported
    /// from the module. Imported modules only see exported bindings.
    Export {
        name: String,
    },
}

/// A destructuring pattern for `let [a, b] = expr` and `let {k: v} = expr`.
#[derive(Debug, Clone, PartialEq)]
pub enum DestructPattern {
    /// `let [a, b, c] = list` — bind positional elements
    List {
        names: Vec<String>,
        rest: Option<String>,
    },
    /// `let {k1, k2: alias} = dict` — bind named keys (with optional aliases)
    Dict {
        entries: Vec<(String, String)>,
        rest: Option<String>,
    },
}
#[derive(Debug, Clone, PartialEq)]
pub struct TryCatch {
    pub err_var: Option<String>,
    pub body: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub pattern: Expr,
    pub body: Vec<Stmt>,
}
#[derive(Debug, Clone, PartialEq)]
pub enum AssignTarget {
    Name(String),
    Index { object: Box<Expr>, index: Box<Expr> },
    Attr { object: Box<Expr>, field: String },
}
#[derive(Debug, Clone, PartialEq)]
pub struct FnDef {
    pub name: String,
    pub params: Vec<Param>,
    pub return_ty: Option<TypeExpr>,
    pub body: Vec<Stmt>,
    pub is_async: bool,
}
#[derive(Debug, Clone, PartialEq)]
pub struct Param {
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub default: Option<Expr>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct ClassDef {
    pub name: String,
    pub base: Option<String>,
    pub body: Vec<Stmt>,
}

pub type Expr = Spanned<ExprKind>;
#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    None,
    Name(String),
    BinOp {
        left: Box<Expr>,
        op: BinOp,
        right: Box<Expr>,
    },
    UnaryOp {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        kwargs: Vec<(String, Expr)>,
    },
    Attr {
        object: Box<Expr>,
        field: String,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    List(Vec<Expr>),
    Dict(Vec<(Expr, Expr)>),
    Tuple(Vec<Expr>),
    Lambda {
        params: Vec<Param>,
        body: Box<Expr>,
    },
    IfExpr {
        condition: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Await(Box<Expr>),
    /// $"Hello $name" — interpolated string
    InterpStr(Vec<InterpPart>),
    /// Pipeline: `x |> f` desugars to `f(x)`. `x |> f(y)` desugars to `f(x, y)`.
    /// Stored as (input, callee, extra_args) — at eval time we prepend input
    /// to extra_args and call callee.
    Pipeline {
        input: Box<Expr>,
        callee: Box<Expr>,
        extra_args: Vec<Expr>,
    },
    /// Null-coalescing: `a ?? b` — evaluates `a`; if `a` is null, evaluates `b`.
    NullCoalesce {
        left: Box<Expr>,
        right: Box<Expr>,
    },
}
#[derive(Debug, Clone, PartialEq)]
pub enum InterpPart {
    Lit(String),
    Var(String),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
    Pow,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    In,
    NotIn,
    Is,
    IsNot,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}
#[derive(Debug, Clone, PartialEq)]
pub enum TypeExpr {
    Name(String),
    Generic {
        base: String,
        args: Vec<TypeExpr>,
    },
    Optional(Box<TypeExpr>),
    Fn {
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
    },
}

pub fn uses_async_await(module: &Module) -> bool {
    module.stmts.iter().any(stmt_async)
}
fn stmt_async(s: &Stmt) -> bool {
    match &s.node {
        StmtKind::FnDef(f) => f.is_async || f.body.iter().any(stmt_async),
        StmtKind::ClassDef(c) => c.body.iter().any(stmt_async),
        StmtKind::Let { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::AugAssign { value, .. }
        | StmtKind::Return(Some(value))
        | StmtKind::Expr(value)
        | StmtKind::Raise(value) => expr_async(value),
        StmtKind::LetDestruct { value, .. } => expr_async(value),
        StmtKind::If {
            condition,
            then_body,
            elif_clauses,
            else_body,
        } => {
            expr_async(condition)
                || then_body.iter().any(stmt_async)
                || elif_clauses
                    .iter()
                    .any(|(c, b)| expr_async(c) || b.iter().any(stmt_async))
                || else_body
                    .as_ref()
                    .map(|b| b.iter().any(stmt_async))
                    .unwrap_or(false)
        }
        StmtKind::Unless {
            condition,
            body,
            else_body,
        } => {
            expr_async(condition)
                || body.iter().any(stmt_async)
                || else_body
                    .as_ref()
                    .map(|b| b.iter().any(stmt_async))
                    .unwrap_or(false)
        }
        StmtKind::While { condition, body } | StmtKind::Until { condition, body } => {
            expr_async(condition) || body.iter().any(stmt_async)
        }
        StmtKind::For { iter, body, .. } => expr_async(iter) || body.iter().any(stmt_async),
        StmtKind::Repeat { count, body } => expr_async(count) || body.iter().any(stmt_async),
        StmtKind::Match {
            expr,
            arms,
            else_body,
        } => {
            expr_async(expr)
                || arms.iter().any(|a| a.body.iter().any(stmt_async))
                || else_body
                    .as_ref()
                    .map(|b| b.iter().any(stmt_async))
                    .unwrap_or(false)
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            body.iter().any(stmt_async)
                || catch_clause
                    .as_ref()
                    .map(|c| c.body.iter().any(stmt_async))
                    .unwrap_or(false)
                || finally_body
                    .as_ref()
                    .map(|b| b.iter().any(stmt_async))
                    .unwrap_or(false)
        }
        _ => false,
    }
}
fn expr_async(e: &Expr) -> bool {
    match &e.node {
        ExprKind::Await(_) => true,
        ExprKind::BinOp { left, right, .. } => expr_async(left) || expr_async(right),
        ExprKind::UnaryOp { operand, .. } => expr_async(operand),
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } => {
            expr_async(callee)
                || args.iter().any(expr_async)
                || kwargs.iter().any(|(_, v)| expr_async(v))
        }
        ExprKind::Attr { object, .. } => expr_async(object),
        ExprKind::Index { object, index } => expr_async(object) || expr_async(index),
        ExprKind::List(i) | ExprKind::Tuple(i) => i.iter().any(expr_async),
        ExprKind::Dict(p) => p.iter().any(|(k, v)| expr_async(k) || expr_async(v)),
        ExprKind::Lambda { body, .. } => expr_async(body),
        ExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => expr_async(condition) || expr_async(then_expr) || expr_async(else_expr),
        ExprKind::Pipeline {
            input,
            callee,
            extra_args,
        } => expr_async(input) || expr_async(callee) || extra_args.iter().any(expr_async),
        ExprKind::NullCoalesce { left, right } => expr_async(left) || expr_async(right),
        _ => false,
    }
}
