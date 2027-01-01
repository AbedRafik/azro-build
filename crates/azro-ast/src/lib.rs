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

/// The module (one source file).
#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    pub stmts: Vec<Stmt>,
    /// The `@verify` directive of the file (decision D-02): the first node of the
    /// file, at most one. `None` for a file that carries none.
    pub verify: Option<Spanned<VerifyDirective>>,
    /// The blocks under the explicit memory policy (decision D-01), in source
    /// order. The statements of such a block stay, in order, in the list of
    /// statements that contains the block; an entry gives the span of the words
    /// `mem explicit` and the span from `mem` to the end of the last statement
    /// of the block, so a consumer finds the statements of a block by the
    /// containment of their spans.
    pub mem_explicit_blocks: Vec<MemExplicitBlock>,
}

/// The obligations a file selects with `@verify` (proposal section 1.4; the
/// profile `unsafe` is the decision D-08).
#[derive(Debug, Clone, PartialEq)]
pub struct VerifyDirective {
    /// The profiles as written, in order. `all` is the short form and is the
    /// only name of its directive.
    pub profiles: Vec<Spanned<VerifyProfile>>,
}

/// A profile of the `@verify` directive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyProfile {
    Memory,
    Init,
    Bounds,
    Int,
    Contracts,
    Unsafe,
    /// The short form: every profile except `int`.
    All,
}

/// A block under the explicit memory policy: `mem explicit` followed by an
/// indented block. See `Module::mem_explicit_blocks`.
#[derive(Debug, Clone, PartialEq)]
pub struct MemExplicitBlock {
    /// The two words `mem explicit`.
    pub keyword: Span,
    /// From `mem` to the end of the last statement of the block.
    pub span: Span,
}

/// The verification of a file (card AZ-0097; the activation follows D0023):
/// the answer of `Module::verification`.
#[derive(Debug, Clone, PartialEq)]
pub struct FileVerification {
    /// True when the file is a verified file: it carries the `@verify`
    /// directive, or at least one of its functions carries an `unsafe
    /// contract(...)` clause. A `requires` or `ensures` clause does not make a
    /// file a verified file: the clause requires the directive (D0023), and
    /// `Module::clause_without_directive` reports the clause of a file that
    /// carries none.
    pub is_verified: bool,
    /// The profiles in force, in the order written: those of the directive, or
    /// `VerifyProfile::DEFAULT` when an `unsafe contract` clause activates a
    /// file that carries no directive. Empty in a file that is not verified.
    pub profiles: Vec<VerifyProfile>,
    /// What activates the file: the directive, or the first function of the
    /// file that carries an `unsafe contract(...)` clause. `None` in a file
    /// that is not verified.
    pub cause: Option<VerificationCause>,
}

/// What makes a file a verified file (card AZ-0097), and what
/// `Module::clause_without_directive` reports.
#[derive(Debug, Clone, PartialEq)]
pub enum VerificationCause {
    /// The `@verify` directive of the file; the span is the directive's own.
    Directive(Span),
    /// A `requires` or `ensures` clause of a function of the file. Since
    /// D0023 such a clause does not make the file a verified file: the
    /// directive does, and the clause requires it. `Module::verification`
    /// never returns this variant; `Module::clause_without_directive` returns
    /// it for the first such clause of a file that carries no directive.
    Contract {
        /// The name of the first such function of the file, in source order.
        fn_name: String,
        /// The span of the definition of that function.
        fn_span: Span,
        /// The first such clause of that function: `Requires` or `Ensures`.
        clause: ContractKind,
        /// The span of that clause.
        clause_span: Span,
    },
    /// A function of the file carries an `unsafe contract(...)` clause, in a
    /// file that carries no directive (D0023). The file is then a verified
    /// file with the profile `VerifyProfile::DEFAULT`.
    UnsafeContract {
        /// The name of the first such function of the file, in source order.
        fn_name: String,
        /// The span of the definition of that function.
        fn_span: Span,
        /// The span of that clause.
        clause_span: Span,
    },
}

/// A function definition of a file, as `Module::functions` returns it.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ScopedFn<'a> {
    /// From `fn` or `async` to the end of the last statement of the body.
    pub span: Span,
    pub def: &'a FnDef,
}

impl VerifyProfile {
    /// The profile in force in a file that an `unsafe contract(...)` clause
    /// activates and that carries no `@verify` directive (D0023).
    pub const DEFAULT: Self = Self::All;
}

impl Module {
    /// The verification of the file (card AZ-0097), computed from the file
    /// alone. The file is verified when it carries the `@verify` directive,
    /// with the profiles of the directive, or when at least one of its
    /// functions carries an `unsafe contract(...)` clause, with the profile
    /// `VerifyProfile::DEFAULT` (D0023). A `requires` or `ensures` clause does
    /// not activate the file: see `Module::clause_without_directive`. The
    /// verification covers every function of the file (`Module::functions`)
    /// and no function of another file. `mem explicit` never activates the
    /// file.
    pub fn verification(&self) -> FileVerification {
        if let Some(directive) = &self.verify {
            return FileVerification {
                is_verified: true,
                profiles: directive
                    .node
                    .profiles
                    .iter()
                    .map(|profile| profile.node)
                    .collect(),
                cause: Some(VerificationCause::Directive(directive.span)),
            };
        }
        for function in self.functions() {
            let clause = function
                .def
                .contracts
                .iter()
                .find(|clause| clause.kind == ContractKind::UnsafeContract);
            if let Some(clause) = clause {
                return FileVerification {
                    is_verified: true,
                    profiles: vec![VerifyProfile::DEFAULT],
                    cause: Some(VerificationCause::UnsafeContract {
                        fn_name: function.def.name.clone(),
                        fn_span: function.span,
                        clause_span: clause.span,
                    }),
                };
            }
        }
        FileVerification {
            is_verified: false,
            profiles: Vec::new(),
            cause: None,
        }
    }

    /// The first `requires` or `ensures` clause of a file that carries no
    /// `@verify` directive (D0023): such a clause is the error
    /// `E-VFY-DIRECTIVE`, because the directive is what applies the
    /// verification to the entire file. The functions are visited in source
    /// order and, in a function, the clauses; the result names the function
    /// and the clause. `None` in a file that carries the directive, whatever
    /// clauses its functions carry, and in a file that carries no such clause.
    pub fn clause_without_directive(&self) -> Option<VerificationCause> {
        if self.verify.is_some() {
            return None;
        }
        for function in self.functions() {
            let clause = function.def.contracts.iter().find(|clause| {
                matches!(clause.kind, ContractKind::Requires | ContractKind::Ensures)
            });
            if let Some(clause) = clause {
                return Some(VerificationCause::Contract {
                    fn_name: function.def.name.clone(),
                    fn_span: function.span,
                    clause: clause.kind,
                    clause_span: clause.span,
                });
            }
        }
        None
    }

    /// The file without its proof evidence (the erasure of the verification,
    /// decisions D0019 and D0022): the `@verify` directive, with its profiles,
    /// and the contract clauses of every function of the file
    /// (`Module::functions`: the functions of the file, its methods and its
    /// nested functions). Every other node is the same node at the same span:
    /// the statements, the explicit memory policy, the names. The result is an
    /// ordinary file: `Module::verification` answers that it is not verified,
    /// whether the directive or an `unsafe contract` clause activated the
    /// file. An ordinary file is returned equal to itself.
    ///
    /// The evidence is erased once the verification admitted the file, never
    /// before: the clauses are the obligations, and a file without its clauses
    /// can no longer be verified. The caller verifies the file first.
    pub fn without_proof_evidence(&self) -> Module {
        let mut module = self.clone();
        module.verify = None;
        erase_contracts(&mut module.stmts);
        module
    }

    /// Every function definition of the file in source order: the functions
    /// of the file, its methods and its nested functions, whatever the
    /// activation of the file. They are the functions the verification covers
    /// when the file is verified. A lambda is an expression, not a function
    /// definition.
    pub fn functions(&self) -> Vec<ScopedFn<'_>> {
        let mut functions = Vec::new();
        collect_functions(&self.stmts, &mut functions);
        functions.sort_by_key(|function| function.span.start);
        functions
    }
}

/// Adds every function definition of `stmts`, and of the statement lists they
/// hold, to `functions`. Every variant that holds statements is visited: a
/// statement list that the walk skipped would leave its functions outside the
/// scope of the verification.
fn collect_functions<'a>(stmts: &'a [Stmt], functions: &mut Vec<ScopedFn<'a>>) {
    for stmt in stmts {
        match &stmt.node {
            StmtKind::FnDef(def) => {
                functions.push(ScopedFn {
                    span: stmt.span,
                    def,
                });
                collect_functions(&def.body, functions);
            }
            StmtKind::ClassDef(class) => collect_functions(&class.body, functions),
            StmtKind::If {
                then_body,
                elif_clauses,
                else_body,
                ..
            } => {
                collect_functions(then_body, functions);
                for (_, body) in elif_clauses {
                    collect_functions(body, functions);
                }
                if let Some(body) = else_body {
                    collect_functions(body, functions);
                }
            }
            StmtKind::Unless {
                body, else_body, ..
            } => {
                collect_functions(body, functions);
                if let Some(body) = else_body {
                    collect_functions(body, functions);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::Until { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::Repeat { body, .. } => collect_functions(body, functions),
            StmtKind::Match {
                arms, else_body, ..
            } => {
                for arm in arms {
                    collect_functions(&arm.body, functions);
                }
                if let Some(body) = else_body {
                    collect_functions(body, functions);
                }
            }
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => {
                collect_functions(body, functions);
                if let Some(catch) = catch_clause {
                    collect_functions(&catch.body, functions);
                }
                if let Some(body) = finally_body {
                    collect_functions(body, functions);
                }
            }
            StmtKind::Let { .. }
            | StmtKind::LetDestruct { .. }
            | StmtKind::Assign { .. }
            | StmtKind::AugAssign { .. }
            | StmtKind::Return(_)
            | StmtKind::Expr(_)
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Pass
            | StmtKind::Raise(_)
            | StmtKind::Import { .. }
            | StmtKind::FromImport { .. }
            | StmtKind::Export { .. }
            | StmtKind::OwnAlloc { .. }
            | StmtKind::OwnDecl { .. } => {}
        }
    }
}

/// Erases the contract clauses of every function definition of `stmts`, and of
/// the statement lists they hold: the walk of `collect_functions` with a
/// mutable access, so that a file without its proof evidence has no function
/// the verification could cover. Every variant that holds statements is
/// visited: a statement list the walk skipped would leave the clauses of its
/// functions in the file.
fn erase_contracts(stmts: &mut [Stmt]) {
    for stmt in stmts {
        match &mut stmt.node {
            StmtKind::FnDef(def) => {
                def.contracts.clear();
                erase_contracts(&mut def.body);
            }
            StmtKind::ClassDef(class) => erase_contracts(&mut class.body),
            StmtKind::If {
                then_body,
                elif_clauses,
                else_body,
                ..
            } => {
                erase_contracts(then_body);
                for (_, body) in elif_clauses {
                    erase_contracts(body);
                }
                if let Some(body) = else_body {
                    erase_contracts(body);
                }
            }
            StmtKind::Unless {
                body, else_body, ..
            } => {
                erase_contracts(body);
                if let Some(body) = else_body {
                    erase_contracts(body);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::Until { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::Repeat { body, .. } => erase_contracts(body),
            StmtKind::Match {
                arms, else_body, ..
            } => {
                for arm in arms {
                    erase_contracts(&mut arm.body);
                }
                if let Some(body) = else_body {
                    erase_contracts(body);
                }
            }
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => {
                erase_contracts(body);
                if let Some(catch) = catch_clause {
                    erase_contracts(&mut catch.body);
                }
                if let Some(body) = finally_body {
                    erase_contracts(body);
                }
            }
            StmtKind::Let { .. }
            | StmtKind::LetDestruct { .. }
            | StmtKind::Assign { .. }
            | StmtKind::AugAssign { .. }
            | StmtKind::Return(_)
            | StmtKind::Expr(_)
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Pass
            | StmtKind::Raise(_)
            | StmtKind::Import { .. }
            | StmtKind::FromImport { .. }
            | StmtKind::Export { .. }
            | StmtKind::OwnAlloc { .. }
            | StmtKind::OwnDecl { .. } => {}
        }
    }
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
    /// `own name = alloc T(value) [align A]`: an owner of the explicit memory
    /// domain (decision D-01, AZ-0145) declared and initialized with a block
    /// of one `T`. `align A` is parsed and refused by the native entry until
    /// its slice.
    OwnAlloc {
        name: String,
        ty: TypeExpr,
        value: Expr,
        align: Option<u32>,
    },
    /// `own name [: T]`: an owner declared and not initialized; its first
    /// allocation (`name = alloc T(value)`) fixes its element type.
    OwnDecl {
        name: String,
        ty: Option<TypeExpr>,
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
/// An arm of a `match` statement: its pattern — one literal, several joined
/// by `|`, or the wildcard `_` —, its optional guard (AZ-0217: a condition
/// evaluated once the pattern matched) and its body.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub pattern: Expr,
    /// The guard of the arm, `1 if n > 0:`; `None` for an arm without one.
    pub guard: Option<Expr>,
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
    /// The words `mem explicit` when the whole function is under the explicit
    /// memory policy (decision D-01); `None` for the automatic default.
    pub mem_explicit: Option<Span>,
    /// The contract clauses of the function (decision D-03), in source order.
    pub contracts: Vec<ContractClause>,
}
/// A contract clause written on a line of the body of a function.
#[derive(Debug, Clone, PartialEq)]
pub struct ContractClause {
    pub kind: ContractKind,
    /// From the first word of the clause to the end of its expression.
    pub span: Span,
    /// The boolean expression of `requires` and `ensures`; the call
    /// `contract(...)` of `unsafe contract(...)`. The name `result` of an
    /// expression is the return value of the function.
    pub expr: Expr,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
    Requires,
    Ensures,
    UnsafeContract,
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
    /// `xs[a:b]` and `xs[a:b:step]`: a run of a list or a string. A bound or a
    /// step that the source omits is `None` (`xs[:b]`, `xs[a:]`, `xs[::step]`).
    /// The result is a new list or string; a slice is not an assignment target.
    Slice {
        object: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        step: Option<Box<Expr>>,
    },
    /// `a..b`: the list of the integers from `a` to `b` included (design
    /// AZ-0027, section 4). Both operands are evaluated; the literal allocates
    /// a list and is not an assignment target.
    Range {
        start: Box<Expr>,
        end: Box<Expr>,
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
    /// to extra_args and call callee. The callee of a call keeps its own
    /// span, which ends before its parentheses; a bare right side (`x |> f`)
    /// is the callee with the span of the whole right side, which ends where
    /// the pipeline ends: the two forms are told apart by that (AZ-0121, slice 2).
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
    /// `alloc T(value) [align A]`: the allocation of the explicit domain, the
    /// initializer of an owner (`own v = alloc T(v)` or `v = alloc T(v)` for
    /// an owner declared alone). Outside the initialization of an owner the
    /// native entry refuses it by name.
    Alloc {
        ty: TypeExpr,
        value: Box<Expr>,
        align: Option<u32>,
    },
    /// `&place`: the shared borrow of a place (rule 3 of the proposal). An
    /// exclusive borrow `&mut` waits for a later slice and is a parse error.
    Borrow {
        place: Box<Expr>,
    },
    /// `*place`: a read through an owner or a reference of the explicit
    /// domain. `*` is otherwise a binary operator only.
    Deref(Box<Expr>),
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
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_async) || a.body.iter().any(stmt_async)
                })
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
        StmtKind::OwnAlloc { value, .. } => expr_async(value),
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
        ExprKind::Slice {
            object,
            start,
            end,
            step,
        } => {
            expr_async(object)
                || start.as_deref().is_some_and(expr_async)
                || end.as_deref().is_some_and(expr_async)
                || step.as_deref().is_some_and(expr_async)
        }
        ExprKind::Range { start, end } => expr_async(start) || expr_async(end),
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
            ..
        } => expr_async(input) || expr_async(callee) || extra_args.iter().any(expr_async),
        ExprKind::NullCoalesce { left, right } => expr_async(left) || expr_async(right),
        ExprKind::Alloc { value, .. } => expr_async(value),
        ExprKind::Borrow { place } | ExprKind::Deref(place) => expr_async(place),
        _ => false,
    }
}
