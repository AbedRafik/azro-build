//! The contract model and its elaboration (item 4 of the brief).
//!
//! A contract is a list of `requires` clauses and a list of `ensures`
//! clauses. A clause is a typed expression over the parameters of the
//! function (by index), `result` and `old(e)`. The elaboration translates a
//! clause into a proposition of the kernel over the context of the
//! parameters: level `i` of the context is the parameter of index `i`.
//!
//! An `ensures` clause speaks of a normal return only: an error return is
//! not a return. A `requires` clause is an assumption of the function; it
//! becomes an obligation at each call site of the function.
//!
//! The proposition language of the kernel has no negation and no
//! disjunction. The elaboration encodes them classically: `not p` is
//! `p -> false`, `p or q` is `(p -> q) -> q` and `a != b` over the integers
//! is `a <= b -> a < b`. Whether the kernel accepts a certificate for the
//! encoding is decided by the synthesis, never by this module.

use std::fmt;

use azro_ir::{SourceLoc, Type as IrType};
use azro_verify_kernel::{Context, Decl, Expr, Level, Prop, Type as KernelType};

/// The operator of a binary node of a contract expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinKind {
    /// `+`.
    Add,
    /// `-`.
    Sub,
    /// `*`.
    Mul,
    /// `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
    /// `and`.
    And,
    /// `or`.
    Or,
    /// `implies`.
    Implies,
}

/// A typed expression of a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractExpr {
    /// An integer literal.
    Int(i64),
    /// A boolean literal.
    Bool(bool),
    /// The parameter of the function at the index.
    Param(usize),
    /// The returned value; valid in an `ensures` clause only.
    Result,
    /// The value of the expression at the entry of the function.
    Old(Box<ContractExpr>),
    /// The opposite of an integer.
    Neg(Box<ContractExpr>),
    /// The negation of a boolean.
    Not(Box<ContractExpr>),
    /// A binary node.
    Binary {
        /// The operator.
        kind: BinKind,
        /// The left operand.
        lhs: Box<ContractExpr>,
        /// The right operand.
        rhs: Box<ContractExpr>,
    },
}

// The constructors are named after the operators of the contract language. None of
// them is a method of the standard operators: none takes `self`.
#[allow(clippy::should_implement_trait)]
impl ContractExpr {
    /// An integer literal.
    pub const fn int(v: i64) -> ContractExpr {
        ContractExpr::Int(v)
    }

    /// A boolean literal.
    pub const fn bool_(v: bool) -> ContractExpr {
        ContractExpr::Bool(v)
    }

    /// The parameter at the index.
    pub const fn param(index: usize) -> ContractExpr {
        ContractExpr::Param(index)
    }

    /// `result`.
    pub const fn result() -> ContractExpr {
        ContractExpr::Result
    }

    /// `old(e)`.
    pub fn old(e: ContractExpr) -> ContractExpr {
        ContractExpr::Old(Box::new(e))
    }

    /// A binary node.
    pub fn binary(kind: BinKind, lhs: ContractExpr, rhs: ContractExpr) -> ContractExpr {
        ContractExpr::Binary {
            kind,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    /// `-e`.
    pub fn neg(e: ContractExpr) -> ContractExpr {
        ContractExpr::Neg(Box::new(e))
    }

    /// `not e`.
    pub fn not(e: ContractExpr) -> ContractExpr {
        ContractExpr::Not(Box::new(e))
    }

    /// `a + b`.
    pub fn add(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Add, a, b)
    }

    /// `a - b`.
    pub fn sub(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Sub, a, b)
    }

    /// `a * b`.
    pub fn mul(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Mul, a, b)
    }

    /// `a == b`.
    pub fn eq(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Eq, a, b)
    }

    /// `a != b`.
    pub fn ne(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Ne, a, b)
    }

    /// `a < b`.
    pub fn lt(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Lt, a, b)
    }

    /// `a <= b`.
    pub fn le(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Le, a, b)
    }

    /// `a > b`.
    pub fn gt(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Gt, a, b)
    }

    /// `a >= b`.
    pub fn ge(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Ge, a, b)
    }

    /// `a and b`.
    pub fn and(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::And, a, b)
    }

    /// `a or b`.
    pub fn or(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Or, a, b)
    }

    /// `a implies b`.
    pub fn implies(a: ContractExpr, b: ContractExpr) -> ContractExpr {
        ContractExpr::binary(BinKind::Implies, a, b)
    }
}

impl fmt::Display for ContractExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ContractExpr::Int(v) => write!(f, "{v}"),
            ContractExpr::Bool(b) => write!(f, "{b}"),
            ContractExpr::Param(i) => write!(f, "param({i})"),
            ContractExpr::Result => f.write_str("result"),
            ContractExpr::Old(e) => write!(f, "old({e})"),
            ContractExpr::Neg(e) => write!(f, "-({e})"),
            ContractExpr::Not(e) => write!(f, "not ({e})"),
            ContractExpr::Binary { kind, lhs, rhs } => {
                let name = match kind {
                    BinKind::Add => "+",
                    BinKind::Sub => "-",
                    BinKind::Mul => "*",
                    BinKind::Eq => "==",
                    BinKind::Ne => "!=",
                    BinKind::Lt => "<",
                    BinKind::Le => "<=",
                    BinKind::Gt => ">",
                    BinKind::Ge => ">=",
                    BinKind::And => "and",
                    BinKind::Or => "or",
                    BinKind::Implies => "implies",
                };
                write!(f, "({lhs} {name} {rhs})")
            }
        }
    }
}

/// A clause of a contract with the position of its source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clause {
    /// The position of the clause in its source file.
    pub position: SourceLoc,
    /// The expression of the clause.
    pub expr: ContractExpr,
}

/// The contract of a function.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Contract {
    /// The `requires` clauses, in their order.
    pub requires: Vec<Clause>,
    /// The `ensures` clauses, in their order.
    pub ensures: Vec<Clause>,
}

/// A value during the elaboration: an integer expression, a boolean
/// literal, a boolean parameter or a proposition.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Val {
    Int(Expr),
    Lit(bool),
    BoolVar(Level),
    Prop(Prop),
}

/// An argument of a call site, as the path summary knows it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arg {
    /// An integer expression over the variables of the caller.
    Int(Expr),
    /// A boolean: a literal or a boolean parameter.
    Bool(Expr),
    /// A value outside the fragment; the string names the construct.
    Unknown(String),
}

/// What an elaborated clause is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Elaborated {
    /// A proposition of the kernel over the context of the parameters.
    Prop(Prop),
    /// The clause is well-formed but outside the proposition language of
    /// the kernel, or speaks of a value outside the fragment; the string
    /// names what is missing.
    Unsupported(String),
    /// The clause is not well-formed: a parameter that does not exist, an
    /// operator applied to a value of the wrong sort, `result` outside an
    /// `ensures` clause.
    IllFormed(String),
}

/// The environment of an elaboration.
pub struct Env<'a> {
    params: &'a [IrType],
    result: Result<&'a Expr, &'a str>,
    old: bool,
    args: Option<&'a [Arg]>,
    /// The final values of the parameters at the return of an `ensures`
    /// clause (decision D0024): a parameter then names that value, and its
    /// value at the entry inside `old(...)` only.
    at_return: Option<&'a [Arg]>,
}

impl<'a> Env<'a> {
    /// The environment of a `requires` clause: no `result`.
    pub fn requires(params: &'a [IrType]) -> Env<'a> {
        Env {
            params,
            result: Err("result outside an ensures clause"),
            old: false,
            args: None,
            at_return: None,
        }
    }

    /// The environment of an `ensures` clause: `result` is the returned
    /// expression of one normal exit.
    pub fn ensures(params: &'a [IrType], result: &'a Expr) -> Env<'a> {
        Env {
            params,
            result: Ok(result),
            old: false,
            args: None,
            at_return: None,
        }
    }

    /// The environment of an `ensures` clause on an exit whose returned
    /// value is outside the fragment; `why` names the construct.
    pub fn ensures_absent(params: &'a [IrType], why: &'a str) -> Env<'a> {
        Env {
            params,
            result: Err(why),
            old: false,
            args: None,
            at_return: None,
        }
    }

    /// The environment of a `requires` clause of a callee at a call site: a
    /// parameter of the callee is the argument the caller passes.
    pub fn call_site(params: &'a [IrType], args: &'a [Arg]) -> Env<'a> {
        Env {
            params,
            result: Err("result in a requires clause"),
            old: false,
            args: Some(args),
            at_return: None,
        }
    }

    /// The same environment, where a parameter of an `ensures` clause names
    /// its final value at the return: `values` gives that value of every
    /// parameter, in the order of the parameters (decision D0024).
    pub fn at_return(mut self, values: &'a [Arg]) -> Env<'a> {
        self.at_return = Some(values);
        self
    }
}

fn ill(message: impl Into<String>) -> Elaborated {
    Elaborated::IllFormed(message.into())
}

fn unsupported(message: impl Into<String>) -> Elaborated {
    Elaborated::Unsupported(message.into())
}

/// Elaborates a clause into a proposition of the kernel.
pub fn elaborate(expr: &ContractExpr, env: &Env<'_>) -> Elaborated {
    match value(expr, env) {
        Ok(Val::Prop(p)) => Elaborated::Prop(p),
        Ok(Val::Lit(true)) => Elaborated::Prop(Prop::True),
        Ok(Val::Lit(false)) => Elaborated::Prop(Prop::False),
        Ok(Val::BoolVar(l)) => {
            Elaborated::Prop(Prop::Eq(Box::new(Expr::Var(l)), Box::new(Expr::Bool(true))))
        }
        Ok(_) => ill("the clause is an integer expression, not a boolean one"),
        Err(e) => e,
    }
}

fn value(expr: &ContractExpr, env: &Env<'_>) -> Result<Val, Elaborated> {
    match expr {
        ContractExpr::Int(v) => Ok(Val::Int(Expr::Int(*v))),
        ContractExpr::Bool(b) => Ok(Val::Lit(*b)),
        ContractExpr::Param(i) => {
            if let Some(args) = env.args {
                return match args.get(*i) {
                    Some(Arg::Int(e)) => Ok(Val::Int(e.clone())),
                    Some(Arg::Bool(Expr::Bool(b))) => Ok(Val::Lit(*b)),
                    Some(Arg::Bool(Expr::Var(l))) => Ok(Val::BoolVar(*l)),
                    Some(Arg::Bool(_)) => Err(unsupported(
                        "a boolean expression passed as an argument: the proposition language of the kernel has no boolean variable for it",
                    )),
                    Some(Arg::Unknown(why)) => {
                        Err(unsupported(format!("the argument of parameter {i}: {why}")))
                    }
                    None => Err(ill(format!(
                        "parameter {i} of a function with {} parameters",
                        env.params.len()
                    ))),
                };
            }
            // Outside `old(...)`, a parameter names its final value at the
            // return when the environment knows it.
            if !env.old
                && let Some(values) = env.at_return
            {
                return match values.get(*i) {
                    Some(Arg::Int(e)) => Ok(Val::Int(e.clone())),
                    Some(Arg::Bool(_)) => Err(unsupported(format!(
                        "the value of parameter {i} at the return is a boolean"
                    ))),
                    Some(Arg::Unknown(why)) => Err(unsupported(format!(
                        "the value of parameter {i} at the return: {why}"
                    ))),
                    None => Err(ill(format!(
                        "the value at the return of parameter {i} of a function with {} parameters",
                        env.params.len()
                    ))),
                };
            }
            match env.params.get(*i) {
                None => Err(ill(format!(
                    "parameter {i} of a function with {} parameters",
                    env.params.len()
                ))),
                Some(IrType::Int) => Ok(Val::Int(Expr::Var(*i as Level))),
                Some(IrType::Bool) => Ok(Val::BoolVar(*i as Level)),
                Some(t) => Err(unsupported(format!(
                    "parameter of type {t}: only int and bool are in the fragment"
                ))),
            }
        }
        ContractExpr::Result => match (&env.result, env.old) {
            (Ok(e), false) => Ok(Val::Int((*e).clone())),
            (_, true) => Err(ill(
                "old(result): the returned value has no value at the entry",
            )),
            (Err(why), false) => Err(unsupported(format!("the returned value: {why}"))),
        },
        ContractExpr::Old(e) => {
            let inner = Env {
                params: env.params,
                result: env.result,
                old: true,
                args: env.args,
                at_return: env.at_return,
            };
            value(e, &inner)
        }
        ContractExpr::Neg(e) => int_op(value(e, env)?, |a| Val::Int(azro_verify_kernel::neg(a))),
        ContractExpr::Not(e) => Ok(match value(e, env)? {
            Val::Lit(b) => Val::Lit(!b),
            Val::BoolVar(l) => Val::Prop(Prop::Eq(
                Box::new(Expr::Var(l)),
                Box::new(Expr::Bool(false)),
            )),
            Val::Prop(p) => Val::Prop(Prop::Implies(Box::new(p), Box::new(Prop::False))),
            Val::Int(_) => return Err(ill("not applied to an integer")),
        }),
        ContractExpr::Binary { kind, lhs, rhs } => {
            let a = value(lhs, env)?;
            let b = value(rhs, env)?;
            binary(*kind, a, b)
        }
    }
}

/// Whether the clause names the parameter of index `index` outside an
/// `old(...)`: that is, whether it speaks of the final value of the
/// parameter at the return.
pub fn mentions(expr: &ContractExpr, index: usize) -> bool {
    match expr {
        ContractExpr::Param(i) => *i == index,
        ContractExpr::Old(_) => false,
        ContractExpr::Int(_) | ContractExpr::Bool(_) | ContractExpr::Result => false,
        ContractExpr::Neg(e) | ContractExpr::Not(e) => mentions(e, index),
        ContractExpr::Binary { lhs, rhs, .. } => mentions(lhs, index) || mentions(rhs, index),
    }
}

fn int_op(v: Val, f: impl FnOnce(Expr) -> Val) -> Result<Val, Elaborated> {
    match v {
        Val::Int(e) => Ok(f(e)),
        _ => Err(ill("an integer operator applied to a boolean")),
    }
}

fn both_int(a: Val, b: Val, f: impl FnOnce(Expr, Expr) -> Val) -> Result<Val, Elaborated> {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => Ok(f(x, y)),
        _ => Err(ill("an integer operator applied to a boolean")),
    }
}

fn prop_of(v: Val) -> Result<Prop, Elaborated> {
    match v {
        Val::Prop(p) => Ok(p),
        Val::Lit(b) => Ok(if b { Prop::True } else { Prop::False }),
        Val::BoolVar(l) => Ok(Prop::Eq(Box::new(Expr::Var(l)), Box::new(Expr::Bool(true)))),
        Val::Int(_) => Err(ill("a boolean operator applied to an integer")),
    }
}

fn is_lit(v: &Val, b: bool) -> bool {
    matches!(v, Val::Lit(x) if *x == b)
}

/// The boolean equality of two boolean values that are not propositions.
fn bool_eq(a: Val, b: Val) -> Result<Val, Elaborated> {
    let expr = |v: &Val| match v {
        Val::Lit(x) => Some(Expr::Bool(*x)),
        Val::BoolVar(l) => Some(Expr::Var(*l)),
        _ => None,
    };
    match (expr(&a), expr(&b)) {
        (Some(x), Some(y)) => Ok(Val::Prop(Prop::Eq(Box::new(x), Box::new(y)))),
        (None, _) | (_, None) => Err(unsupported(
            "the equality or the difference of two boolean propositions: the proposition language of the kernel has no boolean variable for a proposition",
        )),
    }
}

fn binary(kind: BinKind, a: Val, b: Val) -> Result<Val, Elaborated> {
    use BinKind as K;
    use azro_verify_kernel::{add, eq, le, lt, mul, p_and, sub};
    match kind {
        K::Add => both_int(a, b, |x, y| Val::Int(add(x, y))),
        K::Sub => both_int(a, b, |x, y| Val::Int(sub(x, y))),
        K::Mul => both_int(a, b, |x, y| Val::Int(mul(x, y))),
        K::Lt => both_int(a, b, |x, y| Val::Prop(lt(x, y))),
        K::Le => both_int(a, b, |x, y| Val::Prop(le(x, y))),
        K::Gt => both_int(a, b, |x, y| Val::Prop(lt(y, x))),
        K::Ge => both_int(a, b, |x, y| Val::Prop(le(y, x))),
        K::Eq => match (a, b) {
            (Val::Int(x), Val::Int(y)) => Ok(Val::Prop(eq(x, y))),
            (Val::Lit(x), Val::Lit(y)) => Ok(Val::Lit(x == y)),
            (x, y) => bool_eq(x, y),
        },
        K::Ne => match (a, b) {
            (Val::Int(x), Val::Int(y)) => Ok(Val::Prop(Prop::Implies(
                Box::new(le(x.clone(), y.clone())),
                Box::new(lt(x, y)),
            ))),
            (Val::Lit(x), Val::Lit(y)) => Ok(Val::Lit(x != y)),
            (x, y) => bool_eq(x, invert_lit(y)?),
        },
        K::And => match (&a, &b) {
            (x, _) if is_lit(x, false) => Ok(Val::Lit(false)),
            (x, y) if is_lit(x, true) => Ok(y.clone()),
            (_, y) if is_lit(y, false) => Ok(Val::Lit(false)),
            (x, y) if is_lit(y, true) => Ok(x.clone()),
            _ => Ok(Val::Prop(p_and(prop_of(a)?, prop_of(b)?))),
        },
        K::Or => match (&a, &b) {
            (x, _) if is_lit(x, true) => Ok(Val::Lit(true)),
            (x, y) if is_lit(x, false) => Ok(y.clone()),
            (_, y) if is_lit(y, true) => Ok(Val::Lit(true)),
            (x, y) if is_lit(y, false) => Ok(x.clone()),
            _ => {
                let (p, q) = (prop_of(a)?, prop_of(b)?);
                Ok(Val::Prop(Prop::Implies(
                    Box::new(Prop::Implies(Box::new(p), Box::new(q.clone()))),
                    Box::new(q),
                )))
            }
        },
        K::Implies => match (&a, &b) {
            (x, _) if is_lit(x, false) => Ok(Val::Lit(true)),
            (_, y) if is_lit(y, true) => Ok(Val::Lit(true)),
            (x, y) if is_lit(x, true) => Ok(y.clone()),
            _ => Ok(Val::Prop(Prop::Implies(
                Box::new(prop_of(a)?),
                Box::new(prop_of(b)?),
            ))),
        },
    }
}

fn invert_lit(v: Val) -> Result<Val, Elaborated> {
    match v {
        Val::Lit(b) => Ok(Val::Lit(!b)),
        Val::BoolVar(l) => Ok(Val::BoolVar(l)),
        other => Ok(other),
    }
}

/// The context of the parameters of a function: one ghost variable per
/// parameter, at the level of its index. A parameter of another type gets a
/// variable that no clause can name, so that the levels stay the indices.
pub fn context(params: &[IrType]) -> Context {
    let mut ctx = Context::new();
    for ty in params {
        match ty {
            IrType::Bool => {
                ctx.var(KernelType::Bool);
            }
            _ => {
                ctx.var(KernelType::Int);
            }
        }
    }
    ctx
}

/// The facts that hold for every `int` parameter: its value is within the
/// range of the type.
pub fn range_facts(params: &[IrType]) -> Vec<Prop> {
    let mut facts = Vec::new();
    for (i, ty) in params.iter().enumerate() {
        if *ty == IrType::Int {
            let v = Expr::Var(i as Level);
            facts.push(Prop::Le(Box::new(Expr::Int(i64::MIN)), Box::new(v.clone())));
            facts.push(Prop::Le(Box::new(v), Box::new(Expr::Int(i64::MAX))));
        }
    }
    facts
}

/// Whether a declaration of a context is a hypothesis.
pub fn is_hyp(decl: &Decl) -> bool {
    matches!(decl, Decl::Hyp(_))
}
