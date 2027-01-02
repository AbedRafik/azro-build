//! The path summary (item 5 of the brief): a bounded symbolic execution of a
//! function over the linear integer fragment.
//!
//! The fragment holds the constants, `iadd`, `isub`, `ineg`, `imul` with a
//! constant operand, the comparisons, `bnot` (`~x` is `-x - 1`), the copies
//! of values, `jump`, `br` and `ret`. The summary gives, for every normal
//! exit, the path condition and the returned expression, and for every
//! division site and every call site the state of the path that reaches it.
//!
//! Four rules keep the summary sound.
//!
//! * The integer operations of the Typed IR wrap modulo 2^64 while the
//!   kernel reasons on mathematical integers. A sum, a difference, a
//!   product or an opposite of variables is kept as a linear expression
//!   only when the kernel proves, on the path, that the mathematical result
//!   stays within the range of `int`; otherwise the value is tainted with
//!   the name of the operation.
//! * A value produced by any other instruction (a call, a box, a string, a
//!   float, a dynamic operation) is tainted with the name of the
//!   construct: an obligation that depends on it is UNKNOWN with that name.
//! * A loop has no invariant here. The execution enters the body of a loop
//!   once. Every value that a loop binds or defines, and every fact that a
//!   decision inside the loop adds, may change from one iteration to the
//!   next: on a path that entered a loop such a value is tainted `loop`, and
//!   a certificate may use the facts that predate the loop only
//!   ([`Path::check_ctx`]). An obligation that depends on the iteration is
//!   UNKNOWN with the construct `loop`.
//! * A decision on a condition outside the fragment is not known to be
//!   taken: such a path is counted as undetermined
//!   ([`Path::undetermined`]) and cannot establish a violation. The catch
//!   target of a guarded call is entered the same way, since whether the
//!   callee raised is such a decision.

use std::collections::{BTreeMap, HashMap};

use azro_ir::{
    BinaryOp, FnName, Function, Instruction, Op, SourceLoc, Terminator, Type as IrType, UnaryOp,
    ValueId,
};
use azro_verify_kernel::{Context, Expr, Level, Prop, add, le, lt, neg, sub};

use crate::cfg::{Cfg, CfgEdge};
use crate::contract;
use crate::synth::Prover;
use crate::vocabulary::{Evidence, Limit};

/// The name of the construct that taints the values and the facts of a loop.
pub const LOOP: &str = "loop";

/// The symbolic value of an IR value on a path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sym {
    /// A linear integer expression over the variables of the parameters.
    Int(Expr),
    /// A boolean value.
    Bool(BoolSym),
    /// A value outside the fragment; the string names the construct.
    Tainted(String),
}

/// A comparison of two integer expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cmp {
    /// `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>` (written `Lt(b, a)`).
    Gt,
    /// `>=` (written `Le(b, a)`).
    Ge,
}

/// The symbolic value of a boolean.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoolSym {
    /// A literal.
    Lit(bool),
    /// A boolean parameter, by level.
    Var(Level),
    /// A comparison whose operands are in the fragment.
    Cmp(Cmp, Expr, Expr),
    /// A value outside the fragment.
    Tainted(String),
}

/// The state of one path of the symbolic execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Path {
    /// The symbolic value of every IR value defined on the path.
    pub values: HashMap<ValueId, Sym>,
    /// The facts that hold on the path: the ranges of the parameters, the
    /// `requires` clauses and the conditions of the branches taken.
    pub facts: Vec<Prop>,
    /// The context of the kernel: the variables of the parameters, then the
    /// facts and, for every integer equality, its two inequalities.
    pub ctx: Context,
    /// The construct that took the path into a loop, when one did.
    pub taint: Option<String>,
    /// The number of declarations of `ctx` that predate the loop: the only
    /// ones a certificate may use on a path that entered a loop.
    pub reliable: usize,
    /// The number of decisions on a condition outside the fragment.
    pub undetermined: usize,
    /// The blocks already entered on the path.
    pub visited: Vec<bool>,
    /// The evidence of the certificates that bound the wrapping operations
    /// of the path.
    pub aux: Vec<Evidence>,
}

impl Path {
    /// Takes the path into a loop: from here a value bound or defined is
    /// tainted, and only the declarations that predate the loop stay
    /// reliable.
    pub fn enter_loop(&mut self) {
        if self.taint.is_none() {
            self.reliable = self.reliable.min(self.ctx.len());
            self.taint = Some(LOOP.to_owned());
        }
    }

    /// Whether the path entered a loop.
    pub fn in_loop(&self) -> bool {
        self.taint.is_some()
    }

    /// Adds a fact that holds on the path. An integer equality is added
    /// with its two inequalities, so that the search of the synthesis needs
    /// nonnegative multipliers only.
    pub fn add_fact(&mut self, fact: Prop, int_params: &[bool]) {
        if let Prop::Eq(a, b) = &fact
            && is_int_expr(a, int_params)
        {
            self.ctx.hyp(le((**a).clone(), (**b).clone()));
            self.ctx.hyp(le((**b).clone(), (**a).clone()));
        }
        self.ctx.hyp(fact.clone());
        self.facts.push(fact);
    }

    /// The context a certificate may use: every declaration of the path, or
    /// the declarations that predate the loop when the path entered one.
    pub fn check_ctx(&self) -> Context {
        match &self.taint {
            None => self.ctx.clone(),
            Some(_) => Context {
                decls: self.ctx.decls[..self.reliable].to_vec(),
            },
        }
    }

    /// The symbolic value of an IR value.
    pub fn sym(&self, v: &ValueId) -> Sym {
        self.values
            .get(v)
            .cloned()
            .unwrap_or_else(|| Sym::Tainted("an undefined value".to_owned()))
    }

    /// The value of a definition on the path: a constant stays exact inside
    /// a loop, anything else is tainted with the name of the loop.
    fn defined(&self, value: Sym) -> Sym {
        match (&self.taint, &value) {
            (None, _) | (_, Sym::Int(Expr::Int(_))) | (_, Sym::Bool(BoolSym::Lit(_))) => value,
            (Some(why), _) => Sym::Tainted(why.clone()),
        }
    }
}

/// The limit that a tainted value imposes on an obligation that depends on
/// it.
pub fn taint_limit(why: &str) -> Limit {
    if why == LOOP {
        Limit::AbsentInvariant(LOOP.to_owned())
    } else if why.starts_with(NONLINEAR) {
        Limit::Nonlinear
    } else {
        Limit::Unsupported(why.to_owned())
    }
}

/// The start of the message of a product of two non-constant values.
const NONLINEAR: &str = "imul with two non-constant operands";

/// Whether an expression is an integer: the variables of the parameters
/// have the types of the function.
fn is_int_expr(e: &Expr, int_params: &[bool]) -> bool {
    match e {
        Expr::Int(_) | Expr::Neg(_) | Expr::Add(_, _) | Expr::Sub(_, _) | Expr::Mul(_, _) => true,
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_, _) | Expr::Or(_, _) => false,
        Expr::Var(l) => int_params.get(*l as usize).copied().unwrap_or(false),
    }
}

/// A normal exit of the function on one path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Exit {
    /// The block that returns.
    pub block: usize,
    /// The returned value.
    pub value: Sym,
    /// The final value of every parameter of the function, in the order of
    /// the parameters: the value a parameter names in an `ensures` clause
    /// (decision D0024).
    pub parameters: Vec<Sym>,
    /// The path that reaches the exit.
    pub path: Path,
}

/// The final values of the parameters at the returns of a function whose
/// body was translated, as the translation records them (decision D0024).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AtReturn {
    /// For every block that returns, by its index in `Function::blocks`, the
    /// IR value of every parameter at that return, in the order of the
    /// parameters. Empty for a function without such a record (hand-written
    /// IR): a parameter then keeps its value at the entry.
    pub values: BTreeMap<usize, Vec<ValueId>>,
    /// The construct that took the body out of the fragment. The function is
    /// then a stub and the final value of a parameter is unknown: a clause
    /// that speaks of it is UNKNOWN, never PROVEN on the value at the entry.
    pub outside: Option<String>,
}

/// The kind of a site that the automatic analysis inspects.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SiteKind {
    /// `ifloor_div` or `imod`.
    Division,
    /// `iadd`, `isub` or `imul`.
    Arithmetic,
}

/// A division or an arithmetic operation reached on one path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    /// The block of the operation.
    pub block: usize,
    /// The rank of the instruction in the block.
    pub index: usize,
    /// The kind of site.
    pub kind: SiteKind,
    /// The operation of the site.
    pub op: BinaryOp,
    /// The left operand.
    pub lhs: Sym,
    /// The right operand.
    pub rhs: Sym,
    /// The path that reaches the site.
    pub path: Path,
}

/// A call reached on one path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSite {
    /// The callee.
    pub callee: FnName,
    /// The arguments.
    pub args: Vec<Sym>,
    /// The position of the call.
    pub position: SourceLoc,
    /// The path that reaches the call.
    pub path: Path,
}

/// A `raise` of an arithmetic code reached on one path (AZ-0207): the path
/// reaches the raise of a guard, which is the fault of the instruction the
/// guard stands for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raised {
    /// The code of the raise.
    pub code: azro_ir::ErrorCode,
    /// The position of the raise.
    pub position: SourceLoc,
    /// The path that reaches the raise.
    pub path: Path,
}

/// The summary of a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Summary {
    /// Every normal exit, one per path.
    pub exits: Vec<Exit>,
    /// The division and arithmetic sites, one per path that reaches them.
    pub sites: Vec<Site>,
    /// The call sites, one per path that reaches them.
    pub calls: Vec<CallSite>,
    /// The `raise` terminators of arithmetic codes, one per path that
    /// reaches them (AZ-0207).
    pub raises: Vec<Raised>,
    /// Whether every path was explored to its end within the budget of
    /// steps. When it is false, an exit may be missing: an obligation is
    /// then UNKNOWN, never PROVEN.
    pub complete: bool,
    /// The number of paths dropped because they entered a block a second
    /// time: the paths that leave a loop after a later iteration. An
    /// instruction that no path reaches is not proven vacuous while this is
    /// not zero.
    pub dropped: usize,
}

impl Summary {
    /// The limit that the budget of the path summary imposes.
    pub fn budget_limit(&self) -> Limit {
        Limit::Budget("steps of the path summary".to_owned())
    }
}

/// Runs the bounded symbolic execution of a function. `requires` are the
/// propositions of the `requires` clauses of its contract; `max_steps` is
/// the largest number of blocks the execution may enter. A parameter keeps
/// its value at the entry at every exit; [`summarize_with`] records the
/// values the translation gives at the returns.
pub fn summarize(
    function: &Function,
    requires: &[Prop],
    prover: &mut Prover,
    max_steps: usize,
) -> Summary {
    summarize_with(function, requires, prover, max_steps, &AtReturn::default())
}

/// Runs the bounded symbolic execution of a function whose body was
/// translated, with the final values of its parameters at its returns
/// ([`AtReturn`], decision D0024).
#[allow(clippy::too_many_lines)]
pub fn summarize_with(
    function: &Function,
    requires: &[Prop],
    prover: &mut Prover,
    max_steps: usize,
    at_return: &AtReturn,
) -> Summary {
    let cfg = Cfg::of(function);
    let param_types: Vec<IrType> = function.params.iter().map(|p| p.ty.clone()).collect();
    let int_params: Vec<bool> = param_types.iter().map(|t| *t == IrType::Int).collect();
    let mut path = Path {
        values: HashMap::new(),
        facts: Vec::new(),
        ctx: contract::context(&param_types),
        taint: None,
        reliable: 0,
        undetermined: 0,
        visited: vec![false; cfg.block_count],
        aux: Vec::new(),
    };
    for (i, p) in function.params.iter().enumerate() {
        let sym = match p.ty {
            IrType::Int => Sym::Int(Expr::Var(i as Level)),
            IrType::Bool => Sym::Bool(BoolSym::Var(i as Level)),
            ref t => Sym::Tainted(format!("parameter of type {t}")),
        };
        path.values.insert(p.name.clone(), sym);
    }
    for fact in contract::range_facts(&param_types) {
        path.add_fact(fact, &int_params);
    }
    for r in requires {
        path.add_fact(r.clone(), &int_params);
    }
    path.reliable = path.ctx.len();
    let mut summary = Summary {
        exits: Vec::new(),
        sites: Vec::new(),
        calls: Vec::new(),
        raises: Vec::new(),
        complete: true,
        dropped: 0,
    };
    let mut stack: Vec<(usize, Path)> = vec![(0, path)];
    let mut steps = 0usize;
    while let Some((b, mut path)) = stack.pop() {
        steps += 1;
        if steps > max_steps {
            summary.complete = false;
            break;
        }
        if cfg.on_cycle[b] {
            path.enter_loop();
        }
        if path.visited[b] {
            summary.dropped += 1;
            continue;
        }
        path.visited[b] = true;
        let block = &function.blocks[b];
        for (index, instr) in block.instrs.iter().enumerate() {
            // The sites belong to the `int` profile: the module that
            // decides them records the one this instruction is.
            crate::arithmetic::push_site(&mut summary, &path, b, index, instr);
            execute(&mut path, instr, prover, &mut summary.calls);
            // A guarded call hands its error to its catch target (AZ-0162):
            // the execution forks there with the state at the call, before
            // the instructions that follow it.
            if let Some(target) = cfg.catch[b][index] {
                let mut caught = path.clone();
                caught.undetermined += 1;
                stack.push((target, caught));
            }
        }
        match &block.term {
            Terminator::Jump { .. } => {
                enter(&cfg, &cfg.edges[b][0], path, &mut stack);
            }
            Terminator::Br { cond, .. } => {
                let (then_edge, else_edge) = (&cfg.edges[b][0], &cfg.edges[b][1]);
                match path.sym(cond) {
                    Sym::Bool(BoolSym::Lit(true)) => {
                        enter(&cfg, then_edge, path, &mut stack);
                    }
                    Sym::Bool(BoolSym::Lit(false)) => {
                        enter(&cfg, else_edge, path, &mut stack);
                    }
                    Sym::Bool(BoolSym::Var(l)) => {
                        let mut then_path = path.clone();
                        then_path.add_fact(
                            Prop::Eq(Box::new(Expr::Var(l)), Box::new(Expr::Bool(true))),
                            &int_params,
                        );
                        enter(&cfg, then_edge, then_path, &mut stack);
                        path.add_fact(
                            Prop::Eq(Box::new(Expr::Var(l)), Box::new(Expr::Bool(false))),
                            &int_params,
                        );
                        enter(&cfg, else_edge, path, &mut stack);
                    }
                    Sym::Bool(BoolSym::Cmp(cmp, a, b)) => {
                        let mut then_path = path.clone();
                        then_path.add_fact(cmp_prop(cmp, &a, &b), &int_params);
                        enter(&cfg, then_edge, then_path, &mut stack);
                        // The negation of an equality is a disjunction over
                        // the integers: one path per disjunct.
                        for neg in cmp_negation(cmp, &a, &b) {
                            let mut else_path = path.clone();
                            else_path.add_fact(neg, &int_params);
                            enter(&cfg, else_edge, else_path, &mut stack);
                        }
                    }
                    _ => {
                        let mut other = path.clone();
                        other.undetermined += 1;
                        path.undetermined += 1;
                        enter(&cfg, then_edge, path, &mut stack);
                        enter(&cfg, else_edge, other, &mut stack);
                    }
                }
            }
            Terminator::Ret { value, .. } => {
                let returned = value
                    .as_ref()
                    .map(|v| path.sym(v))
                    .unwrap_or_else(|| Sym::Tainted("a return without a value".to_owned()));
                let parameters = final_parameters(function, &path, b, at_return);
                summary.exits.push(Exit {
                    block: b,
                    value: returned,
                    parameters,
                    path,
                });
            }
            // A `raise` of an arithmetic code is the fault of the instruction
            // its guard stands for (AZ-0207): its path is kept for the `int`
            // profile. Every other raise ends the path.
            Terminator::Raise { code, loc, .. } if crate::arithmetic::is_arithmetic_code(*code) => {
                summary.raises.push(Raised {
                    code: *code,
                    position: *loc,
                    path,
                });
            }
            Terminator::RetErr
            | Terminator::Raise { .. }
            | Terminator::RaiseType { .. }
            | Terminator::RaiseUndefined { .. }
            | Terminator::RaiseErr { .. }
            | Terminator::RaiseValue { .. } => {}
        }
    }
    summary
}

/// The final value of every parameter at the return of the block `block`:
/// the value the translation recorded, the value at the entry when nothing
/// was recorded, a tainted value when the body is outside the fragment or
/// the return is missing from a record that has others.
fn final_parameters(
    function: &Function,
    path: &Path,
    block: usize,
    at_return: &AtReturn,
) -> Vec<Sym> {
    let count = function.params.len();
    if let Some(construct) = &at_return.outside {
        let why = format!("the body of the function is outside the fragment: {construct}");
        return vec![Sym::Tainted(why); count];
    }
    match at_return.values.get(&block) {
        Some(values) if values.len() == count => values.iter().map(|v| path.sym(v)).collect(),
        None if at_return.values.is_empty() => {
            function.params.iter().map(|p| path.sym(&p.name)).collect()
        }
        None => vec![Sym::Tainted(UNRECORDED.to_owned()); count],
        Some(_) => vec![Sym::Tainted(UNRECORDED.to_owned()); count],
    }
}

/// The construct that taints a parameter whose final value was not recorded.
const UNRECORDED: &str = "a return whose final values of the parameters are not recorded";

/// Continues the execution on an edge: the parameters of the target receive
/// the values of the arguments.
fn enter(cfg: &Cfg, edge: &CfgEdge, mut path: Path, stack: &mut Vec<(usize, Path)>) {
    if cfg.on_cycle[edge.target] {
        path.enter_loop();
    }
    for (param, arg) in cfg.params[edge.target].iter().zip(&edge.args) {
        let value = path.defined(path.sym(arg));
        path.values.insert(param.clone(), value);
    }
    stack.push((edge.target, path));
}

/// The proposition of a comparison.
fn cmp_prop(cmp: Cmp, a: &Expr, b: &Expr) -> Prop {
    match cmp {
        Cmp::Eq => Prop::Eq(Box::new(a.clone()), Box::new(b.clone())),
        Cmp::Ne => Prop::Implies(
            Box::new(le(a.clone(), b.clone())),
            Box::new(lt(a.clone(), b.clone())),
        ),
        Cmp::Lt => lt(a.clone(), b.clone()),
        Cmp::Le => le(a.clone(), b.clone()),
        Cmp::Gt => lt(b.clone(), a.clone()),
        Cmp::Ge => le(b.clone(), a.clone()),
    }
}

/// The propositions that each state the negation of a comparison.
fn cmp_negation(cmp: Cmp, a: &Expr, b: &Expr) -> Vec<Prop> {
    match cmp {
        Cmp::Eq => vec![lt(a.clone(), b.clone()), lt(b.clone(), a.clone())],
        Cmp::Ne => vec![Prop::Eq(Box::new(a.clone()), Box::new(b.clone()))],
        Cmp::Lt => vec![le(b.clone(), a.clone())],
        Cmp::Le => vec![lt(b.clone(), a.clone())],
        Cmp::Gt => vec![le(a.clone(), b.clone())],
        Cmp::Ge => vec![lt(a.clone(), b.clone())],
    }
}

fn cmp_of(op: BinaryOp) -> Option<Cmp> {
    match op {
        BinaryOp::IEq => Some(Cmp::Eq),
        BinaryOp::INe => Some(Cmp::Ne),
        BinaryOp::ILt => Some(Cmp::Lt),
        BinaryOp::ILe => Some(Cmp::Le),
        BinaryOp::IGt => Some(Cmp::Gt),
        BinaryOp::IGe => Some(Cmp::Ge),
        _ => None,
    }
}

/// Whether an expression has a variable.
fn has_vars(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Bool(_) => false,
        Expr::Var(_) => true,
        Expr::Neg(a) | Expr::Not(a) => has_vars(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::And(a, b) | Expr::Or(a, b) => {
            has_vars(a) || has_vars(b)
        }
    }
}

/// The value of a closed expression, wrapped modulo 2^64 as the Typed IR
/// does.
fn closed_value(e: &Expr) -> i128 {
    match e {
        Expr::Int(k) => i128::from(*k),
        Expr::Neg(a) => -closed_value(a),
        Expr::Add(a, b) => closed_value(a).wrapping_add(closed_value(b)),
        Expr::Sub(a, b) => closed_value(a).wrapping_sub(closed_value(b)),
        Expr::Mul(a, b) => closed_value(a).wrapping_mul(closed_value(b)),
        _ => 0,
    }
}

/// The symbolic value of a wrapping integer operation: the linear
/// expression when the kernel proves that it stays within the range of
/// `int` on the path, a tainted value otherwise.
fn bounded(path: &mut Path, e: Expr, prover: &mut Prover, construct: &str) -> Sym {
    if !has_vars(&e) {
        return Sym::Int(Expr::Int(closed_value(&e) as i64));
    }
    let ctx = path.check_ctx();
    let lower = le(Expr::Int(i64::MIN), e.clone());
    let upper = le(e.clone(), Expr::Int(i64::MAX));
    let proven = match (prover.prove(&lower, &ctx), prover.prove(&upper, &ctx)) {
        (Ok(a), Ok(b)) => {
            path.aux.push(a.evidence);
            path.aux.push(b.evidence);
            true
        }
        _ => false,
    };
    if proven {
        Sym::Int(e)
    } else {
        Sym::Tainted(format!(
            "{construct} that may wrap: no certificate that the result stays within the range of int"
        ))
    }
}

fn int_arg(v: &Sym) -> Option<Expr> {
    match v {
        Sym::Int(e) => Some(e.clone()),
        _ => None,
    }
}

fn outside(op: BinaryOp) -> String {
    format!("{op} of a value outside the fragment")
}

/// Executes one instruction on a path.
fn execute(path: &mut Path, instr: &Instruction, prover: &mut Prover, calls: &mut Vec<CallSite>) {
    let value: Option<Sym> = match &instr.op {
        Op::ConstInt(c) => Some(Sym::Int(Expr::Int(*c))),
        Op::ConstBool(b) => Some(Sym::Bool(BoolSym::Lit(*b))),
        Op::ConstFloat(_) => Some(Sym::Tainted("const.float".to_owned())),
        Op::ConstStr(_) => Some(Sym::Tainted("const.str".to_owned())),
        // The two reads of the pending error (AZ-0157): pure reads of a value the analysis does not model.
        Op::ErrTake | Op::ErrCode => Some(Sym::Tainted("err".to_owned())),
        // The text of a value (AZ-0161): a string box the analysis does not model.
        Op::ValueText { .. } => Some(Sym::Tainted("value.text".to_owned())),
        // The services of a string (AZ-0164): opaque here, as the list forms are.
        Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::StrSplit { .. } => Some(Sym::Tainted("str.*".to_owned())),
        Op::StrLen { .. } => Some(Sym::Tainted("str.len".to_owned())),
        // The index of the first occurrence of a part (AZ-0171): opaque here too.
        Op::StrFind { .. } => Some(Sym::Tainted("str.find".to_owned())),
        // The code point of the first scalar value (AZ-0325): opaque here too.
        Op::StrOrd { .. } => Some(Sym::Tainted("str.ord".to_owned())),
        // The string of a code point and the hexadecimal of an int (AZ-0342): opaque here too.
        Op::IntChr { .. } => Some(Sym::Tainted("int.chr".to_owned())),
        Op::IntHex { .. } => Some(Sym::Tainted("int.hex".to_owned())),
        // The conversions of the built-ins (AZ-0165): boxes the analysis does not model.
        Op::DictKeys { .. } => Some(Sym::Tainted("dict.keys".to_owned())),
        Op::TypeName { .. } => Some(Sym::Tainted("type.name".to_owned())),
        Op::StrParseInt { .. } => Some(Sym::Tainted("str.parse_int".to_owned())),
        Op::StrParseFloat { .. } => Some(Sym::Tainted("str.parse_float".to_owned())),
        Op::ConstNone => Some(Sym::Tainted("const.none".to_owned())),
        Op::Box { .. } => Some(Sym::Tainted("box".to_owned())),
        Op::Unbox { .. } => Some(Sym::Tainted("unbox".to_owned())),
        Op::KindTest { .. } => Some(Sym::Tainted("kind.test".to_owned())),
        Op::LoadGlobal { .. } => Some(Sym::Tainted("load.global".to_owned())),
        Op::LoadLocal { .. } => Some(Sym::Tainted("load.local".to_owned())),
        Op::StoreBox { .. } => None,
        Op::Truthy { .. } | Op::DynTruthy { .. } => {
            Some(Sym::Bool(BoolSym::Tainted("truthy".to_owned())))
        }
        Op::Unary { op, operand } => {
            let arg = path.sym(operand);
            match op {
                UnaryOp::INeg => Some(
                    int_arg(&arg)
                        .map_or_else(|| arg.clone(), |e| bounded(path, neg(e), prover, "ineg")),
                ),
                UnaryOp::BNot => Some(int_arg(&arg).map_or_else(
                    || arg.clone(),
                    |e| bounded(path, sub(neg(e), Expr::Int(1)), prover, "bnot"),
                )),
                UnaryOp::I2F | UnaryOp::B2I | UnaryOp::FNeg | UnaryOp::FSqrt => {
                    Some(Sym::Tainted(op.to_string()))
                }
            }
        }
        Op::Binary { op, lhs, rhs } => {
            let (a, b) = (path.sym(lhs), path.sym(rhs));
            match op {
                BinaryOp::IAdd | BinaryOp::ISub | BinaryOp::IMul => {
                    match (int_arg(&a), int_arg(&b)) {
                        (Some(x), Some(y)) => {
                            let e = match op {
                                BinaryOp::IAdd => add(x, y),
                                BinaryOp::ISub => sub(x, y),
                                _ => {
                                    if !has_vars(&x) || !has_vars(&y) {
                                        Expr::Mul(Box::new(x), Box::new(y))
                                    } else {
                                        return put(
                                            path,
                                            instr,
                                            Some(Sym::Tainted(format!(
                                                "{NONLINEAR}: the product of two variables is not linear"
                                            ))),
                                        );
                                    }
                                }
                            };
                            Some(bounded(path, e, prover, &op.to_string()))
                        }
                        _ => Some(Sym::Tainted(outside(*op))),
                    }
                }
                BinaryOp::IEq
                | BinaryOp::INe
                | BinaryOp::ILt
                | BinaryOp::ILe
                | BinaryOp::IGt
                | BinaryOp::IGe => Some(match (int_arg(&a), int_arg(&b)) {
                    (Some(x), Some(y)) => {
                        Sym::Bool(BoolSym::Cmp(cmp_of(*op).unwrap_or(Cmp::Eq), x, y))
                    }
                    _ => Sym::Bool(BoolSym::Tainted(outside(*op))),
                }),
                _ => Some(Sym::Tainted(op.to_string())),
            }
        }
        Op::Call { callee, args, .. } => {
            calls.push(CallSite {
                callee: callee.clone(),
                args: args.iter().map(|a| path.sym(a)).collect(),
                position: instr.loc,
                path: path.clone(),
            });
            Some(Sym::Tainted("call".to_owned()))
        }
        Op::DynCall { .. } => Some(Sym::Tainted("dyn.call".to_owned())),
        Op::Print { .. } => None,
        Op::DynBinop { .. } => Some(Sym::Tainted("dyn.binop".to_owned())),
        Op::DynUnop { .. } => Some(Sym::Tainted("dyn.unop".to_owned())),
        // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`): its forms are
        // opaque here, as `box` is; the analysis decides nothing about a block of the host.
        Op::MemBlockAlloc { .. } | Op::MemBlockBorrow { .. } | Op::MemBlockRead { .. } => {
            Some(Sym::Tainted("mem.*".to_owned()))
        }
        Op::MemBlockRelease { .. } => None,
        // The list forms (AZ-0099, slice 4b): opaque here, as `mem.*` is; the
        // analysis decides nothing about a list of the managed heap.
        Op::ListNew { .. } | Op::ListGet { .. } => Some(Sym::Tainted("list.*".to_owned())),
        // A tuple (AZ-0159) is opaque here, as a list is: a value the services
        // of the runtime answer, which may raise and may collect.
        Op::TupleNew { .. } => Some(Sym::Tainted("tuple.*".to_owned())),
        Op::ListLen { .. } => Some(Sym::Tainted("list.len".to_owned())),
        Op::ListSet { .. } | Op::ListAppend { .. } => None,
        // The dict forms (AZ-0099, slice 4d) decide nothing more: a read
        // value is tainted like a read element, the length and the
        // membership are tainted, a store defines nothing.
        Op::DictNew { .. } | Op::DictGet { .. } => Some(Sym::Tainted("dict.*".to_owned())),
        Op::DictLen { .. } => Some(Sym::Tainted("dict.len".to_owned())),
        Op::DictHas { .. } => Some(Sym::Tainted("dict.has".to_owned())),
        Op::DictSet { .. } => None,
        // The forms of a function value (AZ-0066) decide nothing: a function value and
        // the new list of a callback are tainted, as a value read from a collection is.
        Op::FnRef { .. } => Some(Sym::Tainted("fn.ref".to_owned())),
        Op::FnClosure { .. } => Some(Sym::Tainted("fn.closure".to_owned())),
        Op::ClosureGet { .. } => Some(Sym::Tainted("closure.get".to_owned())),
        Op::ListMap { .. } | Op::ListFilter { .. } => Some(Sym::Tainted("list.*".to_owned())),
        // The class forms (AZ-0158) decide nothing: a class object, an
        // instance, a read attribute and the result of a method are tainted,
        // as a value read from a collection is; a store defines nothing.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceCall { .. } => Some(Sym::Tainted("class.*".to_owned())),
        Op::InstanceSet { .. } => None,
    };
    put(path, instr, value);
}

/// Stores the value of the instruction, when it defines one.
fn put(path: &mut Path, instr: &Instruction, value: Option<Sym>) {
    if let (Some(result), Some(value)) = (&instr.result, value) {
        let value = path.defined(value);
        path.values.insert(result.clone(), value);
    }
}
