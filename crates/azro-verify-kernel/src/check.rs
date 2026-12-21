//! The checker: the only code that establishes that a proof term proves a
//! proposition in a context.
//!
//! The checker works in checking mode: every node of a proof term carries the
//! propositions it uses, and the checker verifies each of them against the
//! proposition it expects. It infers nothing and searches nothing. A check
//! ends in exactly one of three ways: the term is complete and proves the
//! proposition (`Ok`), the term is wrong (`Outcome::Fail`), or the kernel
//! could not decide (`Outcome::Inconclusive`).

use std::borrow::Cow;

use crate::arith::{self, ArithError, Combination, Constraint, Limit, Lin, Rat, WorkBudget};
use crate::axioms::Axiom;
use crate::decode::{self, DecodeError};
use crate::digest::{Digest, sha256};
use crate::limits::Limits;
use crate::syntax::{Context, Decl, Expr, Level, Prop, Term, Type, Weight};

/// The verdict of a check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Verdict {
    /// A complete proof term proves the exact proposition in the exact context.
    Pass,
    /// The evidence does not prove the proposition.
    Fail,
    /// The kernel could not decide within its bounds, or does not support a
    /// construct of the evidence.
    Inconclusive,
}

/// Why a check ended with its verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Reason {
    /// The proof term is complete and proves the proposition.
    CompleteProof,
    /// No proof term was given.
    MissingProof,
    /// The bytes of the artifact are not a proof term of the format.
    MalformedArtifact,
    /// The bytes of the artifact end before the proof term is complete.
    TruncatedArtifact,
    /// The proof term contains a hole.
    Hole,
    /// A declaration of the context is not well-formed.
    IllFormedContext,
    /// The proposition of the check is not well-formed in the context.
    IllFormedGoal,
    /// A proposition or an expression of the proof term is not well-formed.
    IllFormedTerm,
    /// A node of the proof term does not prove the proposition it is checked against.
    WrongProposition,
    /// A node names an axiom that the registry does not hold.
    UnknownAxiom,
    /// An arithmetic certificate does not establish its proposition.
    InvalidCertificate,
    /// The artifact is in a version of the format that this kernel does not read.
    UnsupportedFormatVersion,
    /// A construct is outside the fragment that the kernel decides.
    UnsupportedConstruct,
    /// The proof term is deeper than the bound.
    DepthLimitReached,
    /// The work of the check reached the bound.
    WorkLimitReached,
    /// The artifact is larger than the bound.
    InputSizeLimit,
    /// The kernel could not complete a computation within its arithmetic bound.
    InternalError,
}

/// A way the check did not pass. There is no variant for a pass: the checker
/// reports a pass only by returning `Ok`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// The evidence is wrong.
    Fail(Reason),
    /// The kernel could not decide.
    Inconclusive(Reason),
}

type Res = Result<(), Outcome>;

/// The digests of every semantic input of a check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InputDigest {
    /// The digest of the proposition.
    pub goal: Digest,
    /// The digest of the context.
    pub context: Digest,
    /// The digest of the registry of axioms.
    pub registry: Digest,
    /// The digest of the key: the version of the kernel, the version of the
    /// format, the registry, the context and the proposition.
    pub key: Digest,
}

/// The result of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    /// The verdict.
    pub verdict: Verdict,
    /// The reason of the verdict.
    pub reason: Reason,
    /// The registry of axioms of the kernel, listed in every result.
    pub registry: &'static [Axiom],
    /// The digest of the registry.
    pub registry_digest: Digest,
    /// The axioms that the proof term used, in the order of their first use.
    pub axioms_used: Vec<u16>,
    /// The digests of the inputs; `None` when an input is not well-formed.
    pub inputs: Option<InputDigest>,
    /// The units of work that the check used.
    pub work_used: u64,
    /// The largest depth that the check reached.
    pub depth_used: u32,
    /// The hole of a proof term that contains one.
    pub hole: Option<u32>,
    /// The path of the node where the check ended: the rank of each child,
    /// from the root.
    pub path: Vec<u32>,
}

impl Report {
    /// Whether the verdict is PASS.
    pub fn is_pass(&self) -> bool {
        self.verdict == Verdict::Pass
    }
}

enum CtxItem<'a> {
    Hyp(Cow<'a, Prop>),
    Var(Type),
    Place,
}

/// The checker of one check. Its context starts as the context of the check
/// and grows with the hypotheses of the nodes that introduce them.
pub struct Checker<'a> {
    registry: &'a [Axiom],
    ctx: Vec<CtxItem<'a>>,
    max_depth: u32,
    max_work: u64,
    work: u64,
    depth: u32,
    depth_used: u32,
    axioms_used: Vec<u16>,
    path: Vec<u32>,
    fail_path: Vec<u32>,
    hole: Option<u32>,
}

impl<'a> Checker<'a> {
    /// A checker for a registry of axioms and limits.
    pub fn new(registry: &'a [Axiom], limits: Limits) -> Self {
        Checker {
            registry,
            ctx: Vec::new(),
            max_depth: limits.max_depth,
            max_work: limits.max_work,
            work: 0,
            depth: 0,
            depth_used: 0,
            axioms_used: Vec::new(),
            path: Vec::new(),
            fail_path: Vec::new(),
            hole: None,
        }
    }

    /// The units of work used so far.
    pub fn work_used(&self) -> u64 {
        self.work
    }

    /// The largest depth reached so far.
    pub fn depth_used(&self) -> u32 {
        self.depth_used
    }

    /// The axioms used so far.
    pub fn axioms_used(&self) -> &[u16] {
        &self.axioms_used
    }

    /// The first hole met.
    pub fn hole(&self) -> Option<u32> {
        self.hole
    }

    /// The path of the node where the check ended.
    pub fn fail_path(&self) -> &[u32] {
        &self.fail_path
    }

    fn fail(&mut self, reason: Reason) -> Outcome {
        self.fail_path.clone_from(&self.path);
        Outcome::Fail(reason)
    }

    fn inconclusive(&mut self, reason: Reason) -> Outcome {
        self.fail_path.clone_from(&self.path);
        Outcome::Inconclusive(reason)
    }

    fn charge(&mut self, n: u64) -> Res {
        let Some(w) = self.work.checked_add(n) else {
            return Err(self.inconclusive(Reason::WorkLimitReached));
        };
        if w > self.max_work {
            return Err(self.inconclusive(Reason::WorkLimitReached));
        }
        self.work = w;
        Ok(())
    }

    fn enter(&mut self) -> Res {
        let Some(d) = self.depth.checked_add(1) else {
            return Err(self.inconclusive(Reason::DepthLimitReached));
        };
        if d > self.max_depth {
            return Err(self.inconclusive(Reason::DepthLimitReached));
        }
        self.depth = d;
        self.depth_used = self.depth_used.max(d);
        Ok(())
    }

    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn arith(&mut self, e: ArithError) -> Outcome {
        match e {
            ArithError::Overflow | ArithError::IllTyped => self.inconclusive(Reason::InternalError),
            ArithError::Limit => self.inconclusive(Reason::WorkLimitReached),
            ArithError::NotLinear => self.inconclusive(Reason::UnsupportedConstruct),
        }
    }

    /// Charges one unit of work for each node of a proposition, as when the
    /// proposition is copied.
    fn touch_prop(&mut self, p: &Prop) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = match p {
            Prop::True | Prop::False | Prop::Own(_, _) => Ok(()),
            Prop::Eq(a, b) | Prop::Le(a, b) | Prop::Lt(a, b) => {
                self.touch_expr(a).and_then(|_| self.touch_expr(b))
            }
            Prop::And(a, b) | Prop::Implies(a, b) => {
                self.touch_prop(a).and_then(|_| self.touch_prop(b))
            }
        };
        self.leave();
        r
    }

    fn touch_expr(&mut self, e: &Expr) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = match e {
            Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) => Ok(()),
            Expr::Neg(a) | Expr::Not(a) => self.touch_expr(a),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b) => self.touch_expr(a).and_then(|_| self.touch_expr(b)),
        };
        self.leave();
        r
    }

    /// Adds the declarations of the context, after checking that each is
    /// well-formed in the context of the declarations before it.
    pub fn push_context(&mut self, context: &'a Context) -> Res {
        for decl in &context.decls {
            match decl {
                Decl::Hyp(p) => {
                    self.wf_prop(p)?;
                    self.ctx.push(CtxItem::Hyp(Cow::Borrowed(p)));
                }
                Decl::Var(t) => self.ctx.push(CtxItem::Var(*t)),
                Decl::Place => self.ctx.push(CtxItem::Place),
            }
        }
        Ok(())
    }

    fn hypothesis(&self, l: Level) -> Option<Cow<'a, Prop>> {
        match self.ctx.get(l as usize) {
            Some(CtxItem::Hyp(p)) => Some(p.clone()),
            _ => None,
        }
    }

    /// Checks that a proposition is well-formed in the current context.
    pub fn wf_prop(&mut self, p: &Prop) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = match p {
            Prop::True | Prop::False => Ok(()),
            Prop::Eq(a, b) => {
                let ta = self.expr_type(a)?;
                let tb = self.expr_type(b)?;
                if ta == tb {
                    Ok(())
                } else {
                    Err(self.fail(Reason::IllFormedTerm))
                }
            }
            Prop::Le(a, b) | Prop::Lt(a, b) => {
                if self.expr_type(a)? == Type::Int && self.expr_type(b)? == Type::Int {
                    Ok(())
                } else {
                    Err(self.fail(Reason::IllFormedTerm))
                }
            }
            Prop::And(a, b) | Prop::Implies(a, b) => self.wf_prop(a).and_then(|_| self.wf_prop(b)),
            Prop::Own(_, l) => match self.ctx.get(*l as usize) {
                Some(CtxItem::Place) => Ok(()),
                _ => Err(self.fail(Reason::IllFormedTerm)),
            },
        };
        self.leave();
        r
    }

    fn expr_type(&mut self, e: &Expr) -> Result<Type, Outcome> {
        self.enter()?;
        self.charge(1)?;
        let r = match e {
            Expr::Int(_) => Ok(Type::Int),
            Expr::Bool(_) => Ok(Type::Bool),
            Expr::Var(l) => match self.ctx.get(*l as usize) {
                Some(CtxItem::Var(t)) => Ok(*t),
                _ => Err(self.fail(Reason::IllFormedTerm)),
            },
            Expr::Neg(a) => self.expect(a, Type::Int, Type::Int),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => self
                .expect(a, Type::Int, Type::Int)
                .and_then(|_| self.expect(b, Type::Int, Type::Int)),
            Expr::Not(a) => self.expect(a, Type::Bool, Type::Bool),
            Expr::And(a, b) | Expr::Or(a, b) => self
                .expect(a, Type::Bool, Type::Bool)
                .and_then(|_| self.expect(b, Type::Bool, Type::Bool)),
        };
        self.leave();
        r
    }

    fn expect(&mut self, arg: &Expr, want: Type, give: Type) -> Result<Type, Outcome> {
        if self.expr_type(arg)? == want {
            Ok(give)
        } else {
            Err(self.fail(Reason::IllFormedTerm))
        }
    }

    fn same_prop(&mut self, expected: &Prop, given: &Prop) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = match (expected, given) {
            (Prop::True, Prop::True) | (Prop::False, Prop::False) => Ok(()),
            (Prop::Eq(a, b), Prop::Eq(c, d))
            | (Prop::Le(a, b), Prop::Le(c, d))
            | (Prop::Lt(a, b), Prop::Lt(c, d)) => {
                self.same_expr(a, c).and_then(|_| self.same_expr(b, d))
            }
            (Prop::And(a, b), Prop::And(c, d)) | (Prop::Implies(a, b), Prop::Implies(c, d)) => {
                self.same_prop(a, c).and_then(|_| self.same_prop(b, d))
            }
            (Prop::Own(s, l), Prop::Own(t, m)) if s == t && l == m => Ok(()),
            _ => Err(self.fail(Reason::WrongProposition)),
        };
        self.leave();
        r
    }

    fn same_expr(&mut self, expected: &Expr, given: &Expr) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = match (expected, given) {
            (Expr::Int(a), Expr::Int(b)) if a == b => Ok(()),
            (Expr::Bool(a), Expr::Bool(b)) if a == b => Ok(()),
            (Expr::Var(a), Expr::Var(b)) if a == b => Ok(()),
            (Expr::Neg(a), Expr::Neg(c)) | (Expr::Not(a), Expr::Not(c)) => self.same_expr(a, c),
            (Expr::Add(a, b), Expr::Add(c, d))
            | (Expr::Sub(a, b), Expr::Sub(c, d))
            | (Expr::Mul(a, b), Expr::Mul(c, d))
            | (Expr::And(a, b), Expr::And(c, d))
            | (Expr::Or(a, b), Expr::Or(c, d)) => {
                self.same_expr(a, c).and_then(|_| self.same_expr(b, d))
            }
            _ => Err(self.fail(Reason::WrongProposition)),
        };
        self.leave();
        r
    }

    fn lin(&mut self, e: &Expr) -> Result<Lin, ArithError> {
        let mut budget = Budget {
            work: &mut self.work,
            max: self.max_work,
        };
        let is_int = |l: Level| matches!(self.ctx.get(l as usize), Some(CtxItem::Var(Type::Int)));
        arith::normalize(e, &mut budget, &is_int)
    }

    fn lin_value(&mut self, e: &Expr) -> Result<Option<Lin>, Outcome> {
        match self.lin(e) {
            Ok(l) => Ok(Some(l)),
            Err(ArithError::NotLinear) | Err(ArithError::IllTyped) => Ok(None),
            Err(e) => Err(self.arith(e)),
        }
    }

    /// The decidable equality of the kernel: two expressions are equal when
    /// they are syntactically equal, or when they are integers with the same
    /// linear form, or when they are closed booleans with the same value.
    fn same_value(&mut self, a: &Expr, b: &Expr) -> Result<bool, Outcome> {
        match self.same_expr(a, b) {
            Ok(()) => return Ok(true),
            Err(Outcome::Inconclusive(r)) => return Err(Outcome::Inconclusive(r)),
            Err(Outcome::Fail(_)) => {}
        }
        let ty = match self.expr_type(a) {
            Ok(t) => t,
            Err(Outcome::Inconclusive(r)) => return Err(Outcome::Inconclusive(r)),
            Err(Outcome::Fail(_)) => return Ok(false),
        };
        match ty {
            Type::Int => {
                let la = self.lin_value(a)?;
                let lb = self.lin_value(b)?;
                Ok(matches!((la, lb), (Some(x), Some(y)) if x == y))
            }
            Type::Bool => Ok(matches!((eval_bool(a), eval_bool(b)), (Some(x), Some(y)) if x == y)),
        }
    }

    /// The constraint `a <= b` (or `a < b`, as the values are integers):
    /// the form `a - b` (or `a + 1 - b`) is at most zero.
    fn constraint(&mut self, a: &Expr, b: &Expr, strict: bool) -> Result<Constraint, Outcome> {
        let mut form = self.lin(a).map_err(|e| self.arith(e))?;
        let bound = self.lin(b).map_err(|e| self.arith(e))?;
        form = Lin::difference(&form, &bound).map_err(|e| self.arith(e))?;
        if strict {
            let one = Lin::constant(1).map_err(|e| self.arith(e))?;
            let unit = Rat::from_i64(1, 1).ok_or(Outcome::Inconclusive(Reason::InternalError))?;
            form.add_scaled(unit, &one).map_err(|e| self.arith(e))?;
        }
        Ok(Constraint {
            form,
            equality: false,
        })
    }

    fn hypothesis_constraint(&mut self, p: &Prop) -> Result<Option<Constraint>, Outcome> {
        match p {
            Prop::Le(a, b) => self.constraint(a, b, false).map(Some),
            Prop::Lt(a, b) => self.constraint(a, b, true).map(Some),
            Prop::Eq(a, b) => {
                if self.expr_type(a)? != Type::Int {
                    return Ok(None);
                }
                let mut c = self.constraint(a, b, false)?;
                c.equality = true;
                Ok(Some(c))
            }
            _ => Ok(None),
        }
    }

    /// Checks that a certificate of multipliers establishes a constraint
    /// from the hypotheses of the context.
    fn certify(&mut self, weights: &[Weight], goal: &Constraint) -> Res {
        let mut combination = Combination::new();
        for w in weights {
            self.charge(1)?;
            let Some(p) = self.hypothesis(w.hyp) else {
                return Err(self.fail(Reason::InvalidCertificate));
            };
            self.touch_prop(&p)?;
            let Some(lambda) = Rat::from_i64(w.num, w.den) else {
                return Err(self.fail(Reason::InvalidCertificate));
            };
            let Some(c) = self.hypothesis_constraint(&p)? else {
                return Err(self.fail(Reason::InvalidCertificate));
            };
            if !c.equality && lambda.is_negative() {
                return Err(self.fail(Reason::InvalidCertificate));
            }
            combination.add(lambda, &c).map_err(|e| self.arith(e))?;
        }
        if combination.establishes(goal) {
            Ok(())
        } else {
            Err(self.fail(Reason::InvalidCertificate))
        }
    }

    fn subst_prop(
        &mut self,
        p: &Prop,
        hole: Level,
        with: &Expr,
        with_size: u64,
    ) -> Result<Prop, Outcome> {
        self.enter()?;
        self.charge(1)?;
        let r = match p {
            Prop::True => Ok(Prop::True),
            Prop::False => Ok(Prop::False),
            Prop::Own(s, l) => Ok(Prop::Own(*s, *l)),
            Prop::Eq(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Prop::Eq(Box::new(a), Box::new(b)))
            }
            Prop::Le(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Prop::Le(Box::new(a), Box::new(b)))
            }
            Prop::Lt(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Prop::Lt(Box::new(a), Box::new(b)))
            }
            Prop::And(a, b) => {
                let a = self.subst_prop(a, hole, with, with_size)?;
                let b = self.subst_prop(b, hole, with, with_size)?;
                Ok(Prop::And(Box::new(a), Box::new(b)))
            }
            Prop::Implies(a, b) => {
                let a = self.subst_prop(a, hole, with, with_size)?;
                let b = self.subst_prop(b, hole, with, with_size)?;
                Ok(Prop::Implies(Box::new(a), Box::new(b)))
            }
        };
        self.leave();
        r
    }

    fn subst_expr(
        &mut self,
        e: &Expr,
        hole: Level,
        with: &Expr,
        with_size: u64,
    ) -> Result<Expr, Outcome> {
        self.enter()?;
        self.charge(1)?;
        let r = match e {
            Expr::Var(l) if *l == hole => {
                self.charge(with_size)?;
                Ok(with.clone())
            }
            Expr::Int(k) => Ok(Expr::Int(*k)),
            Expr::Bool(b) => Ok(Expr::Bool(*b)),
            Expr::Var(l) => Ok(Expr::Var(*l)),
            Expr::Neg(a) => Ok(Expr::Neg(Box::new(
                self.subst_expr(a, hole, with, with_size)?,
            ))),
            Expr::Not(a) => Ok(Expr::Not(Box::new(
                self.subst_expr(a, hole, with, with_size)?,
            ))),
            Expr::Add(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Expr::Add(Box::new(a), Box::new(b)))
            }
            Expr::Sub(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Expr::Sub(Box::new(a), Box::new(b)))
            }
            Expr::Mul(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Expr::Mul(Box::new(a), Box::new(b)))
            }
            Expr::And(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Expr::And(Box::new(a), Box::new(b)))
            }
            Expr::Or(a, b) => {
                let a = self.subst_expr(a, hole, with, with_size)?;
                let b = self.subst_expr(b, hole, with, with_size)?;
                Ok(Expr::Or(Box::new(a), Box::new(b)))
            }
        };
        self.leave();
        r
    }

    /// Checks that the proof term proves the expected proposition in the
    /// current context. This is the only function whose success is a PASS.
    pub fn check_term(&mut self, t: &'a Term, expected: &Prop) -> Res {
        self.enter()?;
        self.charge(1)?;
        let r = self.check_node(t, expected);
        self.leave();
        r
    }

    fn check_node(&mut self, t: &'a Term, expected: &Prop) -> Res {
        match t {
            Term::Hole(id) => {
                self.hole = Some(*id);
                Err(self.fail(Reason::Hole))
            }
            Term::Hyp(l) => {
                let Some(p) = self.hypothesis(*l) else {
                    return Err(self.fail(Reason::IllFormedTerm));
                };
                self.touch_prop(&p)?;
                self.same_prop(expected, &p)
            }
            Term::Axiom(id) => {
                let Some(ax) = crate::axioms::find(self.registry, *id) else {
                    return Err(self.fail(Reason::UnknownAxiom));
                };
                if !ax.is_closed() {
                    return Err(self.inconclusive(Reason::InternalError));
                }
                self.same_prop(expected, &ax.statement)?;
                if !self.axioms_used.contains(id) {
                    self.axioms_used.push(*id);
                }
                Ok(())
            }
            Term::TrueI => self.same_prop(expected, &Prop::True),
            Term::ImplyI { hyp, body } => match expected {
                Prop::Implies(h, conc) => {
                    self.wf_prop(hyp)?;
                    self.same_prop(h, hyp)?;
                    self.ctx.push(CtxItem::Hyp(Cow::Borrowed(&**hyp)));
                    let r = self.child(0, |s| s.check_term(body.as_ref(), conc));
                    self.ctx.pop();
                    r
                }
                _ => Err(self.fail(Reason::WrongProposition)),
            },
            Term::ImplyE { prem, left, right } => {
                self.wf_prop(prem)?;
                self.touch_prop(expected)?;
                let target = Prop::Implies(prem.clone(), Box::new(expected.clone()));
                self.child(0, |s| s.check_term(left.as_ref(), &target))?;
                self.child(1, |s| s.check_term(right.as_ref(), prem.as_ref()))
            }
            Term::AndI { left, right } => match expected {
                Prop::And(p, q) => {
                    self.child(0, |s| s.check_term(left.as_ref(), p.as_ref()))?;
                    self.child(1, |s| s.check_term(right.as_ref(), q.as_ref()))
                }
                _ => Err(self.fail(Reason::WrongProposition)),
            },
            Term::AndE {
                left,
                right,
                take_left,
                conj,
            } => {
                self.wf_prop(left)?;
                self.wf_prop(right)?;
                let target = Prop::And(left.clone(), right.clone());
                self.child(0, |s| s.check_term(conj.as_ref(), &target))?;
                let side = if *take_left { left } else { right };
                self.same_prop(expected, side.as_ref())
            }
            Term::EqI { lhs } => match expected {
                Prop::Eq(a, b) => {
                    let ty = self.expr_type(a)?;
                    if self.expr_type(lhs)? != ty {
                        return Err(self.fail(Reason::IllFormedTerm));
                    }
                    if self.same_value(a, lhs)? && self.same_value(b, lhs)? {
                        Ok(())
                    } else {
                        Err(self.fail(Reason::WrongProposition))
                    }
                }
                _ => Err(self.fail(Reason::WrongProposition)),
            },
            Term::Rewrite {
                hole_type,
                motive,
                lhs,
                rhs,
                eq,
                body,
            } => {
                let hole = self.ctx.len() as Level;
                self.ctx.push(CtxItem::Var(*hole_type));
                let wf = self.wf_prop(motive);
                self.ctx.pop();
                wf?;
                if self.expr_type(lhs)? != *hole_type || self.expr_type(rhs)? != *hole_type {
                    return Err(self.fail(Reason::IllFormedTerm));
                }
                let target = Prop::Eq(lhs.clone(), rhs.clone());
                self.child(1, |s| s.check_term(eq.as_ref(), &target))?;
                let with_rhs = self.size_of(rhs)?;
                let with_lhs = self.size_of(lhs)?;
                let p_rhs = self.subst_prop(motive, hole, rhs.as_ref(), with_rhs)?;
                let p_lhs = self.subst_prop(motive, hole, lhs.as_ref(), with_lhs)?;
                self.child(2, |s| s.check_term(body.as_ref(), &p_rhs))?;
                self.same_prop(expected, &p_lhs)
            }
            Term::BoolCase {
                scrutinee,
                then_branch,
                else_branch,
            } => {
                if self.expr_type(scrutinee)? != Type::Bool {
                    return Err(self.fail(Reason::IllFormedTerm));
                }
                self.touch_expr(scrutinee)?;
                self.touch_prop(expected)?;
                let then_hyp = Prop::Eq(scrutinee.clone(), Box::new(Expr::Bool(true)));
                self.ctx.push(CtxItem::Hyp(Cow::Owned(then_hyp)));
                let r = self.child(0, |s| s.check_term(then_branch.as_ref(), expected));
                self.ctx.pop();
                r?;
                let else_hyp = Prop::Eq(scrutinee.clone(), Box::new(Expr::Bool(false)));
                self.ctx.push(CtxItem::Hyp(Cow::Owned(else_hyp)));
                let r = self.child(1, |s| s.check_term(else_branch.as_ref(), expected));
                self.ctx.pop();
                r
            }
            Term::ArithLe { weights } => {
                let goal = self.goal_constraint(expected, Goal::Le)?;
                self.certify(weights, &goal)
            }
            Term::ArithEq { upper, lower } => {
                let up = self.goal_constraint(expected, Goal::EqUpper)?;
                let lo = self.goal_constraint(expected, Goal::EqLower)?;
                self.certify(upper, &up)?;
                self.certify(lower, &lo)
            }
            Term::OwnStep {
                rule,
                place,
                premise,
            } => {
                if !matches!(self.ctx.get(*place as usize), Some(CtxItem::Place)) {
                    return Err(self.fail(Reason::IllFormedTerm));
                }
                let pre = Prop::Own(rule.pre_state(), *place);
                let post = Prop::Own(rule.post_state(), *place);
                self.child(0, |s| s.check_term(premise.as_ref(), &pre))?;
                self.same_prop(expected, &post)
            }
        }
    }

    fn goal_constraint(&mut self, expected: &Prop, which: Goal) -> Result<Constraint, Outcome> {
        match (which, expected) {
            (Goal::Le, Prop::Le(a, b)) => self.constraint(a, b, false),
            (Goal::Le, Prop::Lt(a, b)) => self.constraint(a, b, true),
            (Goal::EqUpper, Prop::Eq(a, b)) => {
                if self.expr_type(a)? != Type::Int {
                    return Err(self.fail(Reason::WrongProposition));
                }
                self.constraint(a, b, false)
            }
            (Goal::EqLower, Prop::Eq(a, b)) => {
                if self.expr_type(a)? != Type::Int {
                    return Err(self.fail(Reason::WrongProposition));
                }
                self.constraint(b, a, false)
            }
            _ => Err(self.fail(Reason::WrongProposition)),
        }
    }

    fn size_of(&mut self, e: &Expr) -> Result<u64, Outcome> {
        let n = size_expr(e, 0)?;
        self.charge(n)?;
        Ok(n)
    }

    fn child<R>(
        &mut self,
        rank: u32,
        f: impl FnOnce(&mut Self) -> Result<R, Outcome>,
    ) -> Result<R, Outcome> {
        self.path.push(rank);
        let r = f(self);
        self.path.pop();
        r
    }
}

enum Goal {
    Le,
    EqUpper,
    EqLower,
}

fn size_expr(e: &Expr, n: u64) -> Result<u64, Outcome> {
    let n = n
        .checked_add(1)
        .ok_or(Outcome::Inconclusive(Reason::WorkLimitReached))?;
    match e {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) => Ok(n),
        Expr::Neg(a) | Expr::Not(a) => size_expr(a, n),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::And(a, b) | Expr::Or(a, b) => {
            let n = size_expr(a, n)?;
            size_expr(b, n)
        }
    }
}

fn eval_bool(e: &Expr) -> Option<bool> {
    match e {
        Expr::Bool(b) => Some(*b),
        Expr::Not(a) => eval_bool(a).map(|x| !x),
        Expr::And(a, b) => Some(eval_bool(a)? && eval_bool(b)?),
        Expr::Or(a, b) => Some(eval_bool(a)? || eval_bool(b)?),
        _ => None,
    }
}

/// The budget that the normalization of an expression charges.
struct Budget<'w> {
    work: &'w mut u64,
    max: u64,
}

impl WorkBudget for Budget<'_> {
    fn charge(&mut self, n: u64) -> Result<(), Limit> {
        let Some(w) = self.work.checked_add(n) else {
            return Err(Limit);
        };
        if w > self.max {
            return Err(Limit);
        }
        *self.work = w;
        Ok(())
    }
}

/// The digests of the inputs of a check for a registry.
pub fn digests(registry: &'static [Axiom], goal: &Prop, context: &Context) -> InputDigest {
    let goal_d = sha256(&decode::prop_bytes(goal));
    let context_d = sha256(&decode::context_bytes(context));
    let registry_d = crate::axioms::registry_digest(registry);
    let mut k = Vec::new();
    k.extend_from_slice(b"AZKEY1");
    k.extend_from_slice(&(crate::KERNEL_VERSION.len() as u64).to_le_bytes());
    k.extend_from_slice(crate::KERNEL_VERSION.as_bytes());
    k.extend_from_slice(&decode::FORMAT_VERSION.to_le_bytes());
    k.extend_from_slice(&registry_d);
    k.extend_from_slice(&context_d);
    k.extend_from_slice(&goal_d);
    InputDigest {
        goal: goal_d,
        context: context_d,
        registry: registry_d,
        key: sha256(&k),
    }
}

/// The outcome of bytes that are not a proof term.
pub fn decode_outcome(e: DecodeError) -> Outcome {
    match e {
        DecodeError::Malformed(_) => Outcome::Fail(Reason::MalformedArtifact),
        DecodeError::Truncated(_) => Outcome::Fail(Reason::TruncatedArtifact),
        DecodeError::UnsupportedVersion(_) => {
            Outcome::Inconclusive(Reason::UnsupportedFormatVersion)
        }
        DecodeError::DepthLimit => Outcome::Inconclusive(Reason::DepthLimitReached),
        DecodeError::TooLarge => Outcome::Inconclusive(Reason::InputSizeLimit),
    }
}

/// The outcome of a failure of well-formedness of an input, with the reason
/// of the input. A limit reached stays an inconclusive outcome.
pub fn setup_outcome(o: Outcome, ill_formed: Reason) -> Outcome {
    match o {
        Outcome::Fail(Reason::IllFormedTerm) => Outcome::Fail(ill_formed),
        other => other,
    }
}

fn outcome_parts(o: &Outcome) -> (Verdict, Reason) {
    match o {
        Outcome::Fail(r) => (Verdict::Fail, *r),
        Outcome::Inconclusive(r) => (Verdict::Inconclusive, *r),
    }
}

/// Builds the report of a check from its result. This is the only place
/// where the verdict PASS is produced: a check passes when, and only when,
/// the checker returned `Ok` for the whole proof term.
pub fn finish(
    result: Res,
    registry: &'static [Axiom],
    registry_digest: Digest,
    inputs: Option<InputDigest>,
    checker: &Checker<'_>,
) -> Report {
    let (verdict, reason) = match result {
        Ok(()) => (Verdict::Pass, Reason::CompleteProof),
        Err(o) => outcome_parts(&o),
    };
    Report {
        verdict,
        reason,
        registry,
        registry_digest,
        axioms_used: checker.axioms_used().to_vec(),
        inputs,
        work_used: checker.work_used(),
        depth_used: checker.depth_used(),
        hole: checker.hole(),
        path: checker.fail_path().to_vec(),
    }
}
