//! The synthesis (item 6 of the brief): a producer of certificates that
//! stays outside the kernel.
//!
//! For each goal the strategies are tried in order: the theorems of a
//! corpus (the `Full` edition), the goal that is a hypothesis, the
//! propositional rules (`AndI`, `ImplyI`, `TrueI`, modus ponens), the
//! decidable equality and the certificates of linear arithmetic (a search
//! of at most [`MAX_HYPOTHESES`] hypotheses with multipliers from 1 to
//! [`MAX_MULTIPLIER`]). Every candidate is given to
//! [`azro_verify_kernel::Kernel::check`] with the goal, its context and the
//! candidate itself; PASS and only PASS becomes evidence. The end of the
//! strategies gives UNKNOWN, and the end of the budget of steps gives
//! UNKNOWN as well: a budget never produces a PASS.
//!
//! A VIOLATION needs [`Prover::refute`]: a certificate, checked by the
//! kernel, that the negation of the goal holds in the context of the path.
//! Whether the path is reachable is a separate question, answered by a
//! concrete witness ([`witness`]), never by the kernel.

use crate::sha256::sha256;
use std::collections::HashMap;

use azro_ir::Type as IrType;
use azro_verify_kernel::{
    Context, Decl, Expr, KERNEL_VERSION, Kernel, Level, Prop, Reason, Term, Type, Verdict, Weight,
    hex,
};

use crate::corpus::{Corpus, Theorem};
use crate::vocabulary::{Evidence, Limit};

/// The largest number of hypotheses of a certificate of linear arithmetic.
pub const MAX_HYPOTHESES: usize = 5;
/// The largest multiplier of a certificate of linear arithmetic.
pub const MAX_MULTIPLIER: i64 = 4;
/// The largest depth of the recursion of the propositional strategies.
const MAX_DEPTH: u32 = 4;

/// A certificate that the kernel accepted, with the goal and the context of
/// its check and the evidence that ties the PASS to them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proof {
    /// The proof term.
    pub term: Term,
    /// The proposition the term proves.
    pub goal: Prop,
    /// The context of the check.
    pub context: Context,
    /// The evidence of the PASS.
    pub evidence: Evidence,
}

/// The producer of certificates: untrusted, outside the kernel. It owns the
/// budget of steps and the optional corpus.
pub struct Prover<'a> {
    kernel: Kernel,
    steps: u64,
    nonlinear: bool,
    corpus: Option<&'a Corpus>,
}

impl<'a> Prover<'a> {
    /// A prover with a budget of steps and, for the `Full` edition, the
    /// validated entries of a corpus. A budget of zero steps proves
    /// nothing.
    pub fn new(steps: u64, corpus: Option<&'a Corpus>) -> Self {
        Prover {
            kernel: Kernel::new(),
            steps,
            nonlinear: false,
            corpus,
        }
    }

    /// The steps that remain.
    pub fn steps_left(&self) -> u64 {
        self.steps
    }

    /// The kernel that checks every candidate.
    pub fn kernel(&self) -> &Kernel {
        &self.kernel
    }

    /// The only way a candidate becomes evidence: the kernel checks it
    /// against the exact goal in the exact context. `None` when the kernel
    /// does not return PASS, or when no step remains.
    pub fn accept(
        &mut self,
        goal: &Prop,
        ctx: &Context,
        term: &Term,
        via: &str,
    ) -> Option<Evidence> {
        if self.steps == 0 {
            return None;
        }
        self.steps -= 1;
        let report = self
            .kernel
            .check(goal, ctx, azro_verify_kernel::Evidence::Term(term));
        if report.reason == Reason::UnsupportedConstruct {
            self.nonlinear = true;
        }
        if report.verdict != Verdict::Pass {
            return None;
        }
        let bytes = Kernel::encode(term);
        let inputs = self.kernel.input_digests(goal, ctx).ok()?;
        Some(Evidence::Certificate {
            kernel: KERNEL_VERSION.to_owned(),
            digest: hex(&sha256(&bytes)),
            goal: hex(&inputs.goal),
            context: hex(&inputs.context),
            key: hex(&inputs.key),
            via: via.to_owned(),
        })
    }

    /// Tries every strategy for the goal in the context.
    pub fn prove(&mut self, goal: &Prop, ctx: &Context) -> Result<Proof, Limit> {
        self.nonlinear = false;
        self.prove_at(goal, ctx, 0)
    }

    /// The limit that ends the strategies.
    fn limit(&self) -> Limit {
        if self.steps == 0 {
            Limit::Budget("steps of the synthesis".to_owned())
        } else if self.nonlinear {
            Limit::Nonlinear
        } else {
            Limit::NoCertificate
        }
    }

    fn proof(&mut self, goal: &Prop, ctx: &Context, term: Term, via: &str) -> Option<Proof> {
        let evidence = self.accept(goal, ctx, &term, via)?;
        Some(Proof {
            term,
            goal: goal.clone(),
            context: ctx.clone(),
            evidence,
        })
    }

    fn prove_at(&mut self, goal: &Prop, ctx: &Context, depth: u32) -> Result<Proof, Limit> {
        if self.steps == 0 {
            return Err(Limit::Budget("steps of the synthesis".to_owned()));
        }
        if depth > MAX_DEPTH {
            return Err(Limit::Budget(
                "depth of the propositional strategies".to_owned(),
            ));
        }
        if let Some(proof) = self.use_corpus(goal, ctx, depth) {
            return Ok(proof);
        }
        for (l, decl) in ctx.decls.iter().enumerate() {
            if let Decl::Hyp(p) = decl
                && p == goal
                && let Some(proof) = self.proof(goal, ctx, Term::Hyp(l as Level), "hypothesis")
            {
                return Ok(proof);
            }
        }
        match goal {
            Prop::True => {
                if let Some(proof) = self.proof(goal, ctx, Term::TrueI, "trueI") {
                    return Ok(proof);
                }
            }
            Prop::And(p, q) => {
                if let (Ok(left), Ok(right)) = (
                    self.prove_at(p, ctx, depth + 1),
                    self.prove_at(q, ctx, depth + 1),
                ) {
                    let term = Term::AndI {
                        left: Box::new(left.term),
                        right: Box::new(right.term),
                    };
                    if let Some(proof) = self.proof(goal, ctx, term, "andI") {
                        return Ok(proof);
                    }
                }
            }
            Prop::Implies(p, q) => {
                let mut inner = ctx.clone();
                inner.hyp((**p).clone());
                if let Ok(body) = self.prove_at(q, &inner, depth + 1) {
                    let term = Term::ImplyI {
                        hyp: p.clone(),
                        body: Box::new(body.term),
                    };
                    if let Some(proof) = self.proof(goal, &inner, term, "implyI") {
                        return Ok(proof);
                    }
                }
            }
            Prop::Eq(a, b) => {
                let term = Term::EqI { lhs: a.clone() };
                if let Some(proof) = self.proof(goal, ctx, term, "eqI") {
                    return Ok(proof);
                }
                if let (Some(upper), Some(lower)) =
                    (self.arith(ctx, a, b, false), self.arith(ctx, b, a, false))
                {
                    let term = Term::ArithEq { upper, lower };
                    if let Some(proof) = self.proof(goal, ctx, term, "arithEq") {
                        return Ok(proof);
                    }
                }
            }
            Prop::Le(a, b) => {
                if let Some(weights) = self.arith(ctx, a, b, false) {
                    let term = Term::ArithLe { weights };
                    if let Some(proof) = self.proof(goal, ctx, term, "arithLe") {
                        return Ok(proof);
                    }
                }
            }
            Prop::Lt(a, b) => {
                if let Some(weights) = self.arith(ctx, a, b, true) {
                    let term = Term::ArithLe { weights };
                    if let Some(proof) = self.proof(goal, ctx, term, "arithLe") {
                        return Ok(proof);
                    }
                }
            }
            Prop::False | Prop::Own(_, _) => {}
        }
        for (l, decl) in ctx.decls.iter().enumerate() {
            if let Decl::Hyp(Prop::Implies(p, q)) = decl
                && q.as_ref() == goal
                && let Ok(right) = self.prove_at(p, ctx, depth + 1)
                && let Some(proof) = self.proof(
                    goal,
                    ctx,
                    Term::ImplyE {
                        prem: p.clone(),
                        left: Box::new(Term::Hyp(l as Level)),
                        right: Box::new(right.term),
                    },
                    "modus ponens",
                )
            {
                return Ok(proof);
            }
        }
        Err(self.limit())
    }

    /// The multipliers of a certificate that `a <= b` (or `a < b`) follows
    /// from the arithmetic hypotheses of the context, or `None`.
    fn arith(&mut self, ctx: &Context, a: &Expr, b: &Expr, strict: bool) -> Option<Vec<Weight>> {
        let Some(goal) = difference(a, b, strict) else {
            if is_int(a, ctx) == Some(true) && is_int(b, ctx) == Some(true) {
                self.nonlinear = true;
            }
            return None;
        };
        let mut hyps = Vec::new();
        for (l, decl) in ctx.decls.iter().enumerate() {
            let level = l as Level;
            match decl {
                Decl::Hyp(Prop::Le(x, y)) => {
                    if let Some(form) = difference(x, y, false) {
                        hyps.push((level, form));
                    }
                }
                Decl::Hyp(Prop::Lt(x, y)) => {
                    if let Some(form) = difference(x, y, true) {
                        hyps.push((level, form));
                    }
                }
                Decl::Hyp(Prop::Eq(x, y)) => {
                    // An equality gives its two inequalities.
                    if let (Some(up), Some(down)) =
                        (difference(x, y, false), difference(y, x, false))
                    {
                        hyps.push((level, up));
                        hyps.push((level, down));
                    }
                }
                _ => {}
            }
        }
        let mut search = Search {
            steps: &mut self.steps,
            hyps: &hyps,
            goal: &goal,
        };
        search.run()
    }

    /// Proves the negation of the goal on the path: every conjunct of one
    /// alternative is proven in the context of the path extended with the
    /// conjuncts proven before it. Without a reachable path this is not a
    /// violation: the caller establishes the reachability with a witness.
    pub fn refute(&mut self, goal: &Prop, ctx: &Context) -> Result<Vec<Proof>, Limit> {
        let alternatives = negation(goal, ctx);
        if alternatives.is_empty() {
            return Err(Limit::NoCertificate);
        }
        let mut last = Limit::NoCertificate;
        for alternative in alternatives {
            let mut extended = ctx.clone();
            let mut proofs = Vec::new();
            let mut failed = None;
            for conjunct in alternative {
                match self.prove(&conjunct, &extended) {
                    Ok(proof) => {
                        extended.hyp(conjunct);
                        proofs.push(proof);
                    }
                    Err(limit) => {
                        failed = Some(limit);
                        break;
                    }
                }
            }
            match failed {
                None => return Ok(proofs),
                Some(limit) => last = worse(last, limit),
            }
        }
        Err(last)
    }

    /// Offers the theorems of the corpus to the goal before the synthesis.
    /// A theorem is used when the goal is its statement for a mapping of its
    /// variables to variables of the context, and each of its hypotheses is
    /// proven first; the proof term of the theorem is then checked again by
    /// the kernel in the context extended with those hypotheses. A theorem
    /// that does not apply is a miss: the synthesis follows.
    fn use_corpus(&mut self, goal: &Prop, ctx: &Context, depth: u32) -> Option<Proof> {
        let corpus = self.corpus?;
        let int_vars: Vec<Level> = ctx
            .decls
            .iter()
            .enumerate()
            .filter_map(|(l, d)| matches!(d, Decl::Var(Type::Int)).then_some(l as Level))
            .collect();
        if int_vars.is_empty() {
            return None;
        }
        for theorem in &corpus.theorems {
            let vars = theorem.vars as usize;
            if vars == 0 || vars > 3 {
                continue;
            }
            let mut mapping = vec![0; vars];
            if let Some(proof) =
                self.map_theorem(theorem, goal, ctx, &int_vars, &mut mapping, 0, depth)
            {
                return Some(proof);
            }
            if self.steps == 0 {
                return None;
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn map_theorem(
        &mut self,
        theorem: &Theorem,
        goal: &Prop,
        ctx: &Context,
        int_vars: &[Level],
        mapping: &mut [Level],
        position: usize,
        _depth: u32,
    ) -> Option<Proof> {
        if position == mapping.len() {
            let statement = subst_vars(&theorem.statement, mapping);
            if statement != *goal {
                return None;
            }
            let hyps: Vec<Prop> = theorem
                .hyps
                .iter()
                .map(|h| subst_vars(h, mapping))
                .collect();
            let mut extended = ctx.clone();
            let base = extended.len() as Level;
            for hyp in &hyps {
                // A hypothesis of the theorem must be a hypothesis of the context,
                // one already added for this mapping, or a reflexivity: the
                // budget is not spent on the hypotheses of a mapping that
                // does not apply.
                let given = extended
                    .decls
                    .iter()
                    .any(|d| matches!(d, Decl::Hyp(p) if p == hyp));
                let reflexive = matches!(hyp, Prop::Eq(a, b) | Prop::Le(a, b) if a == b);
                if !given && !reflexive {
                    return None;
                }
                extended.hyp(hyp.clone());
            }
            let term = remap_term(&theorem.term, mapping, theorem.vars, base);
            let via = format!("corpus theorem {}", theorem.name);
            return self.proof(goal, &extended, term, &via);
        }
        for &v in int_vars {
            mapping[position] = v;
            if let Some(proof) =
                self.map_theorem(theorem, goal, ctx, int_vars, mapping, position + 1, _depth)
            {
                return Some(proof);
            }
            if self.steps == 0 {
                return None;
            }
        }
        None
    }
}

/// The more informative of two limits: the budget first.
fn worse(a: Limit, b: Limit) -> Limit {
    match (a, b) {
        (budget @ Limit::Budget(_), _) => budget,
        (_, budget @ Limit::Budget(_)) => budget,
        (_, other) => other,
    }
}

/// A linear form: a coefficient per variable and a constant.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Lin {
    terms: Vec<(Level, i128)>,
    konst: i128,
}

impl Lin {
    /// Adds a form multiplied by a scale; `None` when a value leaves the
    /// range of `i128`.
    fn add(&mut self, scale: i128, other: &Lin) -> Option<()> {
        for (l, c) in &other.terms {
            let c = c.checked_mul(scale)?;
            match self.terms.binary_search_by_key(l, |(lv, _)| *lv) {
                Ok(i) => {
                    let sum = self.terms[i].1.checked_add(c)?;
                    if sum == 0 {
                        self.terms.remove(i);
                    } else {
                        self.terms[i].1 = sum;
                    }
                }
                Err(i) => self.terms.insert(i, (*l, c)),
            }
        }
        self.konst = self.konst.checked_add(other.konst.checked_mul(scale)?)?;
        Some(())
    }

    fn scaled(mut self, scale: i128) -> Option<Lin> {
        for (_, c) in &mut self.terms {
            *c = c.checked_mul(scale)?;
        }
        self.konst = self.konst.checked_mul(scale)?;
        Some(self)
    }
}

/// Normalizes an integer expression into a linear form; `None` when the
/// expression is not linear or is a boolean.
fn normalize(e: &Expr) -> Option<Lin> {
    match e {
        Expr::Int(k) => Some(Lin {
            terms: Vec::new(),
            konst: i128::from(*k),
        }),
        Expr::Var(l) => Some(Lin {
            terms: vec![(*l, 1)],
            konst: 0,
        }),
        Expr::Neg(a) => normalize(a)?.scaled(-1),
        Expr::Add(a, b) => {
            let mut r = normalize(a)?;
            r.add(1, &normalize(b)?)?;
            Some(r)
        }
        Expr::Sub(a, b) => {
            let mut r = normalize(a)?;
            r.add(-1, &normalize(b)?)?;
            Some(r)
        }
        Expr::Mul(a, b) => {
            let (x, y) = (normalize(a)?, normalize(b)?);
            if x.terms.is_empty() {
                y.scaled(x.konst)
            } else if y.terms.is_empty() {
                x.scaled(y.konst)
            } else {
                None
            }
        }
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_, _) | Expr::Or(_, _) => None,
    }
}

/// The form `a - b <= 0`, or `a + 1 - b <= 0` when strict.
fn difference(a: &Expr, b: &Expr, strict: bool) -> Option<Lin> {
    let mut form = normalize(a)?;
    form.add(-1, &normalize(b)?)?;
    if strict {
        form.konst = form.konst.checked_add(1)?;
    }
    Some(form)
}

/// The search of a certificate: at most [`MAX_HYPOTHESES`] hypotheses with
/// multipliers from 1 to [`MAX_MULTIPLIER`], within the budget of steps.
struct Search<'a> {
    steps: &'a mut u64,
    hyps: &'a [(Level, Lin)],
    goal: &'a Lin,
}

impl Search<'_> {
    fn run(&mut self) -> Option<Vec<Weight>> {
        let mut chosen = Vec::new();
        let mut acc = Lin::default();
        self.dfs(0, &mut chosen, &mut acc)
    }

    fn dfs(
        &mut self,
        start: usize,
        chosen: &mut Vec<(Level, i64)>,
        acc: &mut Lin,
    ) -> Option<Vec<Weight>> {
        if acc.terms == self.goal.terms && acc.konst >= self.goal.konst {
            return Some(
                chosen
                    .iter()
                    .map(|(l, w)| Weight {
                        hyp: *l,
                        num: *w,
                        den: 1,
                    })
                    .collect(),
            );
        }
        if chosen.len() == MAX_HYPOTHESES {
            return None;
        }
        for i in start..self.hyps.len() {
            for w in 1..=MAX_MULTIPLIER {
                if *self.steps == 0 {
                    return None;
                }
                *self.steps -= 1;
                let saved = acc.clone();
                if acc.add(i128::from(w), &self.hyps[i].1).is_none() {
                    *acc = saved;
                    continue;
                }
                chosen.push((self.hyps[i].0, w));
                if let Some(found) = self.dfs(i + 1, chosen, acc) {
                    return Some(found);
                }
                chosen.pop();
                *acc = saved;
            }
        }
        None
    }
}

/// The alternatives of the negation of a proposition: each alternative is a
/// list of conjuncts. An empty list means that the negation has no
/// certificate in the proposition language of the kernel.
fn negation(goal: &Prop, ctx: &Context) -> Vec<Vec<Prop>> {
    match goal {
        Prop::True | Prop::Own(_, _) => Vec::new(),
        Prop::False => vec![vec![Prop::True]],
        Prop::Le(a, b) => vec![vec![Prop::Lt(b.clone(), a.clone())]],
        Prop::Lt(a, b) => vec![vec![Prop::Le(b.clone(), a.clone())]],
        Prop::Eq(a, b) => match is_int(a, ctx) {
            Some(true) => vec![
                vec![Prop::Lt(a.clone(), b.clone())],
                vec![Prop::Lt(b.clone(), a.clone())],
            ],
            _ => Vec::new(),
        },
        Prop::And(p, q) => {
            let mut out = negation(p, ctx);
            out.extend(negation(q, ctx));
            out
        }
        Prop::Implies(p, q) => negation(q, ctx)
            .into_iter()
            .map(|alt| {
                let mut with_p = vec![(**p).clone()];
                with_p.extend(alt);
                with_p
            })
            .collect(),
    }
}

/// Whether an expression is an integer, when the context tells it.
fn is_int(e: &Expr, ctx: &Context) -> Option<bool> {
    match e {
        Expr::Int(_) | Expr::Neg(_) | Expr::Add(_, _) | Expr::Sub(_, _) | Expr::Mul(_, _) => {
            Some(true)
        }
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_, _) | Expr::Or(_, _) => Some(false),
        Expr::Var(l) => match ctx.decls.get(*l as usize)? {
            Decl::Var(Type::Int) => Some(true),
            Decl::Var(Type::Bool) => Some(false),
            Decl::Hyp(_) | Decl::Place => None,
        },
    }
}

/// Replaces the variables `0..mapping.len()` of a proposition.
fn subst_vars(p: &Prop, mapping: &[Level]) -> Prop {
    match p {
        Prop::True | Prop::False | Prop::Own(_, _) => p.clone(),
        Prop::Eq(a, b) => Prop::Eq(
            Box::new(subst_expr_vars(a, mapping)),
            Box::new(subst_expr_vars(b, mapping)),
        ),
        Prop::Le(a, b) => Prop::Le(
            Box::new(subst_expr_vars(a, mapping)),
            Box::new(subst_expr_vars(b, mapping)),
        ),
        Prop::Lt(a, b) => Prop::Lt(
            Box::new(subst_expr_vars(a, mapping)),
            Box::new(subst_expr_vars(b, mapping)),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(subst_vars(a, mapping)),
            Box::new(subst_vars(b, mapping)),
        ),
        Prop::Implies(a, b) => Prop::Implies(
            Box::new(subst_vars(a, mapping)),
            Box::new(subst_vars(b, mapping)),
        ),
    }
}

fn subst_expr_vars(e: &Expr, mapping: &[Level]) -> Expr {
    let rec = |e: &Expr| subst_expr_vars(e, mapping);
    match e {
        Expr::Var(l) if (*l as usize) < mapping.len() => Expr::Var(mapping[*l as usize]),
        Expr::Var(l) => Expr::Var(*l),
        Expr::Int(k) => Expr::Int(*k),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Neg(a) => Expr::Neg(Box::new(rec(a))),
        Expr::Not(a) => Expr::Not(Box::new(rec(a))),
        Expr::Add(a, b) => Expr::Add(Box::new(rec(a)), Box::new(rec(b))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(rec(a)), Box::new(rec(b))),
        Expr::Mul(a, b) => Expr::Mul(Box::new(rec(a)), Box::new(rec(b))),
        Expr::And(a, b) => Expr::And(Box::new(rec(a)), Box::new(rec(b))),
        Expr::Or(a, b) => Expr::Or(Box::new(rec(a)), Box::new(rec(b))),
    }
}

/// Moves the proof term of a theorem into the context of a goal: its
/// variables follow the mapping and its hypotheses are the declarations
/// added at `hyp_base`.
fn remap_term(t: &Term, mapping: &[Level], vars: u32, hyp_base: Level) -> Term {
    let var = |e: &Expr| subst_expr_vars(e, mapping);
    let level = |l: Level| {
        if l < vars {
            mapping.get(l as usize).copied().unwrap_or(l)
        } else {
            hyp_base + (l - vars)
        }
    };
    let weights = |ws: &[Weight]| -> Vec<Weight> {
        ws.iter()
            .map(|w| Weight {
                hyp: level(w.hyp),
                num: w.num,
                den: w.den,
            })
            .collect()
    };
    match t {
        Term::Hole(id) => Term::Hole(*id),
        Term::Hyp(l) => Term::Hyp(level(*l)),
        Term::Axiom(id) => Term::Axiom(*id),
        Term::TrueI => Term::TrueI,
        Term::ImplyI { hyp, body } => Term::ImplyI {
            hyp: Box::new(subst_vars(hyp, mapping)),
            body: Box::new(remap_term(body, mapping, vars, hyp_base)),
        },
        Term::ImplyE { prem, left, right } => Term::ImplyE {
            prem: Box::new(subst_vars(prem, mapping)),
            left: Box::new(remap_term(left, mapping, vars, hyp_base)),
            right: Box::new(remap_term(right, mapping, vars, hyp_base)),
        },
        Term::AndI { left, right } => Term::AndI {
            left: Box::new(remap_term(left, mapping, vars, hyp_base)),
            right: Box::new(remap_term(right, mapping, vars, hyp_base)),
        },
        Term::AndE {
            left,
            right,
            take_left,
            conj,
        } => Term::AndE {
            left: Box::new(subst_vars(left, mapping)),
            right: Box::new(subst_vars(right, mapping)),
            take_left: *take_left,
            conj: Box::new(remap_term(conj, mapping, vars, hyp_base)),
        },
        Term::EqI { lhs } => Term::EqI {
            lhs: Box::new(var(lhs)),
        },
        Term::Rewrite {
            hole_type,
            motive,
            lhs,
            rhs,
            eq,
            body,
        } => Term::Rewrite {
            hole_type: *hole_type,
            motive: Box::new(subst_vars(motive, mapping)),
            lhs: Box::new(var(lhs)),
            rhs: Box::new(var(rhs)),
            eq: Box::new(remap_term(eq, mapping, vars, hyp_base)),
            body: Box::new(remap_term(body, mapping, vars, hyp_base)),
        },
        Term::BoolCase {
            scrutinee,
            then_branch,
            else_branch,
        } => Term::BoolCase {
            scrutinee: Box::new(var(scrutinee)),
            then_branch: Box::new(remap_term(then_branch, mapping, vars, hyp_base)),
            else_branch: Box::new(remap_term(else_branch, mapping, vars, hyp_base)),
        },
        Term::ArithLe { weights: ws } => Term::ArithLe {
            weights: weights(ws),
        },
        Term::ArithEq { upper, lower } => Term::ArithEq {
            upper: weights(upper),
            lower: weights(lower),
        },
        Term::OwnStep {
            rule,
            place,
            premise,
        } => Term::OwnStep {
            rule: *rule,
            place: *place,
            premise: Box::new(remap_term(premise, mapping, vars, hyp_base)),
        },
    }
}

/// A concrete assignment of the parameters that satisfies every fact of a
/// path: the proof that the path is reachable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    /// The value of each parameter by index: the integer, the boolean, or
    /// `None` for a parameter of another type.
    pub values: Vec<WitnessValue>,
}

impl Witness {
    /// The path the witness reaches, as a message names it: `a representative
    /// path of the analysis (the parameter `x` (index 0) at the arbitrary
    /// value -8, chosen by the analysis to reach the path, not a value of
    /// the program)`. The search takes the first small assignment that
    /// satisfies every fact of the path: the number is its choice, which no
    /// run of the program produced, and the message says so. A parameter is
    /// named as the program writes it when the analysis knows which (`names`,
    /// by index) and always with its index; a function without a parameter
    /// has a path taken whatever the values of the program.
    pub fn representative_path(&self, names: &[String]) -> String {
        const REPRESENTATIVE_PATH: &str = "a representative path of the analysis";
        if self.values.is_empty() {
            return format!(
                "{REPRESENTATIVE_PATH} (without a parameter: whatever the values of the \
                 program, the path is taken)"
            );
        }
        let parameters: Vec<String> = self
            .values
            .iter()
            .enumerate()
            .map(|(index, value)| {
                let parameter = match names.get(index) {
                    Some(name) if !name.is_empty() => {
                        format!("the parameter `{name}` (index {index})")
                    }
                    _ => format!("the parameter of index {index}"),
                };
                match value {
                    WitnessValue::Other => format!("{parameter} at an arbitrary value"),
                    value => format!("{parameter} at the arbitrary value {value}"),
                }
            })
            .collect();
        let value = if self.values.len() == 1 {
            "a value"
        } else {
            "values"
        };
        format!(
            "{REPRESENTATIVE_PATH} ({}, chosen by the analysis to reach the path, not {value} of the program)",
            parameters.join(" and ")
        )
    }
}

/// The value of one parameter in a witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessValue {
    /// An integer.
    Int(i64),
    /// A boolean.
    Bool(bool),
    /// A parameter of a type outside the fragment.
    Other,
}

impl std::fmt::Display for WitnessValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WitnessValue::Int(v) => write!(f, "{v}"),
            WitnessValue::Bool(b) => write!(f, "{b}"),
            WitnessValue::Other => f.write_str("?"),
        }
    }
}

/// A value of the parameters: an integer or a boolean by level.
type Env = HashMap<Level, (Option<i128>, Option<bool>)>;

/// Searches a small concrete assignment of the parameters that satisfies
/// every fact; `None` when none is found within the small search (which is
/// not a proof that the path is unreachable). The candidates are the small
/// values -8 to 8 (-2 to 2 above two `int` parameters), then the bounds of
/// `int` and their neighbours (AZ-0207).
pub fn witness(facts: &[Prop], params: &[IrType]) -> Option<Witness> {
    let int_params: Vec<usize> = params
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (*t == IrType::Int).then_some(i))
        .collect();
    let bool_params: Vec<usize> = params
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (*t == IrType::Bool).then_some(i))
        .collect();
    if int_params.len() > 4 || bool_params.len() > 3 {
        return None;
    }
    // The small values first, so that a path a small assignment reaches
    // keeps its witness; then the bounds of `int` and their neighbours,
    // where the fault of a parameter no fact bounds sits (AZ-0207).
    let mut values: Vec<i64> = if int_params.len() <= 2 {
        (-8..=8).collect()
    } else {
        (-2..=2).collect()
    };
    values.extend([i64::MAX, i64::MIN, i64::MAX - 1, i64::MIN + 1]);
    let int_combos = values.len().pow(int_params.len() as u32);
    let bool_combos = 1usize << bool_params.len();
    for c in 0..int_combos * bool_combos {
        let (int_index, bool_index) = (c / bool_combos, c % bool_combos);
        let mut env: Env = HashMap::new();
        let mut rest = int_index;
        for &i in &int_params {
            let idx = rest % values.len();
            rest /= values.len();
            env.insert(i as Level, (Some(i128::from(values[idx])), None));
        }
        for (k, &i) in bool_params.iter().enumerate() {
            env.insert(i as Level, (None, Some((bool_index >> k) & 1 == 1)));
        }
        if facts.iter().all(|f| eval_prop(f, &env) == Some(true)) {
            let values = (0..params.len())
                .map(|i| match env.get(&(i as Level)) {
                    Some((Some(v), _)) => WitnessValue::Int(*v as i64),
                    Some((_, Some(b))) => WitnessValue::Bool(*b),
                    _ => WitnessValue::Other,
                })
                .collect();
            return Some(Witness { values });
        }
    }
    None
}

fn eval_prop(p: &Prop, env: &Env) -> Option<bool> {
    match p {
        Prop::True => Some(true),
        Prop::False => Some(false),
        Prop::Eq(a, b) => match (
            eval_expr(a, env),
            eval_bool(a, env),
            eval_expr(b, env),
            eval_bool(b, env),
        ) {
            (Some(x), _, Some(y), _) => Some(x == y),
            (_, Some(x), _, Some(y)) => Some(x == y),
            _ => None,
        },
        Prop::Le(a, b) => Some(eval_expr(a, env)? <= eval_expr(b, env)?),
        Prop::Lt(a, b) => Some(eval_expr(a, env)? < eval_expr(b, env)?),
        Prop::And(a, b) => Some(eval_prop(a, env)? && eval_prop(b, env)?),
        Prop::Implies(a, b) => Some(!eval_prop(a, env)? || eval_prop(b, env)?),
        Prop::Own(_, _) => None,
    }
}

fn eval_expr(e: &Expr, env: &Env) -> Option<i128> {
    match e {
        Expr::Int(k) => Some(i128::from(*k)),
        Expr::Var(l) => env.get(l)?.0,
        Expr::Neg(a) => Some(-eval_expr(a, env)?),
        Expr::Add(a, b) => Some(eval_expr(a, env)?.checked_add(eval_expr(b, env)?)?),
        Expr::Sub(a, b) => Some(eval_expr(a, env)?.checked_sub(eval_expr(b, env)?)?),
        Expr::Mul(a, b) => Some(eval_expr(a, env)?.checked_mul(eval_expr(b, env)?)?),
        Expr::Bool(_) | Expr::Not(_) | Expr::And(_, _) | Expr::Or(_, _) => None,
    }
}

fn eval_bool(e: &Expr, env: &Env) -> Option<bool> {
    match e {
        Expr::Bool(b) => Some(*b),
        Expr::Var(l) => env.get(l)?.1,
        Expr::Not(a) => Some(!eval_bool(a, env)?),
        Expr::And(a, b) => Some(eval_bool(a, env)? && eval_bool(b, env)?),
        Expr::Or(a, b) => Some(eval_bool(a, env)? || eval_bool(b, env)?),
        Expr::Int(_) | Expr::Neg(_) | Expr::Add(_, _) | Expr::Sub(_, _) | Expr::Mul(_, _) => None,
    }
}
