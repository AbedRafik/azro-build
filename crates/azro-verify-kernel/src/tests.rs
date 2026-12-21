//! The tests of the kernel. Every proof term is written by hand: the kernel
//! has no tactic and no proof search.

use std::sync::OnceLock;

use crate::digest::{hex, sha256};
use crate::syntax::*;
use crate::{
    Axiom, CacheError, DecodeError, Evidence, Kernel, Limits, Lookup, ProofCache, Reason, Report,
    Verdict,
};

/// A registry for the tests only. The registry of the kernel is empty; this
/// one exercises the mechanism of the axioms without adding an axiom.
fn registry() -> &'static [Axiom] {
    static R: OnceLock<Vec<Axiom>> = OnceLock::new();
    R.get_or_init(|| {
        vec![Axiom {
            id: 7,
            name: "truth (test only)",
            decision: "TEST-ONLY: not an axiom of the kernel",
            statement: Prop::True,
        }]
    })
    .as_slice()
}

fn n(k: i64) -> Expr {
    Expr::Int(k)
}

fn b(v: bool) -> Expr {
    Expr::Bool(v)
}

fn v(l: Level) -> Expr {
    Expr::Var(l)
}

fn add(a: Expr, c: Expr) -> Expr {
    Expr::Add(Box::new(a), Box::new(c))
}

fn sub(a: Expr, c: Expr) -> Expr {
    Expr::Sub(Box::new(a), Box::new(c))
}

fn mul(a: Expr, c: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(c))
}

fn not(a: Expr) -> Expr {
    Expr::Not(Box::new(a))
}

fn or(a: Expr, c: Expr) -> Expr {
    Expr::Or(Box::new(a), Box::new(c))
}

fn eq(a: Expr, c: Expr) -> Prop {
    Prop::Eq(Box::new(a), Box::new(c))
}

fn le(a: Expr, c: Expr) -> Prop {
    Prop::Le(Box::new(a), Box::new(c))
}

fn lt(a: Expr, c: Expr) -> Prop {
    Prop::Lt(Box::new(a), Box::new(c))
}

fn implies(a: Prop, c: Prop) -> Prop {
    Prop::Implies(Box::new(a), Box::new(c))
}

fn w(hyp: Level, num: i64, den: i64) -> Weight {
    Weight { hyp, num, den }
}

fn result(kernel: &Kernel, goal: &Prop, ctx: &Context, term: &Term) -> (Verdict, Reason) {
    let r = kernel.check_in_test(registry(), goal, ctx, Evidence::Term(term));
    (r.verdict, r.reason)
}

fn accepted(goal: &Prop, ctx: &Context, term: &Term) -> Report {
    let r = Kernel::new().check_in_test(registry(), goal, ctx, Evidence::Term(term));
    assert!(r.is_pass(), "expected PASS, got {r:?}");
    assert!(r.inputs.is_some());
    r
}

fn rejected(goal: &Prop, ctx: &Context, term: &Term, reason: Reason) {
    assert_eq!(
        result(&Kernel::new(), goal, ctx, term),
        (Verdict::Fail, reason)
    );
}

fn undecided(goal: &Prop, ctx: &Context, term: &Term, reason: Reason) {
    assert_eq!(
        result(&Kernel::new(), goal, ctx, term),
        (Verdict::Inconclusive, reason)
    );
}

fn int_var() -> (Context, Level) {
    let mut c = Context::new();
    let x = c.var(Type::Int);
    (c, x)
}

// ---------------------------------------------------------------- assumption

#[test]
fn hyp_proves_the_exact_hypothesis() {
    let (mut c, x) = int_var();
    let h = c.hyp(le(v(x), n(5)));
    assert_eq!((x, h), (0, 1));
    let r = accepted(&le(v(x), n(5)), &c, &Term::Hyp(h));
    assert_eq!(r.axioms_used, Vec::<u16>::new());
}

#[test]
fn hyp_rejects_another_proposition_or_a_non_hypothesis() {
    let (mut c, x) = int_var();
    let h = c.hyp(le(v(x), n(5)));
    rejected(&le(v(x), n(6)), &c, &Term::Hyp(h), Reason::WrongProposition);
    rejected(&eq(v(x), n(5)), &c, &Term::Hyp(h), Reason::WrongProposition);
    rejected(&le(v(x), n(5)), &c, &Term::Hyp(x), Reason::IllFormedTerm);
    rejected(&le(v(x), n(5)), &c, &Term::Hyp(9), Reason::IllFormedTerm);
}

// -------------------------------------------------------------------- axioms

#[test]
fn axiom_proves_its_statement_and_is_listed() {
    let r = accepted(&Prop::True, &Context::new(), &Term::Axiom(7));
    assert_eq!(r.axioms_used, vec![7]);
    assert_eq!(r.registry.len(), 1);
}

#[test]
fn axiom_of_another_statement_or_unknown_is_rejected() {
    let c = Context::new();
    rejected(&Prop::False, &c, &Term::Axiom(7), Reason::WrongProposition);
    rejected(&Prop::True, &c, &Term::Axiom(8), Reason::UnknownAxiom);
    rejected(&Prop::True, &c, &Term::Axiom(0), Reason::UnknownAxiom);
}

#[test]
fn no_input_extends_the_registry() {
    let kernel = Kernel::new();
    let c = Context::new();
    assert!(Kernel::registry().is_empty());
    let artifacts = [
        Kernel::encode(&Term::Axiom(7)),
        Kernel::encode(&Term::Axiom(1)),
        Kernel::encode(&Term::Axiom(65535)),
    ];
    for bytes in &artifacts {
        let r = kernel.check(&Prop::True, &c, Evidence::Encoded(bytes));
        assert_eq!((r.verdict, r.reason), (Verdict::Fail, Reason::UnknownAxiom));
        assert!(r.registry.is_empty());
        assert!(r.axioms_used.is_empty());
    }
    let r = kernel.check(&Prop::True, &c, Evidence::Term(&Term::Axiom(7)));
    assert_eq!((r.verdict, r.reason), (Verdict::Fail, Reason::UnknownAxiom));
    let r = kernel.check(&Prop::True, &c, Evidence::Missing);
    assert!(r.registry.is_empty());
}

// ------------------------------------------------------------------- truth

#[test]
fn true_intro_proves_truth_only() {
    let c = Context::new();
    accepted(&Prop::True, &c, &Term::TrueI);
    rejected(&Prop::False, &c, &Term::TrueI, Reason::WrongProposition);
    rejected(&eq(n(1), n(1)), &c, &Term::TrueI, Reason::WrongProposition);
}

// ------------------------------------------------------------- implication

#[test]
fn imply_intro_and_elim_are_sound() {
    let (mut c, x) = int_var();
    let h1 = c.hyp(le(v(x), n(1)));
    let h2 = c.hyp(implies(le(v(x), n(1)), lt(v(x), n(2))));
    assert_eq!((h1, h2), (1, 2));

    let intro = Term::ImplyI {
        hyp: Box::new(le(v(x), n(1))),
        body: Box::new(Term::Hyp(1)),
    };
    accepted(&implies(le(v(x), n(1)), le(v(x), n(1))), &c, &intro);

    let elim = Term::ImplyE {
        prem: Box::new(le(v(x), n(1))),
        left: Box::new(Term::Hyp(2)),
        right: Box::new(Term::Hyp(1)),
    };
    accepted(&lt(v(x), n(2)), &c, &elim);
}

#[test]
fn imply_intro_rejects_a_wrong_body_or_hypothesis() {
    let (c, x) = int_var();
    let intro = |body: Term| Term::ImplyI {
        hyp: Box::new(le(v(x), n(1))),
        body: Box::new(body),
    };
    rejected(
        &implies(le(v(x), n(1)), le(v(x), n(2))),
        &c,
        &intro(Term::Hyp(1)),
        Reason::WrongProposition,
    );
    rejected(
        &implies(le(v(x), n(1)), le(v(x), n(1))),
        &c,
        &intro(Term::Hyp(0)),
        Reason::IllFormedTerm,
    );
    rejected(
        &implies(le(v(x), n(2)), le(v(x), n(1))),
        &c,
        &intro(Term::Hyp(1)),
        Reason::WrongProposition,
    );
    rejected(
        &le(v(x), n(1)),
        &c,
        &intro(Term::Hyp(1)),
        Reason::WrongProposition,
    );
    let ill_typed = Term::ImplyI {
        hyp: Box::new(le(b(true), n(1))),
        body: Box::new(Term::TrueI),
    };
    rejected(
        &implies(Prop::True, Prop::True),
        &c,
        &ill_typed,
        Reason::IllFormedTerm,
    );
}

#[test]
fn imply_elim_rejects_a_wrong_premise_or_implication() {
    let (mut c, x) = int_var();
    let h1 = c.hyp(le(v(x), n(1)));
    let h2 = c.hyp(implies(le(v(x), n(1)), lt(v(x), n(2))));
    let elim = |prem: Prop, left: Level, right: Term| Term::ImplyE {
        prem: Box::new(prem),
        left: Box::new(Term::Hyp(left)),
        right: Box::new(right),
    };
    rejected(
        &lt(v(x), n(2)),
        &c,
        &elim(le(v(x), n(2)), h2, Term::Hyp(h1)),
        Reason::WrongProposition,
    );
    rejected(
        &lt(v(x), n(2)),
        &c,
        &elim(le(v(x), n(1)), h1, Term::Hyp(h1)),
        Reason::WrongProposition,
    );
    rejected(
        &lt(v(x), n(2)),
        &c,
        &elim(le(v(x), n(1)), h2, Term::TrueI),
        Reason::WrongProposition,
    );
    rejected(
        &lt(v(x), n(3)),
        &c,
        &elim(le(v(x), n(1)), h2, Term::Hyp(h1)),
        Reason::WrongProposition,
    );
}

// ------------------------------------------------------------- conjunction

#[test]
fn conjunction_intro_and_elim_are_sound() {
    let c = Context::new();
    let intro = Term::AndI {
        left: Box::new(Term::TrueI),
        right: Box::new(Term::TrueI),
    };
    accepted(
        &Prop::And(Box::new(Prop::True), Box::new(Prop::True)),
        &c,
        &intro,
    );

    let mut c = Context::new();
    let h = c.hyp(Prop::And(Box::new(Prop::True), Box::new(Prop::False)));
    let elim = |take_left: bool| Term::AndE {
        left: Box::new(Prop::True),
        right: Box::new(Prop::False),
        take_left,
        conj: Box::new(Term::Hyp(h)),
    };
    accepted(&Prop::True, &c, &elim(true));
    accepted(&Prop::False, &c, &elim(false));
    rejected(&Prop::False, &c, &elim(true), Reason::WrongProposition);
    rejected(&Prop::True, &c, &elim(false), Reason::WrongProposition);
}

#[test]
fn conjunction_elim_rejects_another_conjunction() {
    let mut c = Context::new();
    let h = c.hyp(Prop::And(Box::new(Prop::True), Box::new(Prop::False)));
    let t = Term::AndE {
        left: Box::new(Prop::True),
        right: Box::new(Prop::True),
        take_left: true,
        conj: Box::new(Term::Hyp(h)),
    };
    rejected(&Prop::True, &c, &t, Reason::WrongProposition);
    let t = Term::AndE {
        left: Box::new(Prop::True),
        right: Box::new(Prop::True),
        take_left: true,
        conj: Box::new(Term::AndI {
            left: Box::new(Term::TrueI),
            right: Box::new(Term::TrueI),
        }),
    };
    accepted(&Prop::True, &c, &t);
    rejected(&Prop::False, &c, &t, Reason::WrongProposition);
}

// ---------------------------------------------------------------- equality

#[test]
fn equality_intro_decides_integers_and_booleans() {
    let (c, x) = int_var();
    accepted(
        &eq(add(v(x), n(0)), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(v(x)),
        },
    );
    accepted(
        &eq(sub(v(x), v(x)), n(0)),
        &c,
        &Term::EqI {
            lhs: Box::new(n(0)),
        },
    );
    let lhs = add(mul(n(3), v(x)), n(3));
    accepted(
        &eq(mul(n(3), add(v(x), n(1))), lhs.clone()),
        &c,
        &Term::EqI { lhs: Box::new(lhs) },
    );
    let c = Context::new();
    accepted(
        &eq(or(b(true), b(false)), b(true)),
        &c,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
    );
    accepted(
        &eq(not(b(false)), b(true)),
        &c,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
    );
}

#[test]
fn equality_intro_rejects_other_values() {
    let (c, x) = int_var();
    rejected(
        &eq(add(v(x), n(1)), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(v(x)),
        },
        Reason::WrongProposition,
    );
    rejected(
        &eq(v(x), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(n(0)),
        },
        Reason::WrongProposition,
    );
    rejected(
        &eq(v(x), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
        Reason::IllFormedTerm,
    );
    rejected(
        &eq(v(x), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(v(5)),
        },
        Reason::IllFormedTerm,
    );
    rejected(
        &le(v(x), v(x)),
        &c,
        &Term::EqI {
            lhs: Box::new(v(x)),
        },
        Reason::WrongProposition,
    );
    let c = Context::new();
    let mut d = Context::new();
    let a = d.var(Type::Bool);
    rejected(
        &eq(v(a), b(true)),
        &d,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
        Reason::WrongProposition,
    );
    rejected(
        &eq(or(b(true), b(false)), b(false)),
        &c,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
        Reason::WrongProposition,
    );
}

// ---------------------------------------------------------------- rewriting

/// With `x = 5` in the context, a term that proves `x <= 5` by rewriting
/// `x` into `5`: the body proves `5 <= 5`.
fn rewrite_le(eq: Term) -> Term {
    Term::Rewrite {
        hole_type: Type::Int,
        motive: Box::new(le(v(2), n(5))),
        lhs: Box::new(v(0)),
        rhs: Box::new(n(5)),
        eq: Box::new(eq),
        body: Box::new(Term::ArithLe { weights: vec![] }),
    }
}

#[test]
fn rewrite_proves_the_goal_with_the_lhs() {
    let (mut c, x) = int_var();
    let h = c.hyp(eq(v(x), n(5)));
    accepted(&le(v(x), n(5)), &c, &rewrite_le(Term::Hyp(h)));
}

#[test]
fn rewrite_rejects_another_equality_or_motive() {
    let (mut c, x) = int_var();
    let h = c.hyp(eq(v(x), n(5)));
    let t = rewrite_le(Term::Hyp(h));
    rejected(&le(v(x), n(6)), &c, &t, Reason::WrongProposition);
    rejected(&lt(v(x), n(5)), &c, &t, Reason::WrongProposition);

    let bad_eq = Term::Rewrite {
        hole_type: Type::Int,
        motive: Box::new(le(v(2), n(5))),
        lhs: Box::new(v(x)),
        rhs: Box::new(n(6)),
        eq: Box::new(Term::Hyp(h)),
        body: Box::new(Term::ArithLe { weights: vec![] }),
    };
    rejected(&le(v(x), n(6)), &c, &bad_eq, Reason::WrongProposition);

    let bad_body = Term::Rewrite {
        hole_type: Type::Int,
        motive: Box::new(le(v(2), n(6))),
        lhs: Box::new(v(x)),
        rhs: Box::new(n(5)),
        eq: Box::new(Term::Hyp(h)),
        body: Box::new(Term::Hole(1)),
    };
    rejected(&le(v(x), n(6)), &c, &bad_body, Reason::Hole);

    let ill_typed = Term::Rewrite {
        hole_type: Type::Bool,
        motive: Box::new(le(v(2), n(5))),
        lhs: Box::new(v(x)),
        rhs: Box::new(n(5)),
        eq: Box::new(Term::Hyp(h)),
        body: Box::new(Term::ArithLe { weights: vec![] }),
    };
    rejected(&le(v(x), n(5)), &c, &ill_typed, Reason::IllFormedTerm);
}

// ------------------------------------------------------------ case analysis

/// Proves `a || !a = true` by case analysis on `a`: in each branch the
/// hypothesis `a = true` (or `a = false`) rewrites `a` in the goal, and the
/// closed boolean that remains is decided.
fn excluded_middle(a: Level) -> Term {
    let branch = |rhs: bool| Term::Rewrite {
        hole_type: Type::Bool,
        motive: Box::new(eq(or(v(2), not(v(2))), b(true))),
        lhs: Box::new(v(a)),
        rhs: Box::new(b(rhs)),
        eq: Box::new(Term::Hyp(1)),
        body: Box::new(Term::EqI {
            lhs: Box::new(b(true)),
        }),
    };
    Term::BoolCase {
        scrutinee: Box::new(v(a)),
        then_branch: Box::new(branch(true)),
        else_branch: Box::new(branch(false)),
    }
}

#[test]
fn case_analysis_on_a_boolean_proves_the_excluded_middle() {
    let mut c = Context::new();
    let a = c.var(Type::Bool);
    let goal = eq(or(v(a), not(v(a))), b(true));
    accepted(&goal, &c, &excluded_middle(a));
    rejected(
        &goal,
        &c,
        &Term::EqI {
            lhs: Box::new(b(true)),
        },
        Reason::WrongProposition,
    );
}

#[test]
fn case_analysis_rejects_a_branch_that_does_not_prove_the_goal() {
    let mut c = Context::new();
    let a = c.var(Type::Bool);
    let wrong = Term::BoolCase {
        scrutinee: Box::new(v(a)),
        then_branch: Box::new(Term::Rewrite {
            hole_type: Type::Bool,
            motive: Box::new(eq(or(v(2), not(v(2))), b(true))),
            lhs: Box::new(v(a)),
            rhs: Box::new(b(false)),
            eq: Box::new(Term::Hyp(1)),
            body: Box::new(Term::EqI {
                lhs: Box::new(b(true)),
            }),
        }),
        else_branch: Box::new(Term::Rewrite {
            hole_type: Type::Bool,
            motive: Box::new(eq(or(v(2), not(v(2))), b(true))),
            lhs: Box::new(v(a)),
            rhs: Box::new(b(false)),
            eq: Box::new(Term::Hyp(1)),
            body: Box::new(Term::EqI {
                lhs: Box::new(b(true)),
            }),
        }),
    };
    rejected(
        &eq(or(v(a), not(v(a))), b(true)),
        &c,
        &wrong,
        Reason::WrongProposition,
    );

    let (d, x) = int_var();
    rejected(
        &Prop::True,
        &d,
        &Term::BoolCase {
            scrutinee: Box::new(v(x)),
            then_branch: Box::new(Term::TrueI),
            else_branch: Box::new(Term::TrueI),
        },
        Reason::IllFormedTerm,
    );
}

// ----------------------------------------------------------------- integers

#[test]
fn certificate_proves_an_inequality_from_hypotheses() {
    let (mut c, x) = int_var();
    let h1 = c.hyp(le(v(x), n(10)));
    let h2 = c.hyp(le(n(5), v(x)));
    accepted(
        &le(add(v(x), v(x)), n(20)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h1, 2, 1)],
        },
    );
    accepted(
        &le(add(v(x), v(x)), n(20)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h1, 1, 1), w(h1, 1, 1)],
        },
    );
    accepted(
        &le(n(4), v(x)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h2, 1, 1)],
        },
    );
    accepted(
        &lt(v(x), n(11)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h1, 1, 1)],
        },
    );
    accepted(&le(n(5), n(5)), &c, &Term::ArithLe { weights: vec![] });
}

#[test]
fn certificate_uses_the_integrality_of_the_variables() {
    let (mut c, x) = int_var();
    let h = c.hyp(le(mul(n(2), v(x)), n(1)));
    accepted(
        &le(v(x), n(0)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h, 1, 2)],
        },
    );
    rejected(
        &le(v(x), n(-1)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h, 1, 2)],
        },
        Reason::InvalidCertificate,
    );
    rejected(
        &lt(v(x), n(10)),
        &c,
        &Term::ArithLe {
            weights: vec![w(h, 1, 1)],
        },
        Reason::InvalidCertificate,
    );
}

#[test]
fn certificate_proves_and_uses_an_equality() {
    let (mut c, x) = int_var();
    let h1 = c.hyp(le(v(x), n(3)));
    let h2 = c.hyp(le(n(3), v(x)));
    accepted(
        &eq(v(x), n(3)),
        &c,
        &Term::ArithEq {
            upper: vec![w(h1, 1, 1)],
            lower: vec![w(h2, 1, 1)],
        },
    );
    rejected(
        &eq(v(x), n(3)),
        &c,
        &Term::ArithEq {
            upper: vec![w(h2, 1, 1)],
            lower: vec![w(h1, 1, 1)],
        },
        Reason::InvalidCertificate,
    );

    let (mut d, y) = int_var();
    let e = d.hyp(eq(v(y), n(5)));
    accepted(
        &le(n(5), v(y)),
        &d,
        &Term::ArithLe {
            weights: vec![w(e, -1, 1)],
        },
    );
    accepted(
        &le(v(y), n(5)),
        &d,
        &Term::ArithLe {
            weights: vec![w(e, 1, 1)],
        },
    );
    rejected(
        &le(n(6), v(y)),
        &d,
        &Term::ArithLe {
            weights: vec![w(e, -1, 1)],
        },
        Reason::InvalidCertificate,
    );
}

#[test]
fn wrong_certificate_is_rejected() {
    let (mut c, x) = int_var();
    let h1 = c.hyp(le(v(x), n(10)));
    let t = |weights: Vec<Weight>| Term::ArithLe { weights };
    rejected(
        &le(v(x), n(9)),
        &c,
        &t(vec![w(h1, 1, 1)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &le(v(x), n(9)),
        &c,
        &t(vec![w(h1, 1, 2)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &le(v(x), n(10)),
        &c,
        &t(vec![w(h1, -1, 1)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &le(v(x), n(10)),
        &c,
        &t(vec![w(x, 1, 1)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &le(v(x), n(10)),
        &c,
        &t(vec![w(50, 1, 1)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &le(v(x), n(10)),
        &c,
        &t(vec![w(h1, 1, 0)]),
        Reason::InvalidCertificate,
    );
    let mut d = Context::new();
    let truth = d.hyp(Prop::True);
    rejected(
        &le(n(5), n(5)),
        &d,
        &t(vec![w(truth, 1, 1)]),
        Reason::InvalidCertificate,
    );
    rejected(
        &Prop::True,
        &d,
        &t(vec![w(truth, 1, 1)]),
        Reason::WrongProposition,
    );
    rejected(
        &eq(v(x), n(10)),
        &c,
        &t(vec![w(h1, 1, 1)]),
        Reason::WrongProposition,
    );
}

#[test]
fn nonlinear_certificate_is_inconclusive() {
    let (mut c, x) = int_var();
    let t = Term::ArithLe { weights: vec![] };
    undecided(
        &le(mul(v(x), v(x)), n(0)),
        &c,
        &t,
        Reason::UnsupportedConstruct,
    );
    let h = c.hyp(le(mul(v(x), v(x)), n(0)));
    let t = Term::ArithLe {
        weights: vec![w(h, 1, 1)],
    };
    undecided(&le(v(x), n(1)), &c, &t, Reason::UnsupportedConstruct);
}

#[test]
fn a_value_outside_the_bound_of_the_kernel_is_inconclusive() {
    let c = Context::new();
    let big = n(i64::MAX);
    let goal = eq(mul(big.clone(), big.clone()), mul(big.clone(), big.clone()));
    undecided(
        &goal,
        &c,
        &Term::EqI {
            lhs: Box::new(n(0)),
        },
        Reason::InternalError,
    );
    rejected(
        &eq(add(big.clone(), n(1)), n(0)),
        &c,
        &Term::EqI {
            lhs: Box::new(n(0)),
        },
        Reason::WrongProposition,
    );
    let _ = big;
}

#[test]
fn every_multiplier_is_charged() {
    let (mut c, x) = int_var();
    let h = c.hyp(le(v(x), n(10)));
    let weights: Vec<Weight> = (0..100_000).map(|_| w(h, 0, 1)).collect();
    let t = Term::ArithLe { weights };
    accepted(&le(n(5), n(5)), &c, &t);
    let kernel = Kernel::with_limits(Limits {
        max_work: 50_000,
        ..Limits::default()
    });
    assert_eq!(
        result(&kernel, &le(n(5), n(5)), &c, &t),
        (Verdict::Inconclusive, Reason::WorkLimitReached)
    );
}

// --------------------------------------------------------------- ownership

#[test]
fn ownership_derivation_follows_the_three_rules() {
    let mut c = Context::new();
    let p = c.place();
    let un = c.hyp(Prop::Own(OwnState::Uninit, p));
    accepted(
        &Prop::Own(OwnState::Init, p),
        &c,
        &Term::OwnStep {
            rule: OwnRule::Assign,
            place: p,
            premise: Box::new(Term::Hyp(un)),
        },
    );
    let mut d = Context::new();
    let q = d.place();
    let init = d.hyp(Prop::Own(OwnState::Init, q));
    accepted(
        &Prop::Own(OwnState::Uninit, q),
        &d,
        &Term::OwnStep {
            rule: OwnRule::Move,
            place: q,
            premise: Box::new(Term::Hyp(init)),
        },
    );
    accepted(
        &Prop::Own(OwnState::Uninit, q),
        &d,
        &Term::OwnStep {
            rule: OwnRule::Release,
            place: q,
            premise: Box::new(Term::Hyp(init)),
        },
    );
}

#[test]
fn ownership_derivation_rejects_a_wrong_step() {
    let mut c = Context::new();
    let p = c.place();
    let un = c.hyp(Prop::Own(OwnState::Uninit, p));
    let init = c.hyp(Prop::Own(OwnState::Init, p));
    let step = |rule: OwnRule, place: Level, premise: Term| Term::OwnStep {
        rule,
        place,
        premise: Box::new(premise),
    };
    rejected(
        &Prop::Own(OwnState::Init, p),
        &c,
        &step(OwnRule::Assign, p, Term::Hyp(init)),
        Reason::WrongProposition,
    );
    rejected(
        &Prop::Own(OwnState::Uninit, p),
        &c,
        &step(OwnRule::Move, p, Term::Hyp(un)),
        Reason::WrongProposition,
    );
    rejected(
        &Prop::Own(OwnState::Init, p),
        &c,
        &step(OwnRule::Assign, p, Term::TrueI),
        Reason::WrongProposition,
    );
    rejected(
        &Prop::Own(OwnState::Init, p),
        &c,
        &step(OwnRule::Assign, un, Term::Hyp(un)),
        Reason::IllFormedTerm,
    );
    rejected(
        &Prop::Own(OwnState::Init, un),
        &c,
        &step(OwnRule::Assign, p, Term::Hyp(un)),
        Reason::IllFormedGoal,
    );
    rejected(
        &Prop::Own(OwnState::Uninit, p),
        &c,
        &step(OwnRule::Assign, p, Term::Hyp(un)),
        Reason::WrongProposition,
    );
}

// ------------------------------------------------------------- ill-formed

#[test]
fn ill_formed_inputs_are_rejected() {
    let mut bad = Context::new();
    bad.hyp(le(b(true), n(1)));
    rejected(&Prop::True, &bad, &Term::TrueI, Reason::IllFormedContext);
    let c = Context::new();
    rejected(&eq(n(1), b(true)), &c, &Term::TrueI, Reason::IllFormedGoal);
    rejected(
        &le(b(true), b(false)),
        &c,
        &Term::TrueI,
        Reason::IllFormedGoal,
    );
    rejected(
        &Prop::Own(OwnState::Init, 0),
        &c,
        &Term::TrueI,
        Reason::IllFormedGoal,
    );
    rejected(&eq(v(0), v(0)), &c, &Term::TrueI, Reason::IllFormedGoal);
    let (d, x) = int_var();
    rejected(
        &eq(add(v(x), b(true)), n(1)),
        &d,
        &Term::TrueI,
        Reason::IllFormedGoal,
    );
    let t = Term::AndE {
        left: Box::new(Prop::True),
        right: Box::new(eq(b(true), n(1))),
        take_left: true,
        conj: Box::new(Term::TrueI),
    };
    rejected(&Prop::True, &d, &t, Reason::IllFormedTerm);
}

// ------------------------------------------------------- missing and holes

#[test]
fn missing_proof_fails() {
    let kernel = Kernel::new();
    let r = kernel.check(&Prop::True, &Context::new(), Evidence::Missing);
    assert_eq!((r.verdict, r.reason), (Verdict::Fail, Reason::MissingProof));
    assert!(r.inputs.is_some());
}

#[test]
fn a_hole_fails() {
    let kernel = Kernel::new();
    let r = kernel.check(&Prop::True, &Context::new(), Evidence::Term(&Term::Hole(3)));
    assert_eq!((r.verdict, r.reason), (Verdict::Fail, Reason::Hole));
    assert_eq!(r.hole, Some(3));
    assert!(r.path.is_empty());
    let t = Term::AndI {
        left: Box::new(Term::TrueI),
        right: Box::new(Term::Hole(9)),
    };
    let r = kernel.check(
        &Prop::And(Box::new(Prop::True), Box::new(Prop::True)),
        &Context::new(),
        Evidence::Term(&t),
    );
    assert_eq!(
        (r.verdict, r.reason, r.hole),
        (Verdict::Fail, Reason::Hole, Some(9))
    );
    assert_eq!(r.path, vec![1]);
}

// ----------------------------------------------------------------- decoder

#[test]
fn artifacts_round_trip() {
    let (mut c, x) = int_var();
    let h = c.hyp(eq(v(x), n(5)));
    let terms = [
        rewrite_le(Term::Hyp(h)),
        excluded_middle(0),
        Term::Hole(1),
        Term::TrueI,
    ];
    for t in &terms {
        let bytes = Kernel::encode(t);
        assert_eq!(Kernel::new().decode(&bytes).as_ref(), Ok(t));
        let goal = le(v(x), n(5));
        let a = Kernel::new().check_in_test(registry(), &goal, &c, Evidence::Term(t));
        let e = Kernel::new().check_in_test(registry(), &goal, &c, Evidence::Encoded(&bytes));
        assert_eq!(a.verdict, e.verdict);
    }
}

#[test]
fn every_truncated_artifact_is_refused() {
    let (mut c, x) = int_var();
    let h = c.hyp(eq(v(x), n(5)));
    let bytes = Kernel::encode(&rewrite_le(Term::Hyp(h)));
    let kernel = Kernel::new();
    for len in 0..bytes.len() {
        let r = kernel.check(&le(v(x), n(5)), &c, Evidence::Encoded(&bytes[..len]));
        assert_eq!(
            (r.verdict, r.reason),
            (Verdict::Fail, Reason::TruncatedArtifact),
            "length {len}"
        );
    }
}

#[test]
fn malformed_artifacts_are_refused() {
    let (mut c, x) = int_var();
    let h = c.hyp(eq(v(x), n(5)));
    let good = Kernel::encode(&rewrite_le(Term::Hyp(h)));
    let goal = le(v(x), n(5));

    let mut magic = good.clone();
    magic[0] = b'B';
    let mut unknown_tag = Kernel::encode(&Term::TrueI);
    unknown_tag[6] = 0x7E;
    let mut trailing = good.clone();
    trailing.push(0);
    let zero_den = Kernel::encode(&Term::ArithLe {
        weights: vec![w(1, 1, 0)],
    });
    let mut huge_count = Kernel::encode(&Term::ArithLe { weights: vec![] });
    huge_count[7..11].copy_from_slice(&u32::MAX.to_le_bytes());
    let mut bad_bool = Kernel::encode(&Term::EqI {
        lhs: Box::new(b(true)),
    });
    bad_bool[8] = 2;
    let mut bad_type = good.clone();
    bad_type[7] = 3;
    let mut bad_rule = Kernel::encode(&Term::OwnStep {
        rule: OwnRule::Assign,
        place: 0,
        premise: Box::new(Term::TrueI),
    });
    bad_rule[7] = 9;

    let all = [
        &magic,
        &unknown_tag,
        &trailing,
        &zero_den,
        &huge_count,
        &bad_bool,
        &bad_type,
        &bad_rule,
    ];
    for bytes in all {
        assert!(
            matches!(
                Kernel::new().decode(bytes),
                Err(DecodeError::Malformed(_) | DecodeError::Truncated(_))
            ),
            "bytes {bytes:02x?}"
        );
        let r = Kernel::new().check(&goal, &c, Evidence::Encoded(bytes));
        assert!(
            matches!(
                (r.verdict, r.reason),
                (Verdict::Fail, Reason::MalformedArtifact)
                    | (Verdict::Fail, Reason::TruncatedArtifact)
            ),
            "bytes {bytes:02x?}: {r:?}"
        );
    }
}

#[test]
fn a_newer_version_of_the_format_is_inconclusive() {
    let mut bytes = Kernel::encode(&Term::TrueI);
    bytes[4..6].copy_from_slice(&2u16.to_le_bytes());
    assert_eq!(
        Kernel::new().decode(&bytes),
        Err(DecodeError::UnsupportedVersion(2))
    );
    let r = Kernel::new().check(&Prop::True, &Context::new(), Evidence::Encoded(&bytes));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::UnsupportedFormatVersion)
    );
}

#[test]
fn a_term_deeper_than_the_bound_is_inconclusive() {
    fn nested(depth: usize, inner: Term) -> Term {
        (0..depth).fold(inner, |body, _| Term::ImplyI {
            hyp: Box::new(Prop::True),
            body: Box::new(body),
        })
    }
    fn goal(depth: usize) -> Prop {
        (0..depth).fold(Prop::True, |q, _| implies(Prop::True, q))
    }
    let t = nested(40, Term::TrueI);
    let g = goal(40);
    let c = Context::new();
    accepted(&g, &c, &t);
    let kernel = Kernel::with_limits(Limits {
        max_depth: 20,
        ..Limits::default()
    });
    assert_eq!(
        result(&kernel, &g, &c, &t),
        (Verdict::Inconclusive, Reason::DepthLimitReached)
    );
    let bytes = Kernel::encode(&t);
    assert_eq!(kernel.decode(&bytes), Err(DecodeError::DepthLimit));
    let r = kernel.check(&g, &c, Evidence::Encoded(&bytes));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::DepthLimitReached)
    );
}

#[test]
fn work_limit_is_inconclusive() {
    let mut c = Context::new();
    let a = c.var(Type::Bool);
    let t = excluded_middle(a);
    let g = eq(or(v(a), not(v(a))), b(true));
    let kernel = Kernel::with_limits(Limits {
        max_work: 40,
        ..Limits::default()
    });
    assert_eq!(
        result(&kernel, &g, &c, &t),
        (Verdict::Inconclusive, Reason::WorkLimitReached)
    );
    let r = accepted(&g, &c, &t);
    assert!(r.work_used > 40);
}

#[test]
fn input_size_limit_is_inconclusive() {
    let bytes = Kernel::encode(&Term::AndI {
        left: Box::new(Term::TrueI),
        right: Box::new(Term::TrueI),
    });
    let kernel = Kernel::with_limits(Limits {
        max_input_bytes: 8,
        ..Limits::default()
    });
    assert_eq!(kernel.decode(&bytes), Err(DecodeError::TooLarge));
    let r = kernel.check(
        &Prop::And(Box::new(Prop::True), Box::new(Prop::True)),
        &Context::new(),
        Evidence::Encoded(&bytes),
    );
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::InputSizeLimit)
    );
    let short = Kernel::encode(&Term::TrueI);
    assert!(
        kernel
            .check(&Prop::True, &Context::new(), Evidence::Encoded(&short))
            .is_pass()
    );
}

// ----------------------------------------------------------------- digests

#[test]
fn sha256_matches_the_known_vectors() {
    assert_eq!(
        hex(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(&sha256(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        hex(&sha256(&[0x61; 1_000])),
        "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
    );
}

#[test]
fn digests_cover_every_semantic_input() {
    let kernel = Kernel::new();
    let c = Context::new();
    let mut d = Context::new();
    d.var(Type::Int);
    let base = kernel.input_digests(&Prop::True, &c).unwrap();
    assert_eq!(base, kernel.input_digests(&Prop::True, &c).unwrap());
    let false_d = kernel.input_digests(&Prop::False, &c).unwrap();
    assert_ne!(base.goal, false_d.goal);
    assert_ne!(base.key, false_d.key);
    let other_ctx = kernel.input_digests(&Prop::True, &d).unwrap();
    assert_ne!(base.context, other_ctx.context);
    assert_ne!(base.key, other_ctx.key);
    let other_registry = kernel.digests_in_test(registry(), &Prop::True, &c);
    assert_ne!(base.registry, other_registry.registry);
    assert_ne!(base.key, other_registry.key);
    let r = kernel.check(&Prop::True, &c, Evidence::Term(&Term::TrueI));
    assert_eq!(r.inputs, Some(base));
    assert!(kernel.input_digests(&eq(n(1), b(true)), &c).is_err());
    assert!(kernel.input_digests(&Prop::True, &d).is_ok());
}

// ------------------------------------------------------------------- cache

#[test]
fn cache_hit_is_checked_again() {
    let kernel = Kernel::new();
    let c = Context::new();
    let bytes = Kernel::encode(&Term::TrueI);
    let mut cache = ProofCache::new(4);
    assert!(cache.is_empty());
    assert!(cache.insert(&kernel, &Prop::True, &c, &bytes));
    assert_eq!(cache.len(), 1);
    match cache.lookup(&kernel, &Prop::True, &c) {
        Lookup::Verified(r) => {
            assert!(r.is_pass());
            assert!(r.work_used > 0);
            assert!(r.inputs.is_some());
        }
        other => panic!("{other:?}"),
    }
    assert!(!cache.insert(&kernel, &Prop::False, &c, &bytes));
    assert_eq!(cache.len(), 1);
    assert!(!cache.insert(&kernel, &Prop::True, &c, b"nonsense"));
    assert_eq!(cache.len(), 1);
}

#[test]
fn forged_entry_never_produces_a_pass() {
    let kernel = Kernel::new();
    let c = Context::new();
    let key_true = kernel.input_digests(&Prop::True, &c).unwrap().key;
    let key_false = kernel.input_digests(&Prop::False, &c).unwrap().key;
    let proofs = [
        Kernel::encode(&Term::TrueI),
        Kernel::encode(&Term::Axiom(7)),
        Kernel::encode(&Term::Hole(1)),
        Kernel::encode(&Term::Hyp(0)),
        b"garbage".to_vec(),
    ];
    // Under the key of `True`, every bytes but the proof of `True` is forged.
    for bytes in &proofs[1..] {
        let cache = ProofCache::forge(2, vec![(key_true, bytes.clone())]);
        match cache.lookup(&kernel, &Prop::True, &c) {
            Lookup::Rejected(r) => assert!(!r.is_pass()),
            other => panic!("a forged entry gave {other:?}"),
        }
    }
    // Nothing proves `False`: every entry under its key is forged.
    for bytes in &proofs {
        let cache = ProofCache::forge(2, vec![(key_false, bytes.clone())]);
        match cache.lookup(&kernel, &Prop::False, &c) {
            Lookup::Rejected(r) => assert!(!r.is_pass()),
            other => panic!("a forged entry gave {other:?}"),
        }
    }
    // The honest entry is the one that the kernel itself accepted.
    let cache = ProofCache::forge(2, vec![(key_true, proofs[0].clone())]);
    assert!(matches!(
        cache.lookup(&kernel, &Prop::True, &c),
        Lookup::Verified(_)
    ));
}

#[test]
fn stale_entry_is_not_found() {
    let kernel = Kernel::new();
    let c = Context::new();
    let mut d = Context::new();
    d.var(Type::Int);
    let bytes = Kernel::encode(&Term::TrueI);
    let mut cache = ProofCache::new(4);
    cache.insert(&kernel, &Prop::True, &c, &bytes);
    assert_eq!(cache.lookup(&kernel, &Prop::True, &d), Lookup::Miss);
    assert_eq!(cache.lookup(&kernel, &Prop::False, &c), Lookup::Miss);
    let other_key = kernel.digests_in_test(registry(), &Prop::True, &c).key;
    let stale = ProofCache::forge(2, vec![(other_key, bytes)]);
    assert_eq!(stale.lookup(&kernel, &Prop::True, &c), Lookup::Miss);
}

#[test]
fn cache_bytes_are_untrusted() {
    let kernel = Kernel::new();
    let c = Context::new();
    let bytes = Kernel::encode(&Term::TrueI);
    let mut cache = ProofCache::new(4);
    cache.insert(&kernel, &Prop::True, &c, &bytes);
    let file = cache.to_bytes();
    let back = ProofCache::from_bytes(&file, 4, 1_048_576).unwrap();
    assert_eq!(back, cache);
    assert!(matches!(
        back.lookup(&kernel, &Prop::True, &c),
        Lookup::Verified(_)
    ));

    assert_eq!(
        ProofCache::from_bytes(&file[..3], 4, 1_048_576),
        Err(CacheError::Truncated)
    );
    for len in 0..file.len() {
        assert!(
            ProofCache::from_bytes(&file[..len], 4, 1_048_576).is_err(),
            "length {len}"
        );
    }
    let mut m = file.clone();
    m[0] = b'X';
    assert_eq!(
        ProofCache::from_bytes(&m, 4, 1_048_576),
        Err(CacheError::Malformed)
    );
    let mut ver = file.clone();
    ver[4..6].copy_from_slice(&9u16.to_le_bytes());
    assert_eq!(
        ProofCache::from_bytes(&ver, 4, 1_048_576),
        Err(CacheError::UnsupportedVersion(9))
    );
    assert_eq!(
        ProofCache::from_bytes(&file, 0, 1_048_576),
        Err(CacheError::TooManyEntries)
    );
    let mut extra = file.clone();
    extra.push(0);
    assert_eq!(
        ProofCache::from_bytes(&extra, 4, 1_048_576),
        Err(CacheError::Malformed)
    );
    assert_eq!(
        ProofCache::from_bytes(&file, 4, 10),
        Err(CacheError::EntryTooLarge)
    );

    let key = kernel.input_digests(&Prop::True, &c).unwrap().key;
    let mut forged = b"AZPC".to_vec();
    forged.extend_from_slice(&1u16.to_le_bytes());
    forged.extend_from_slice(&1u32.to_le_bytes());
    forged.extend_from_slice(&key);
    forged.extend_from_slice(&3u32.to_le_bytes());
    forged.extend_from_slice(b"bad");
    let cache = ProofCache::from_bytes(&forged, 4, 1_048_576).unwrap();
    assert!(matches!(
        cache.lookup(&kernel, &Prop::True, &c),
        Lookup::Rejected(_)
    ));
}
