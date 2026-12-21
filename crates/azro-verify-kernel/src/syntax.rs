//! The propositions, the ghost expressions and the proof terms of the kernel.
//!
//! A level is the index of a declaration in the context. A proof term never
//! carries a name: every reference to a hypothesis, a ghost variable or an
//! owned place is a level, so two declarations can never be confused by a
//! name.

use core::fmt;

/// The type of a ghost value of the propositions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Type {
    /// A mathematical integer.
    Int,
    /// A boolean.
    Bool,
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Type::Int => "int",
            Type::Bool => "bool",
        })
    }
}

/// The initialization state of an explicitly owned place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OwnState {
    /// The place holds an initialized owned value.
    Init,
    /// The place holds no value: it was never assigned, or it was moved or
    /// released and not assigned again.
    Uninit,
}

/// A transition that the ownership engine may apply to an owned place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OwnRule {
    /// An assignment initializes the place.
    Assign,
    /// Reading an owned value as a value moves it out of the place.
    Move,
    /// A release frees the value of the place.
    Release,
}

impl OwnRule {
    /// Every rule of the ownership engine, by code.
    pub const ALL: [OwnRule; 3] = [OwnRule::Assign, OwnRule::Move, OwnRule::Release];

    /// The code of the rule in the binary format.
    pub const fn code(self) -> u8 {
        match self {
            OwnRule::Assign => 0,
            OwnRule::Move => 1,
            OwnRule::Release => 2,
        }
    }

    /// The rule of a code of the binary format.
    pub const fn from_code(code: u8) -> Option<OwnRule> {
        match code {
            0 => Some(OwnRule::Assign),
            1 => Some(OwnRule::Move),
            2 => Some(OwnRule::Release),
            _ => None,
        }
    }

    /// The state the place must have before the transition.
    pub const fn pre_state(self) -> OwnState {
        match self {
            OwnRule::Assign => OwnState::Uninit,
            OwnRule::Move | OwnRule::Release => OwnState::Init,
        }
    }

    /// The state the place has after the transition.
    pub const fn post_state(self) -> OwnState {
        match self {
            OwnRule::Assign => OwnState::Init,
            OwnRule::Move | OwnRule::Release => OwnState::Uninit,
        }
    }
}

/// The index of a declaration in the context.
pub type Level = u32;

/// A ghost expression: a mathematical integer or a boolean.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    /// An integer literal.
    Int(i64),
    /// A boolean literal.
    Bool(bool),
    /// A ghost variable of the context.
    Var(Level),
    /// The opposite.
    Neg(Box<Expr>),
    /// The sum.
    Add(Box<Expr>, Box<Expr>),
    /// The difference.
    Sub(Box<Expr>, Box<Expr>),
    /// The product.
    Mul(Box<Expr>, Box<Expr>),
    /// The negation of a boolean.
    Not(Box<Expr>),
    /// The conjunction of two booleans.
    And(Box<Expr>, Box<Expr>),
    /// The disjunction of two booleans.
    Or(Box<Expr>, Box<Expr>),
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expr::Int(v) => write!(f, "{v}"),
            Expr::Bool(b) => write!(f, "{b}"),
            Expr::Var(l) => write!(f, "v{l}"),
            Expr::Neg(a) => write!(f, "(-{a})"),
            Expr::Add(a, b) => write!(f, "({a} + {b})"),
            Expr::Sub(a, b) => write!(f, "({a} - {b})"),
            Expr::Mul(a, b) => write!(f, "({a} * {b})"),
            Expr::Not(a) => write!(f, "!{a}"),
            Expr::And(a, b) => write!(f, "({a} && {b})"),
            Expr::Or(a, b) => write!(f, "({a} || {b})"),
        }
    }
}

/// A proposition: the statement of an obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Prop {
    /// The proposition that always holds.
    True,
    /// The proposition that never holds.
    False,
    /// Two expressions of one type are equal.
    Eq(Box<Expr>, Box<Expr>),
    /// The first integer is at most the second.
    Le(Box<Expr>, Box<Expr>),
    /// The first integer is below the second.
    Lt(Box<Expr>, Box<Expr>),
    /// Both propositions hold.
    And(Box<Prop>, Box<Prop>),
    /// The second proposition holds whenever the first holds.
    Implies(Box<Prop>, Box<Prop>),
    /// An ownership fact: the place at the given level is in the state.
    Own(OwnState, Level),
}

impl fmt::Display for Prop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Prop::True => f.write_str("true"),
            Prop::False => f.write_str("false"),
            Prop::Eq(a, b) => write!(f, "({a} = {b})"),
            Prop::Le(a, b) => write!(f, "({a} <= {b})"),
            Prop::Lt(a, b) => write!(f, "({a} < {b})"),
            Prop::And(p, q) => write!(f, "({p} && {q})"),
            Prop::Implies(p, q) => write!(f, "({p} -> {q})"),
            Prop::Own(OwnState::Init, l) => write!(f, "init(p{l})"),
            Prop::Own(OwnState::Uninit, l) => write!(f, "uninit(p{l})"),
        }
    }
}

/// A multiplier of an arithmetic certificate: the hypothesis at the level is
/// taken `num / den` times.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Weight {
    /// The level of the hypothesis used.
    pub hyp: Level,
    /// The numerator of the multiplier.
    pub num: i64,
    /// The denominator of the multiplier; it is never zero.
    pub den: i64,
}

/// A proof term. Every node carries the propositions it uses, so the kernel
/// only checks and never infers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    /// The hypothesis at the level of the context proves the proposition.
    Hyp(Level),
    /// The axiom of the fixed registry with the identifier proves the proposition.
    Axiom(u16),
    /// The proposition `True` holds.
    TrueI,
    /// The body proves the conclusion under the additional hypothesis.
    ImplyI {
        /// The hypothesis that is added to the context.
        hyp: Box<Prop>,
        /// The proof of the conclusion.
        body: Box<Term>,
    },
    /// The left proof establishes an implication and the right proof its premise.
    ImplyE {
        /// The premise of the implication.
        prem: Box<Prop>,
        /// The proof of `prem -> <the proposition proved>`.
        left: Box<Term>,
        /// The proof of `prem`.
        right: Box<Term>,
    },
    /// The left proof and the right proof establish the two sides.
    AndI {
        /// The proof of the left side.
        left: Box<Term>,
        /// The proof of the right side.
        right: Box<Term>,
    },
    /// The proof of a conjunction establishes one of its sides.
    AndE {
        /// The left side of the conjunction.
        left: Box<Prop>,
        /// The right side of the conjunction.
        right: Box<Prop>,
        /// The side that is established: `true` for the left side.
        take_left: bool,
        /// The proof of the conjunction.
        conj: Box<Term>,
    },
    /// An expression is equal to itself, or to an expression with the same
    /// value in the decidable fragment of the kernel.
    EqI {
        /// The expression.
        lhs: Box<Expr>,
    },
    /// Rewriting by an equality: the equality proves `lhs = rhs`, the body
    /// proves the motive where the hole holds `rhs`, and the node proves the
    /// motive where the hole holds `lhs` (the occurrences of `rhs` are
    /// rewritten back into `lhs` in the conclusion).
    Rewrite {
        /// The type of the hole.
        hole_type: Type,
        /// The proposition that contains the hole.
        motive: Box<Prop>,
        /// The left side of the equality.
        lhs: Box<Expr>,
        /// The right side of the equality.
        rhs: Box<Expr>,
        /// The proof of `lhs = rhs`.
        eq: Box<Term>,
        /// The proof of the motive with the hole replaced by `rhs`.
        body: Box<Term>,
    },
    /// Case analysis on a boolean: the goal is proved when the boolean is true
    /// and when it is false.
    BoolCase {
        /// The boolean that is analysed.
        scrutinee: Box<Expr>,
        /// The proof under the hypothesis `<scrutinee> = true`.
        then_branch: Box<Term>,
        /// The proof under the hypothesis `<scrutinee> = false`.
        else_branch: Box<Term>,
    },
    /// A certificate of linear integer arithmetic for an inequality.
    ArithLe {
        /// The multipliers of the hypotheses of the context.
        weights: Vec<Weight>,
    },
    /// A certificate of linear integer arithmetic for an equality: one list of
    /// multipliers for each direction.
    ArithEq {
        /// The multipliers that establish `<=`.
        upper: Vec<Weight>,
        /// The multipliers that establish `>=`.
        lower: Vec<Weight>,
    },
    /// One step of a derivation of the ownership engine.
    OwnStep {
        /// The transition that is applied.
        rule: OwnRule,
        /// The place the transition is applied to.
        place: Level,
        /// The proof that the place is in the state before the transition.
        premise: Box<Term>,
    },
    /// A named hole: the kernel never accepts it.
    Hole(u32),
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Hyp(l) => write!(f, "hyp({l})"),
            Term::Axiom(id) => write!(f, "axiom({id})"),
            Term::TrueI => f.write_str("trueI"),
            Term::ImplyI { hyp, body } => write!(f, "implyI({hyp}; {body})"),
            Term::ImplyE { prem, left, right } => write!(f, "implyE({prem}; {left}; {right})"),
            Term::AndI { left, right } => write!(f, "andI({left}; {right})"),
            Term::AndE {
                left,
                right,
                take_left,
                conj,
            } => write!(f, "andE({left}; {right}; {take_left}; {conj})"),
            Term::EqI { lhs } => write!(f, "eqI({lhs})"),
            Term::Rewrite {
                hole_type,
                motive,
                lhs,
                rhs,
                eq,
                body,
            } => write!(
                f,
                "rewrite({hole_type} {motive}; {lhs} = {rhs} by {eq}; {body})"
            ),
            Term::BoolCase {
                scrutinee,
                then_branch,
                else_branch,
            } => write!(f, "boolCase({scrutinee}; {then_branch}; {else_branch})"),
            Term::ArithLe { weights } => write!(f, "arithLe({weights:?})"),
            Term::ArithEq { upper, lower } => write!(f, "arithEq({upper:?}; {lower:?})"),
            Term::OwnStep {
                rule,
                place,
                premise,
            } => write!(f, "ownStep({rule:?} p{place}; {premise})"),
            Term::Hole(id) => write!(f, "?{id}"),
        }
    }
}

/// A declaration of the context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decl {
    /// A hypothesis: a fact that a proof may use.
    Hyp(Prop),
    /// A ghost variable of the given type.
    Var(Type),
    /// An explicitly owned place.
    Place,
}

/// The context of a check: an ordered list of declarations.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Context {
    /// The declarations, in the order of their levels.
    pub decls: Vec<Decl>,
}

impl Context {
    /// A context without declarations.
    pub fn new() -> Self {
        Self::default()
    }

    /// The number of declarations.
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    /// Whether the context has no declaration.
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    /// Adds a hypothesis and returns its level.
    pub fn hyp(&mut self, p: Prop) -> Level {
        let l = self.decls.len() as Level;
        self.decls.push(Decl::Hyp(p));
        l
    }

    /// Adds a ghost variable and returns its level.
    pub fn var(&mut self, t: Type) -> Level {
        let l = self.decls.len() as Level;
        self.decls.push(Decl::Var(t));
        l
    }

    /// Adds an owned place and returns its level.
    pub fn place(&mut self) -> Level {
        let l = self.decls.len() as Level;
        self.decls.push(Decl::Place);
        l
    }
}

/// An integer literal.
pub fn int(v: i64) -> Expr {
    Expr::Int(v)
}

/// A boolean literal.
pub fn bool_(v: bool) -> Expr {
    Expr::Bool(v)
}

/// A ghost variable.
pub fn var(l: Level) -> Expr {
    Expr::Var(l)
}

/// The opposite of an integer.
pub fn neg(a: Expr) -> Expr {
    Expr::Neg(Box::new(a))
}

/// The sum of two integers.
pub fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(Box::new(a), Box::new(b))
}

/// The difference of two integers.
pub fn sub(a: Expr, b: Expr) -> Expr {
    Expr::Sub(Box::new(a), Box::new(b))
}

/// The product of two integers.
pub fn mul(a: Expr, b: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(b))
}

/// The negation of a boolean.
pub fn not(a: Expr) -> Expr {
    Expr::Not(Box::new(a))
}

/// The conjunction of two booleans.
pub fn and_(a: Expr, b: Expr) -> Expr {
    Expr::And(Box::new(a), Box::new(b))
}

/// The disjunction of two booleans.
pub fn or_(a: Expr, b: Expr) -> Expr {
    Expr::Or(Box::new(a), Box::new(b))
}

/// The proposition that two expressions are equal.
pub fn eq(a: Expr, b: Expr) -> Prop {
    Prop::Eq(Box::new(a), Box::new(b))
}

/// The proposition that the first integer is at most the second.
pub fn le(a: Expr, b: Expr) -> Prop {
    Prop::Le(Box::new(a), Box::new(b))
}

/// The proposition that the first integer is below the second.
pub fn lt(a: Expr, b: Expr) -> Prop {
    Prop::Lt(Box::new(a), Box::new(b))
}

/// The conjunction of two propositions.
pub fn p_and(p: Prop, q: Prop) -> Prop {
    Prop::And(Box::new(p), Box::new(q))
}

/// The implication between two propositions.
pub fn implies(p: Prop, q: Prop) -> Prop {
    Prop::Implies(Box::new(p), Box::new(q))
}

/// An ownership fact about a place.
pub fn own(state: OwnState, place: Level) -> Prop {
    Prop::Own(state, place)
}
