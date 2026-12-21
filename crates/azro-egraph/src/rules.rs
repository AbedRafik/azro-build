//! The rule table of the pass: the integer rules I01 to I13 and the Boolean
//! rules that section 6 of the research of AZ-0052 recommends, each with the
//! validator that an independent checker applies to one instance of the rule.
//!
//! A rule is a pair of patterns over variables. The pass matches the left
//! pattern in every class of the e-graph and makes the class equal to the
//! class it builds from the right pattern. Each equality it makes is recorded
//! as a [`RuleInstance`]; [`validate`] checks an instance against the patterns
//! of the table and against the classes and the constants of a graph, and
//! never against a statement of the pass.
//!
//! The rules whose statement uses `ishl`, `ishr`, `ifloor_div` or `imod`
//! (I04, I05, I06, I11, I12 and the two shift identities of I08) are not in
//! the table: the research keeps these instructions outside the first subset
//! because they can raise.

use std::fmt;
use std::sync::LazyLock;
use std::time::Instant;

use crate::egraph::{EGraph, Id};
use crate::pass::{Limits, Statistics};
use crate::term::{BinOp, Node, Ty, UnOp, Value};

/// The version of the rule table.
pub const RULE_TABLE_VERSION: u16 = 1;

/// An identifier of the rule table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleId {
    /// `a + b` = `b + a`.
    AddComm,
    /// `(a + b) + c` = `a + (b + c)`.
    AddAssoc,
    /// `a + (b + c)` = `(a + b) + c`.
    AddAssocBack,
    /// `a * b` = `b * a`.
    MulComm,
    /// `(a * b) * c` = `a * (b * c)`.
    MulAssoc,
    /// `a * (b * c)` = `(a * b) * c`.
    MulAssocBack,
    /// `(a + b) * c` = `a * c + b * c`.
    Distribute,
    /// `a * c + b * c` = `(a + b) * c`.
    Factor,
    /// `a ** 0` = `1`.
    PowZero,
    /// `a ** 1` = `a`.
    PowOne,
    /// `a ** 2` = `a * a`.
    PowSquare,
    /// `a ** 3` = `a * a * a`.
    PowCube,
    /// `a - a` = `0`.
    SubSelf,
    /// `a + 0` = `a`.
    AddZero,
    /// `a * 1` = `a`.
    MulOne,
    /// `a * 0` = `0`.
    MulZero,
    /// `-(-a)` = `a`.
    NegNeg,
    /// `~~a` = `a`.
    NotNot,
    /// `a & a` = `a` on two ints.
    AndSelf,
    /// `a ^ a` = `0`.
    XorSelf,
    /// `a | 0` = `a`.
    OrZero,
    /// `a ^ 0` = `a`.
    XorZero,
    /// `a & -1` = `a`.
    AndMinusOne,
    /// `-a` = `a * -1`.
    NegAsMul,
    /// `a * -1` = `-a`.
    MulMinusOne,
    /// `(a + b) - b` = `a`.
    AddSubCancel,
    /// `a < b` = `b > a`.
    LtGt,
    /// `b > a` = `a < b`.
    GtLt,
    /// `a != a` = `false`.
    NeSelf,
    /// `a < a` = `false`.
    LtSelf,
    /// `a and a` = `a`.
    BoolAndSelf,
    /// `a and true` = `a`.
    BoolAndTrue,
    /// `true and a` = `a`.
    BoolTrueAnd,
    /// `a or false` = `a`.
    BoolOrFalse,
    /// `false or a` = `a`.
    BoolFalseOr,
    /// `a xor a` = `false`.
    BoolXorSelf,
    /// `not (a and b)` = `(not a) or (not b)`.
    DeMorganAnd,
    /// `(not a) or (not b)` = `not (a and b)`.
    DeMorganAndBack,
    /// `not (a or b)` = `(not a) and (not b)`.
    DeMorganOr,
    /// `(not a) and (not b)` = `not (a or b)`.
    DeMorganOrBack,
    /// `truthy a` = `a != 0` on an int.
    TruthyInt,
    /// An instruction whose operands are constants is their constant result.
    ConstantFold,
    /// Two instructions of the same family on equal operands are one value.
    CommonSubexpression,
}

impl RuleId {
    /// The identifier of the research: the table of section 6 (`I01` to
    /// `I13`), its paragraph on the booleans (`B`), its rule on `truthy`
    /// (`T`), or its section 2, item 5, for the constant folding (`CF`).
    pub const fn source(self) -> &'static str {
        match self {
            Self::AddComm | Self::AddAssoc | Self::AddAssocBack => "I01",
            Self::MulComm | Self::MulAssoc | Self::MulAssocBack => "I02",
            Self::Distribute | Self::Factor => "I03",
            Self::PowZero | Self::PowOne | Self::PowSquare | Self::PowCube => "I07",
            Self::SubSelf
            | Self::AddZero
            | Self::MulOne
            | Self::MulZero
            | Self::NegNeg
            | Self::NotNot
            | Self::AndSelf
            | Self::XorSelf
            | Self::OrZero
            | Self::XorZero
            | Self::AndMinusOne
            | Self::NegAsMul
            | Self::MulMinusOne => "I08",
            Self::AddSubCancel => "I09",
            Self::LtGt | Self::GtLt | Self::NeSelf | Self::LtSelf => "I10",
            Self::BoolAndSelf
            | Self::BoolAndTrue
            | Self::BoolTrueAnd
            | Self::BoolOrFalse
            | Self::BoolFalseOr
            | Self::BoolXorSelf
            | Self::DeMorganAnd
            | Self::DeMorganAndBack
            | Self::DeMorganOr
            | Self::DeMorganOrBack => "B",
            Self::TruthyInt => "T",
            Self::ConstantFold => "CF",
            Self::CommonSubexpression => "I13",
        }
    }

    /// The rule as the research states it. On the booleans, `not x` is
    /// `x xor true`, the complement of the Boolean ring.
    pub const fn statement(self) -> &'static str {
        match self {
            Self::AddComm => "`a + b` = `b + a`",
            Self::AddAssoc => "`(a + b) + c` = `a + (b + c)`",
            Self::AddAssocBack => "`a + (b + c)` = `(a + b) + c`",
            Self::MulComm => "`a * b` = `b * a`",
            Self::MulAssoc => "`(a * b) * c` = `a * (b * c)`",
            Self::MulAssocBack => "`a * (b * c)` = `(a * b) * c`",
            Self::Distribute => "`(a + b) * c` = `a * c + b * c`",
            Self::Factor => "`a * c + b * c` = `(a + b) * c`",
            Self::PowZero => "`a ** 0` = `1`",
            Self::PowOne => "`a ** 1` = `a`",
            Self::PowSquare => "`a ** 2` = `a * a`",
            Self::PowCube => "`a ** 3` = `a * a * a`",
            Self::SubSelf => "`a - a` = `0`",
            Self::AddZero => "`a + 0` = `a`",
            Self::MulOne => "`a * 1` = `a`",
            Self::MulZero => "`a * 0` = `0`",
            Self::NegNeg => "`-(-a)` = `a`",
            Self::NotNot => "`~~a` = `a`",
            Self::AndSelf => "`a & a` = `a`",
            Self::XorSelf => "`a ^ a` = `0`",
            Self::OrZero => "`a | 0` = `a`",
            Self::XorZero => "`a ^ 0` = `a`",
            Self::AndMinusOne => "`a & -1` = `a`",
            Self::NegAsMul => "`-a` = `a * -1`",
            Self::MulMinusOne => "`a * -1` = `-a`",
            Self::AddSubCancel => "`(a + b) - b` = `a`",
            Self::LtGt => "`a < b` = `b > a`",
            Self::GtLt => "`b > a` = `a < b`",
            Self::NeSelf => "`a != a` = `false`",
            Self::LtSelf => "`a < a` = `false`",
            Self::BoolAndSelf => "`a and a` = `a`",
            Self::BoolAndTrue => "`a and true` = `a`",
            Self::BoolTrueAnd => "`true and a` = `a`",
            Self::BoolOrFalse => "`a or false` = `a`",
            Self::BoolFalseOr => "`false or a` = `a`",
            Self::BoolXorSelf => "`a xor a` = `false`",
            Self::DeMorganAnd => "`not (a and b)` = `(not a) or (not b)`",
            Self::DeMorganAndBack => "`(not a) or (not b)` = `not (a and b)`",
            Self::DeMorganOr => "`not (a or b)` = `(not a) and (not b)`",
            Self::DeMorganOrBack => "`(not a) and (not b)` = `not (a or b)`",
            Self::TruthyInt => "`truthy a` = `a != 0` on an int",
            Self::ConstantFold => {
                "an instruction on constant operands is the constant of its result"
            }
            Self::CommonSubexpression => {
                "two instructions of the same family on equal operands are one value"
            }
        }
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} ({})", self, self.source())
    }
}

/// A pattern over classes: one side of a rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pat {
    /// A variable of the rule, bound to one class.
    Var(u8),
    /// A class that holds the constant.
    ConstInt(i64),
    /// A class that holds the constant.
    ConstBool(bool),
    /// A unary instruction on the pattern.
    Un(UnOp, Box<Pat>),
    /// A binary instruction on the two patterns.
    Bin(BinOp, Box<Pat>, Box<Pat>),
    /// `ipow` on the pattern, with the constant exponent.
    Pow(Box<Pat>, u64),
}

fn v(index: u8) -> Pat {
    Pat::Var(index)
}

fn ci(value: i64) -> Pat {
    Pat::ConstInt(value)
}

fn cb(value: bool) -> Pat {
    Pat::ConstBool(value)
}

fn un(op: UnOp, operand: Pat) -> Pat {
    Pat::Un(op, Box::new(operand))
}

fn bin(op: BinOp, lhs: Pat, rhs: Pat) -> Pat {
    Pat::Bin(op, Box::new(lhs), Box::new(rhs))
}

fn pow(base: Pat, exponent: u64) -> Pat {
    Pat::Pow(Box::new(base), exponent)
}

/// The complement of the Boolean ring: `not x`.
fn not(operand: Pat) -> Pat {
    bin(BinOp::BXor, operand, cb(true))
}

/// One entry of the rule table: the patterns of a rule and the type of the
/// class it applies to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    /// The identifier of the rule.
    pub id: RuleId,
    /// The type of the class the left pattern is matched in.
    pub ty: Ty,
    /// The left side.
    pub left: Pat,
    /// The right side.
    pub right: Pat,
}

static TABLE: LazyLock<Vec<Rule>> = LazyLock::new(|| {
    use BinOp::*;
    use RuleId::*;
    use Ty::{Bool, Int};
    vec![
        rule(AddComm, Int, bin(IAdd, v(0), v(1)), bin(IAdd, v(1), v(0))),
        rule(
            AddAssoc,
            Int,
            bin(IAdd, bin(IAdd, v(0), v(1)), v(2)),
            bin(IAdd, v(0), bin(IAdd, v(1), v(2))),
        ),
        rule(
            AddAssocBack,
            Int,
            bin(IAdd, v(0), bin(IAdd, v(1), v(2))),
            bin(IAdd, bin(IAdd, v(0), v(1)), v(2)),
        ),
        rule(MulComm, Int, bin(IMul, v(0), v(1)), bin(IMul, v(1), v(0))),
        rule(
            MulAssoc,
            Int,
            bin(IMul, bin(IMul, v(0), v(1)), v(2)),
            bin(IMul, v(0), bin(IMul, v(1), v(2))),
        ),
        rule(
            MulAssocBack,
            Int,
            bin(IMul, v(0), bin(IMul, v(1), v(2))),
            bin(IMul, bin(IMul, v(0), v(1)), v(2)),
        ),
        rule(
            Distribute,
            Int,
            bin(IMul, bin(IAdd, v(0), v(1)), v(2)),
            bin(IAdd, bin(IMul, v(0), v(2)), bin(IMul, v(1), v(2))),
        ),
        rule(
            Factor,
            Int,
            bin(IAdd, bin(IMul, v(0), v(2)), bin(IMul, v(1), v(2))),
            bin(IMul, bin(IAdd, v(0), v(1)), v(2)),
        ),
        rule(PowZero, Int, pow(v(0), 0), ci(1)),
        rule(PowOne, Int, pow(v(0), 1), v(0)),
        rule(PowSquare, Int, pow(v(0), 2), bin(IMul, v(0), v(0))),
        rule(
            PowCube,
            Int,
            pow(v(0), 3),
            bin(IMul, bin(IMul, v(0), v(0)), v(0)),
        ),
        rule(SubSelf, Int, bin(ISub, v(0), v(0)), ci(0)),
        rule(AddZero, Int, bin(IAdd, v(0), ci(0)), v(0)),
        rule(MulOne, Int, bin(IMul, v(0), ci(1)), v(0)),
        rule(MulZero, Int, bin(IMul, v(0), ci(0)), ci(0)),
        rule(NegNeg, Int, un(UnOp::INeg, un(UnOp::INeg, v(0))), v(0)),
        rule(NotNot, Int, un(UnOp::BNot, un(UnOp::BNot, v(0))), v(0)),
        rule(AndSelf, Int, bin(BAnd, v(0), v(0)), v(0)),
        rule(XorSelf, Int, bin(BXor, v(0), v(0)), ci(0)),
        rule(OrZero, Int, bin(BOr, v(0), ci(0)), v(0)),
        rule(XorZero, Int, bin(BXor, v(0), ci(0)), v(0)),
        rule(AndMinusOne, Int, bin(BAnd, v(0), ci(-1)), v(0)),
        rule(NegAsMul, Int, un(UnOp::INeg, v(0)), bin(IMul, v(0), ci(-1))),
        rule(
            MulMinusOne,
            Int,
            bin(IMul, v(0), ci(-1)),
            un(UnOp::INeg, v(0)),
        ),
        rule(
            AddSubCancel,
            Int,
            bin(ISub, bin(IAdd, v(0), v(1)), v(1)),
            v(0),
        ),
        rule(LtGt, Bool, bin(ILt, v(0), v(1)), bin(IGt, v(1), v(0))),
        rule(GtLt, Bool, bin(IGt, v(1), v(0)), bin(ILt, v(0), v(1))),
        rule(NeSelf, Bool, bin(INe, v(0), v(0)), cb(false)),
        rule(LtSelf, Bool, bin(ILt, v(0), v(0)), cb(false)),
        rule(BoolAndSelf, Bool, bin(BAnd, v(0), v(0)), v(0)),
        rule(BoolAndTrue, Bool, bin(BAnd, v(0), cb(true)), v(0)),
        rule(BoolTrueAnd, Bool, bin(BAnd, cb(true), v(0)), v(0)),
        rule(BoolOrFalse, Bool, bin(BOr, v(0), cb(false)), v(0)),
        rule(BoolFalseOr, Bool, bin(BOr, cb(false), v(0)), v(0)),
        rule(BoolXorSelf, Bool, bin(BXor, v(0), v(0)), cb(false)),
        rule(
            DeMorganAnd,
            Bool,
            not(bin(BAnd, v(0), v(1))),
            bin(BOr, not(v(0)), not(v(1))),
        ),
        rule(
            DeMorganAndBack,
            Bool,
            bin(BOr, not(v(0)), not(v(1))),
            not(bin(BAnd, v(0), v(1))),
        ),
        rule(
            DeMorganOr,
            Bool,
            not(bin(BOr, v(0), v(1))),
            bin(BAnd, not(v(0)), not(v(1))),
        ),
        rule(
            DeMorganOrBack,
            Bool,
            bin(BAnd, not(v(0)), not(v(1))),
            not(bin(BOr, v(0), v(1))),
        ),
        rule(
            TruthyInt,
            Bool,
            un(UnOp::Truthy, v(0)),
            bin(INe, v(0), ci(0)),
        ),
    ]
});

fn rule(id: RuleId, ty: Ty, left: Pat, right: Pat) -> Rule {
    Rule {
        id,
        ty,
        left,
        right,
    }
}

/// The rule table, in the order the pass applies its rules.
pub fn table() -> &'static [Rule] {
    &TABLE
}

/// The number of variables of a pattern.
pub fn var_count(pat: &Pat) -> usize {
    match pat {
        Pat::Var(index) => usize::from(*index) + 1,
        Pat::ConstInt(_) | Pat::ConstBool(_) => 0,
        Pat::Un(_, operand) => var_count(operand),
        Pat::Bin(_, lhs, rhs) => var_count(lhs).max(var_count(rhs)),
        Pat::Pow(base, _) => var_count(base),
    }
}

/// The node of a constant.
pub fn node_of_value(value: Value) -> Node<Id> {
    match value {
        Value::Int(v) => Node::ConstInt(v),
        Value::Bool(v) => Node::ConstBool(v),
    }
}

/// One way a pattern matches a class.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Match {
    /// The class of each variable, by index.
    pub vars: Vec<Option<Id>>,
    /// The e-nodes of the pattern that are instructions, in pre-order.
    pub nodes: Vec<Node<Id>>,
}

/// The class a pattern builds on given variables, and the e-node of its root
/// when the root is an instruction or a constant.
pub type Built = (Id, Option<Node<Id>>);

fn match_pat(graph: &EGraph, pat: &Pat, class: Id, partial: Match, out: &mut Vec<Match>) {
    match pat {
        Pat::Var(index) => match partial.vars[usize::from(*index)] {
            Some(held) if held != class => {}
            _ => {
                let mut found = partial;
                found.vars[usize::from(*index)] = Some(class);
                out.push(found);
            }
        },
        Pat::ConstInt(value) => {
            if graph.constant(class) == Some(Value::Int(*value)) {
                out.push(partial);
            }
        }
        Pat::ConstBool(value) => {
            if graph.constant(class) == Some(Value::Bool(*value)) {
                out.push(partial);
            }
        }
        Pat::Un(op, operand) => {
            for &node_id in graph.members(class) {
                if let Node::Unary {
                    op: found,
                    operand: arg,
                } = graph.canonical_node(node_id)
                    && found == *op
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::Unary {
                        op: *op,
                        operand: arg,
                    });
                    match_pat(graph, operand, graph.find(arg), next, out);
                }
            }
        }
        Pat::Bin(op, lhs, rhs) => {
            for &node_id in graph.members(class) {
                if let Node::Binary {
                    op: found,
                    lhs: left,
                    rhs: right,
                } = graph.canonical_node(node_id)
                    && found == *op
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::Binary {
                        op: *op,
                        lhs: left,
                        rhs: right,
                    });
                    let mut lefts = Vec::new();
                    match_pat(graph, lhs, graph.find(left), next, &mut lefts);
                    for left_match in lefts {
                        match_pat(graph, rhs, graph.find(right), left_match, out);
                    }
                }
            }
        }
        Pat::Pow(base, exponent) => {
            for &node_id in graph.members(class) {
                if let Node::IPow {
                    base: arg,
                    exponent: found,
                } = graph.canonical_node(node_id)
                    && found == *exponent
                {
                    let mut next = partial.clone();
                    next.nodes.push(Node::IPow {
                        base: arg,
                        exponent: found,
                    });
                    match_pat(graph, base, graph.find(arg), next, out);
                }
            }
        }
    }
}

/// Every way the pattern matches the class.
pub fn matches(graph: &EGraph, pat: &Pat, class: Id) -> Vec<Match> {
    let mut found = Vec::new();
    let partial = Match {
        vars: vec![None; var_count(pat)],
        nodes: Vec::new(),
    };
    match_pat(graph, pat, graph.find(class), partial, &mut found);
    found
}

/// Builds a pattern on the classes of its variables. `mk` adds an e-node to
/// a graph and returns its class; an instruction is built after its operands.
fn realize<E>(
    pat: &Pat,
    vars: &[Id],
    mk: &mut impl FnMut(Node<Id>) -> Result<Id, E>,
) -> Result<Built, E> {
    Ok(match pat {
        Pat::Var(index) => (vars[usize::from(*index)], None),
        Pat::ConstInt(value) => {
            let node = Node::ConstInt(*value);
            (mk(node)?, Some(node))
        }
        Pat::ConstBool(value) => {
            let node = Node::ConstBool(*value);
            (mk(node)?, Some(node))
        }
        Pat::Un(op, operand) => {
            let operand = realize(operand, vars, mk)?.0;
            let node = Node::Unary { op: *op, operand };
            (mk(node)?, Some(node))
        }
        Pat::Bin(op, lhs, rhs) => {
            let lhs = realize(lhs, vars, mk)?.0;
            let rhs = realize(rhs, vars, mk)?.0;
            let node = Node::Binary { op: *op, lhs, rhs };
            (mk(node)?, Some(node))
        }
        Pat::Pow(base, exponent) => {
            let base = realize(base, vars, mk)?.0;
            let node = Node::IPow {
                base,
                exponent: *exponent,
            };
            (mk(node)?, Some(node))
        }
    })
}

/// What a validator reads to check an instance: the classes and the constants
/// of the graph of the checker, never a statement of the pass.
pub trait ClassLookup {
    /// The e-node with its operands replaced by their canonical classes.
    fn canonicalize(&self, node: Node<Id>) -> Node<Id>;
    /// The class that holds the e-node, when the graph holds it.
    fn class_of(&self, node: &Node<Id>) -> Option<Id>;
    /// The constant a class holds, when one of its e-nodes is a constant.
    fn constant_of(&self, class: Id) -> Option<Value>;
}

impl ClassLookup for EGraph {
    fn canonicalize(&self, node: Node<Id>) -> Node<Id> {
        EGraph::canonicalize(self, node)
    }

    fn class_of(&self, node: &Node<Id>) -> Option<Id> {
        EGraph::class_of(self, node)
    }

    fn constant_of(&self, class: Id) -> Option<Value> {
        self.constant(class)
    }
}

/// The constant of an instruction whose operands are all constants.
pub fn fold(node: Node<Id>, lookup: &dyn ClassLookup) -> Option<Value> {
    let constant = |class: Id| lookup.constant_of(class);
    match node {
        Node::Unary { op, operand } => op.eval(constant(operand)?),
        Node::Binary { op, lhs, rhs } => op.eval(constant(lhs)?, constant(rhs)?),
        Node::IPow { base, exponent } => match constant(base)? {
            Value::Int(base) => Some(Value::Int(crate::term::wrapping_pow(base, exponent))),
            Value::Bool(_) => None,
        },
        Node::ConstInt(_) | Node::ConstBool(_) | Node::Input(_) => None,
    }
}

/// One application of a rule: the e-nodes the left side matched, and the
/// e-node built for the right side (`None` when the right side is a variable
/// of the rule).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleInstance {
    /// The rule.
    pub rule: RuleId,
    /// The e-nodes the left side matched, in pre-order.
    pub matched: Vec<Node<Id>>,
    /// The e-node of the right side.
    pub built: Option<Node<Id>>,
}

impl RuleInstance {
    /// The instance with its e-nodes canonical.
    pub fn canonicalized(&self, lookup: &dyn ClassLookup) -> Self {
        Self {
            rule: self.rule,
            matched: self
                .matched
                .iter()
                .map(|node| lookup.canonicalize(*node))
                .collect(),
            built: self.built.map(|node| lookup.canonicalize(node)),
        }
    }
}

/// Why an instance is not an instance of its rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Invalid {
    /// An e-node of the instance is not in the graph of the checker.
    UnknownNode,
    /// The e-nodes of the left side do not have the shape of the rule.
    Shape,
    /// A class that the rule needs to hold a constant does not.
    Constant,
    /// The e-node of the right side is not the one the rule builds.
    Built,
    /// The two sides of the instance are not in one class.
    NotEqual,
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Self::UnknownNode => "an e-node of the instance is not in the graph",
            Self::Shape => "the left side does not have the shape of the rule",
            Self::Constant => "a class the rule needs as a constant is not one",
            Self::Built => "the right side is not the one the rule builds",
            Self::NotEqual => "the two sides are not in one class",
        };
        f.write_str(text)
    }
}

fn destructure(
    pat: &Pat,
    class: Id,
    matched: &[Node<Id>],
    pos: &mut usize,
    vars: &mut [Option<Id>],
    lookup: &dyn ClassLookup,
) -> Result<(), Invalid> {
    match pat {
        Pat::Var(index) => {
            let slot = vars.get_mut(usize::from(*index)).ok_or(Invalid::Shape)?;
            match *slot {
                Some(held) if held != class => Err(Invalid::Shape),
                _ => {
                    *slot = Some(class);
                    Ok(())
                }
            }
        }
        Pat::ConstInt(value) => {
            if lookup.constant_of(class) == Some(Value::Int(*value)) {
                Ok(())
            } else {
                Err(Invalid::Constant)
            }
        }
        Pat::ConstBool(value) => {
            if lookup.constant_of(class) == Some(Value::Bool(*value)) {
                Ok(())
            } else {
                Err(Invalid::Constant)
            }
        }
        Pat::Un(op, operand) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::Unary {
                op: found,
                operand: arg,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *op || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(operand, arg, matched, pos, vars, lookup)
        }
        Pat::Bin(op, lhs, rhs) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::Binary {
                op: found,
                lhs: left,
                rhs: right,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *op || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(lhs, left, matched, pos, vars, lookup)?;
            destructure(rhs, right, matched, pos, vars, lookup)
        }
        Pat::Pow(base, exponent) => {
            let node = *matched.get(*pos).ok_or(Invalid::Shape)?;
            *pos += 1;
            let Node::IPow {
                base: arg,
                exponent: found,
            } = node
            else {
                return Err(Invalid::Shape);
            };
            if found != *exponent || lookup.class_of(&node) != Some(class) {
                return Err(Invalid::Shape);
            }
            destructure(base, arg, matched, pos, vars, lookup)
        }
    }
}

fn validate_fold(instance: &RuleInstance, lookup: &dyn ClassLookup) -> Result<(), Invalid> {
    let [node] = instance.matched.as_slice() else {
        return Err(Invalid::Shape);
    };
    let node = lookup.canonicalize(*node);
    let built = instance.built.map(|node| lookup.canonicalize(node));
    let class = lookup.class_of(&node).ok_or(Invalid::UnknownNode)?;
    let value = fold(node, lookup).ok_or(Invalid::Constant)?;
    let expected = node_of_value(value);
    if built != Some(expected) {
        return Err(Invalid::Built);
    }
    if lookup.class_of(&expected) != Some(class) {
        return Err(Invalid::NotEqual);
    }
    Ok(())
}

/// Checks that an instance is an instance of its rule: the e-nodes of its
/// left side have the shape of the left pattern and are tied together as the
/// pattern ties them, the classes the pattern needs as constants hold them,
/// and its right side is the e-node the right pattern builds on the same
/// variables, in the same class as the left side.
pub fn validate(instance: &RuleInstance, lookup: &dyn ClassLookup) -> Result<(), Invalid> {
    if instance.rule == RuleId::ConstantFold {
        return validate_fold(instance, lookup);
    }
    let rule = table()
        .iter()
        .find(|rule| rule.id == instance.rule)
        .ok_or(Invalid::Shape)?;
    let matched: Vec<Node<Id>> = instance
        .matched
        .iter()
        .map(|node| lookup.canonicalize(*node))
        .collect();
    let built = instance.built.map(|node| lookup.canonicalize(node));
    let first = *matched.first().ok_or(Invalid::Shape)?;
    let root = lookup.class_of(&first).ok_or(Invalid::UnknownNode)?;
    let mut vars = vec![None; var_count(&rule.left)];
    let mut pos = 0;
    destructure(&rule.left, root, &matched, &mut pos, &mut vars, lookup)?;
    if pos != matched.len() {
        return Err(Invalid::Shape);
    }
    let vars: Vec<Id> = vars
        .into_iter()
        .collect::<Option<Vec<Id>>>()
        .ok_or(Invalid::Shape)?;
    let mut mk = |node: Node<Id>| lookup.class_of(&node).ok_or(Invalid::UnknownNode);
    let (expected_root, expected_built) = realize(&rule.right, &vars, &mut mk)?;
    if built != expected_built || expected_root != root {
        return Err(Invalid::Built);
    }
    if let Some(node) = built
        && lookup.class_of(&node) != Some(root)
    {
        return Err(Invalid::NotEqual);
    }
    Ok(())
}

/// Why a round stopped before its end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Abort {
    /// The graph holds more e-nodes than the limit.
    Nodes,
    /// The accounting of the graph exceeds the limit of memory.
    Memory,
    /// The time limit passed.
    Time,
}

fn check_time(deadline: Option<Instant>) -> Result<(), Abort> {
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return Err(Abort::Time);
    }
    Ok(())
}

fn check_size(graph: &EGraph, limits: &Limits, stats: &mut Statistics) -> Result<(), Abort> {
    if graph.len() > limits.max_nodes {
        return Err(Abort::Nodes);
    }
    let bytes = graph.accounted_bytes();
    if bytes > stats.peak_bytes {
        stats.peak_bytes = bytes;
    }
    if bytes > limits.max_memory_bytes {
        return Err(Abort::Memory);
    }
    Ok(())
}

fn fold_constants(
    graph: &mut EGraph,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<(), Abort> {
    for node_id in 0..graph.len() {
        let node = graph.canonical_node(node_id);
        let Some(value) = fold(node, graph) else {
            continue;
        };
        check_time(deadline)?;
        let constant = node_of_value(value);
        let (constant_id, is_new) = graph.add(constant);
        if is_new {
            stats.nodes_added += 1;
            check_size(graph, limits, stats)?;
        }
        let class = graph.class_of_node(node_id);
        if graph.union(class, graph.class_of_node(constant_id)) {
            stats.applications += 1;
            witness.push(RuleInstance {
                rule: RuleId::ConstantFold,
                matched: vec![node],
                built: Some(constant),
            });
        }
    }
    graph.rebuild();
    Ok(())
}

fn apply_rule(
    graph: &mut EGraph,
    rule: &Rule,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<(), Abort> {
    let mut class = 0;
    while class < graph.class_slots() {
        if !graph.is_canonical(class) || graph.class_ty(class) != rule.ty {
            class += 1;
            continue;
        }
        for found in matches(graph, &rule.left, class) {
            check_time(deadline)?;
            let vars: Vec<Id> = found.vars.iter().flatten().copied().collect();
            if vars.len() != found.vars.len() {
                class += 1;
                continue;
            }
            let mut mk = |node: Node<Id>| -> Result<Id, Abort> {
                let (node_id, is_new) = graph.add(node);
                if is_new {
                    stats.nodes_added += 1;
                    check_size(graph, limits, stats)?;
                }
                Ok(graph.class_of_node(node_id))
            };
            let (root, built) = realize(&rule.right, &vars, &mut mk)?;
            if graph.union(class, root) {
                stats.applications += 1;
                witness.push(RuleInstance {
                    rule: rule.id,
                    matched: found.nodes.clone(),
                    built,
                });
            }
        }
        class += 1;
    }
    graph.rebuild();
    Ok(())
}

/// Runs one round: the constant folding, then every rule of the table in the
/// order of the table, each followed by a rebuild. Returns whether the round
/// changed the graph. A limit that is reached ends the round with the error;
/// the caller then keeps the graph of the last complete round.
pub fn run_round(
    graph: &mut EGraph,
    limits: &Limits,
    deadline: Option<Instant>,
    stats: &mut Statistics,
    witness: &mut Vec<RuleInstance>,
) -> Result<bool, Abort> {
    let nodes_before = graph.len();
    let applications_before = stats.applications;
    fold_constants(graph, limits, deadline, stats, witness)?;
    for rule in table() {
        apply_rule(graph, rule, limits, deadline, stats, witness)?;
    }
    Ok(graph.len() != nodes_before || stats.applications != applications_before)
}
