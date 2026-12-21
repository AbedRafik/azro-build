//! The forward fixed-point engine over a trait of domains, with a bound on
//! the number of rounds (item 2 of the brief), and the first domain: the
//! constants and the intervals of the `int` values of a function.
//!
//! Beyond the bound the engine returns [`BoundReached`]: the caller reports
//! UNKNOWN and never guesses. At the head of a loop (a block on a cycle) the
//! engine uses [`Domain::widen`], so that an interval that grows at every
//! round reaches its bound after one round instead of exhausting the budget.

use std::collections::HashMap;

use azro_ir::{BinaryOp, Block, Instruction, Op, UnaryOp, ValueId};

use crate::cfg::Cfg;

/// An abstract domain over the blocks of a function.
pub trait Domain: Clone + PartialEq {
    /// The state of a point that no path from the entry reaches: below every
    /// other state.
    fn bottom() -> Self;
    /// The least upper bound of two states: a sound over-approximation of
    /// the union of the concrete states of both.
    fn join(&self, other: &Self) -> Self;
    /// The upper bound used at the head of a loop: any sound
    /// over-approximation of `join`. The default is `join`.
    fn widen(&self, other: &Self) -> Self {
        self.join(other)
    }

    /// Whether the state is [`Domain::bottom`].
    fn is_bottom(&self) -> bool {
        *self == Self::bottom()
    }
}

/// The bound on the rounds was reached before the states stopped changing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundReached {
    /// The bound that was reached.
    pub rounds: usize,
}

/// Computes the state at the entry of every block by a forward fixed point.
///
/// `transfer` gives the state at the end of a block from the state at its
/// entry; `flow` gives the state that enters a target block from the state
/// at the end of a predecessor, the arguments of the edge and the parameters
/// of the target. The result is `Err` when the states still change after
/// `max_rounds` rounds: the caller must then report UNKNOWN.
pub fn forward_fixpoint<D: Domain>(
    cfg: &Cfg,
    entry: D,
    max_rounds: usize,
    mut transfer: impl FnMut(usize, &D) -> D,
    mut flow: impl FnMut(&D, &[ValueId], &[ValueId]) -> D,
) -> Result<Vec<D>, BoundReached> {
    let n = cfg.block_count;
    let mut state: Vec<D> = (0..n).map(|_| D::bottom()).collect();
    if n > 0 {
        state[0] = entry;
    }
    for _ in 0..max_rounds {
        let mut changed = false;
        for b in 0..n {
            if state[b].is_bottom() {
                continue;
            }
            let out = transfer(b, &state[b]);
            for edge in &cfg.edges[b] {
                let t = edge.target;
                let incoming = flow(&out, &edge.args, &cfg.params[t]);
                let next = if cfg.on_cycle[t] {
                    state[t].widen(&incoming)
                } else {
                    state[t].join(&incoming)
                };
                if next != state[t] {
                    state[t] = next;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(state);
        }
    }
    Err(BoundReached { rounds: max_rounds })
}

/// A closed interval of the values of an `int`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    /// The smallest value.
    pub lo: i64,
    /// The largest value.
    pub hi: i64,
}

impl Interval {
    /// Every value of an `int`.
    pub const FULL: Interval = Interval {
        lo: i64::MIN,
        hi: i64::MAX,
    };

    /// The interval of one value.
    pub const fn constant(c: i64) -> Interval {
        Interval { lo: c, hi: c }
    }

    /// The smallest interval that contains both.
    pub fn join(self, other: Interval) -> Interval {
        Interval {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    /// The interval widened by another: a bound that grows moves to the
    /// extreme of the type.
    pub fn widen(self, other: Interval) -> Interval {
        Interval {
            lo: if other.lo < self.lo {
                i64::MIN
            } else {
                self.lo
            },
            hi: if other.hi > self.hi {
                i64::MAX
            } else {
                self.hi
            },
        }
    }

    /// Whether the interval contains a value.
    pub fn contains(self, v: i64) -> bool {
        self.lo <= v && v <= self.hi
    }

    /// The value, when the interval is one value.
    pub fn constant_value(self) -> Option<i64> {
        if self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }

    /// The interval in the form `[lo, hi]`, with the extremes of the type
    /// named.
    pub fn describe(self) -> String {
        fn end(v: i64) -> String {
            if v == i64::MIN {
                "min".to_owned()
            } else if v == i64::MAX {
                "max".to_owned()
            } else {
                v.to_string()
            }
        }
        format!("[{}, {}]", end(self.lo), end(self.hi))
    }
}

/// The smallest interval of `int` that contains the mathematical range.
fn clamp(lo: i128, hi: i128) -> Interval {
    let lo = lo.max(i128::from(i64::MIN));
    let hi = hi.min(i128::from(i64::MAX));
    Interval {
        lo: lo as i64,
        hi: hi as i64,
    }
}

/// The mathematical range of the result of an integer operation on two
/// intervals, before the wrap modulo 2^64 of the Typed IR. `None` when the
/// operation is not a sum, a difference, or a product with a constant operand.
pub fn arith_range(op: BinaryOp, a: Interval, b: Interval) -> Option<(i128, i128)> {
    let (alo, ahi, blo, bhi) = (
        i128::from(a.lo),
        i128::from(a.hi),
        i128::from(b.lo),
        i128::from(b.hi),
    );
    match op {
        BinaryOp::IAdd => Some((alo + blo, ahi + bhi)),
        BinaryOp::ISub => Some((alo - bhi, ahi - blo)),
        BinaryOp::IMul if a.lo == a.hi => {
            let (x, y) = (alo * blo, alo * bhi);
            Some((x.min(y), x.max(y)))
        }
        BinaryOp::IMul if b.lo == b.hi => {
            let (x, y) = (alo * blo, ahi * blo);
            Some((x.min(y), x.max(y)))
        }
        _ => None,
    }
}

/// The abstract state of a program point: the intervals of the `int` values
/// whose interval the analysis knows. A value without an entry has an
/// unknown value, or is not an `int`. `None` is the unreachable state.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct State(pub Option<HashMap<ValueId, Interval>>);

impl Domain for State {
    fn bottom() -> Self {
        State(None)
    }

    fn join(&self, other: &Self) -> Self {
        State(match (&self.0, &other.0) {
            (None, s) | (s, None) => s.clone(),
            (Some(a), Some(b)) => Some(merged(a, b, Interval::join)),
        })
    }

    fn widen(&self, other: &Self) -> Self {
        State(match (&self.0, &other.0) {
            (None, s) | (s, None) => s.clone(),
            (Some(a), Some(b)) => Some(merged(a, b, Interval::widen)),
        })
    }
}

/// The values whose interval both states know, combined; a value that one
/// state does not know keeps an unknown value.
fn merged(
    a: &HashMap<ValueId, Interval>,
    b: &HashMap<ValueId, Interval>,
    combine: fn(Interval, Interval) -> Interval,
) -> HashMap<ValueId, Interval> {
    a.iter()
        .filter_map(|(v, i)| b.get(v).map(|j| (v.clone(), combine(*i, *j))))
        .collect()
}

/// The state at the entry of a function: no value has a known interval.
pub fn entry_state() -> State {
    State(Some(HashMap::new()))
}

/// The interval of a value, or `None` when it is unknown or the point is
/// unreachable.
pub fn lookup(state: &State, v: &ValueId) -> Option<Interval> {
    state.0.as_ref()?.get(v).copied()
}

/// The interval of the result of an instruction, when the instruction is an
/// integer operation whose operands have intervals.
fn eval(instr: &Instruction, values: &HashMap<ValueId, Interval>) -> Option<Interval> {
    let get = |v: &ValueId| values.get(v).copied();
    match &instr.op {
        Op::ConstInt(c) => Some(Interval::constant(*c)),
        Op::Unary {
            op: UnaryOp::INeg,
            operand,
        } => get(operand).map(|i| clamp(-i128::from(i.hi), -i128::from(i.lo))),
        Op::Unary {
            op: UnaryOp::BNot,
            operand,
        } => get(operand).map(|i| clamp(-i128::from(i.hi) - 1, -i128::from(i.lo) - 1)),
        Op::Binary { op, lhs, rhs } => {
            let (a, b) = (get(lhs)?, get(rhs)?);
            let (lo, hi) = arith_range(*op, a, b)?;
            Some(clamp(lo, hi))
        }
        _ => None,
    }
}

/// The state after an instruction.
pub fn apply(state: &State, instr: &Instruction) -> State {
    let Some(values) = &state.0 else {
        return state.clone();
    };
    let mut next = values.clone();
    if let Some(result) = &instr.result {
        next.remove(result);
        if let Some(interval) = eval(instr, values) {
            next.insert(result.clone(), interval);
        }
    }
    State(Some(next))
}

/// The state at the end of a block from the state at its entry.
pub fn transfer_block(block: &Block, state: &State) -> State {
    block
        .instrs
        .iter()
        .fold(state.clone(), |state, instr| apply(&state, instr))
}

/// The state that enters a block from the state at the end of a predecessor:
/// each parameter of the block receives the interval of its argument.
pub fn flow(state: &State, args: &[ValueId], params: &[ValueId]) -> State {
    let Some(values) = &state.0 else {
        return state.clone();
    };
    let mut next = values.clone();
    for (param, arg) in params.iter().zip(args) {
        next.remove(param);
        if let Some(interval) = values.get(arg) {
            next.insert(param.clone(), *interval);
        }
    }
    State(Some(next))
}
