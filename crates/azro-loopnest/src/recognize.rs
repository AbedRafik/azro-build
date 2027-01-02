//! The recognition of a loop nest in the blocks of a function of the Typed IR.
//!
//! The Typed IR of slice 0 has no loop instruction and no element access: a
//! `while` loop is a header block with a `br`, a latch that jumps back and the
//! counters carried by block parameters (`TYPED_IR.md`, section 4.9). The
//! recognition reads that shape and builds a [`Nest`] from it, or a [`Refusal`]
//! that names the block and the reason. A refusal is a value: nothing here
//! panics on a program.
//!
//! # The canonical shape
//!
//! ```text
//! P:            jump H0(i0, s0)                 the preheader (one edge from outside)
//! H0(i, s):     %c = ilt %i, %n ; br %c, H1(j0, i, s), E(i, s)
//! H1(j, i, s):  %c = ilt %j, %n ; br %c, B0(i, j, s), L0(i, s)
//! B0(i, j, s):  ... pure arithmetic ...
//! B1(i, j, s):  %j2 = iadd %j, 1 ; %s2 = ... ; jump H1(j2, i, s2)
//! L0(i, s):     %i2 = iadd %i, 1 ; jump H0(i2, s)
//! E(i, s):      ret %s                         the exit
//! ```
//!
//! The headers nest perfectly: the true edge of a header enters the next
//! header or the first body block; its false edge enters the latch of the
//! outer loop, or the exit for the outermost header. The body is a chain of
//! blocks that end with a `jump`; the last one is the latch of the innermost
//! loop. A header has two predecessors and every other block of the nest has
//! one; no block leaves the nest except the outermost header.
//!
//! The sketch repeats a name from one block to the next one (`i`, `s`). In a
//! function of the Typed IR every value has one name: the argument of an edge
//! is the name the block before defines and the parameter is a new name, and
//! the recognition follows the edges to find the root a value carries.
//!
//! # What becomes a [`Nest`]
//!
//! * A counter is a header parameter of type `int` whose latch argument is the
//!   counter plus a positive constant; it starts at the argument of its entry
//!   edge and its condition compares it with an affine expression from above
//!   (`i < e`, `i <= e`, `e > i`, `e >= i`). A step that is not a constant is
//!   refused.
//! * A scalar accumulator is a parameter of the outermost header of type `int`
//!   or `float` that the innermost latch updates with an expression. It
//!   becomes a list of one element: the statement is `S[0] = expression`,
//!   where a read of `S[0]` is the parameter itself.
//! * A parameter is an `int` value defined before the nest.
//!
//! A flat list of the language cannot be recognized today: the Typed IR has no
//! family that reads or writes an element (`TYPED_IR.md`, tables 4.1 to 4.11)
//! and a `call` is refused. Every other instruction of the nest is refused with
//! its family: a call, a print, a dynamic operation, a slot access, an
//! instruction that may raise, or an operation the subset does not model.

use std::collections::{HashMap, HashSet};

use azro_ir::{BinaryOp, Function, Label, Op, SourceLoc, Terminator, Type, UnaryOp, ValueId};

use crate::affine::Affine;
use crate::nest::{Base, Elem, Expr, FloatOp, IntOp, Loop, Nest, Stmt};
use crate::{Limits, OutOfSubset, Refused};

/// Where the value of a parameter of the nest comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamValue {
    /// An `int` value defined before the nest.
    Ir(ValueId),
    /// A constant of the recognition: the length of a scalar.
    Const(i64),
}

/// What a parameter of the outermost header carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Root {
    /// The counter of the loop `level`.
    Counter {
        /// The loop.
        level: usize,
    },
    /// The scalar accumulator that is the list `base` of the nest.
    Scalar {
        /// The list.
        base: usize,
    },
}

/// A nest recognized in a function, with what the emission needs.
#[derive(Debug, Clone, PartialEq)]
pub struct Recognized {
    /// The nest.
    pub nest: Nest,
    /// The outermost header.
    pub header: Label,
    /// The block whose edge enters the header from outside the nest.
    pub preheader: Label,
    /// The block the outermost header leaves to.
    pub exit: Label,
    /// The blocks of the nest.
    pub blocks: Vec<Label>,
    /// For each parameter of the outermost header, what it carries.
    pub roots: Vec<Root>,
    /// For each parameter of the outermost header, the argument of the edge of
    /// the preheader: the first value of a counter or of a scalar.
    pub init: Vec<ValueId>,
    /// The arguments of the false edge of the outermost header, for each
    /// parameter of the exit block: the values that leave the nest.
    pub exit_args: Vec<ValueId>,
    /// For each parameter of the nest, its value before the nest.
    pub params: Vec<ParamValue>,
    /// The location of the `br` of the outermost header.
    pub header_loc: SourceLoc,
    /// The location of the `jump` of the innermost latch.
    pub body_loc: SourceLoc,
}

/// Why a nest is not recognized.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason {
    /// A `call` or a `dyn.call` in the nest.
    Call {
        /// The block.
        block: Label,
        /// The index of the instruction in the block.
        index: usize,
    },
    /// A `print` in the nest.
    Print {
        /// The block.
        block: Label,
        /// The index of the instruction.
        index: usize,
    },
    /// A box, an unbox, a kind test or a dynamic operation in the nest.
    Dynamic {
        /// The block.
        block: Label,
        /// The index of the instruction.
        index: usize,
    },
    /// A load or a store of a slot in the nest.
    Slot {
        /// The block.
        block: Label,
        /// The index of the instruction.
        index: usize,
    },
    /// An instruction that may raise: a division, a remainder, a shift or a
    /// power.
    MayRaise {
        /// The block.
        block: Label,
        /// The index of the instruction.
        index: usize,
    },
    /// An operation the subset does not model: a conversion, a boolean or a
    /// string operation, `fneg`, `bnot`.
    Unsupported {
        /// The block.
        block: Label,
        /// The index of the instruction.
        index: usize,
    },
    /// A value of a type the subset does not admit where an `int` or a
    /// `float` is needed.
    Type {
        /// The block.
        block: Label,
        /// The index of the instruction, or the depth of the loop for a bound.
        index: usize,
    },
    /// The first value of a counter is not an affine expression of the outer
    /// counters and of the parameters.
    NonAffineStart {
        /// The header of the loop.
        block: Label,
    },
    /// The condition of the header is not a comparison of its counter with an
    /// affine expression from above.
    Condition {
        /// The header.
        block: Label,
    },
    /// A value carried by the headers that is neither a counter nor an `int`
    /// or `float` scalar, that no latch updates, or that two latches update.
    Carried {
        /// The header.
        block: Label,
        /// The value.
        value: ValueId,
    },
    /// The step of a counter is not a positive constant.
    Step {
        /// The latch.
        block: Label,
        /// The counter.
        value: ValueId,
    },
    /// A scalar is updated in the latch of an outer loop: the loops are not
    /// perfectly nested.
    OuterUpdate {
        /// The latch.
        block: Label,
    },
    /// The blocks do not have the canonical shape.
    Shape {
        /// The first block that breaks it.
        block: Label,
    },
    /// The nest is outside the bounds of [`Limits`].
    OutOfSubset(OutOfSubset),
}

/// A nest that the recognition refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    /// The outermost header of the nest.
    pub header: Label,
    /// Why.
    pub reason: Reason,
}

/// The result of the recognition on a function: one entry for each outermost
/// loop nest, in the order of the blocks.
pub fn recognize(function: &Function, limits: &Limits) -> Vec<Result<Recognized, Refusal>> {
    let cfg = Cfg::of(function);
    let mut out = Vec::new();
    for b in 0..function.blocks.len() {
        if !cfg.reachable[b] || !cfg.is_header(b) || cfg.enclosing_header(b).is_some() {
            continue;
        }
        let header = cfg.labels[b].clone();
        let mut recognizer = Recognizer {
            function,
            cfg: &cfg,
            limits,
            def: HashMap::new(),
            symbols: HashMap::new(),
            params: Vec::new(),
            bases: Vec::new(),
            defined_at: Vec::new(),
            kinds: Vec::new(),
        };
        recognizer.index_definitions();
        out.push(
            match recognizer
                .nest(b)
                .and_then(|recognized| match recognized.nest.check(limits) {
                    Ok(()) => Ok(recognized),
                    Err(Refused::OutOfSubset(reason)) => Err(Reason::OutOfSubset(reason)),
                    Err(_) => unreachable!("Nest::check returns only OutOfSubset"),
                }) {
                Ok(recognized) => Ok(recognized),
                Err(reason) => Err(Refusal { header, reason }),
            },
        );
    }
    out
}

/// The control-flow graph of a function with its dominators.
struct Cfg {
    index: HashMap<Label, usize>,
    labels: Vec<Label>,
    preds: Vec<Vec<usize>>,
    succs: Vec<Vec<usize>>,
    doms: Vec<HashSet<usize>>,
    reachable: Vec<bool>,
}

impl Cfg {
    fn of(function: &Function) -> Cfg {
        let index: HashMap<Label, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(b, block)| (block.label.clone(), b))
            .collect();
        let n = function.blocks.len();
        let mut preds = vec![Vec::new(); n];
        let mut succs = vec![Vec::new(); n];
        for (b, block) in function.blocks.iter().enumerate() {
            for target in targets(&block.term) {
                if let Some(&t) = index.get(target) {
                    succs[b].push(t);
                    preds[t].push(b);
                }
            }
        }
        let mut reachable = vec![false; n];
        let mut stack = vec![0];
        while let Some(b) = stack.pop() {
            if !reachable[b] {
                reachable[b] = true;
                stack.extend(succs[b].iter().copied());
            }
        }
        let all: HashSet<usize> = (0..n).filter(|b| reachable[*b]).collect();
        let mut doms: Vec<HashSet<usize>> = (0..n)
            .map(|b| {
                if b == 0 {
                    HashSet::from([0])
                } else {
                    all.clone()
                }
            })
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for b in 1..n {
                if !reachable[b] {
                    continue;
                }
                let mut new: Option<HashSet<usize>> = None;
                for &p in &preds[b] {
                    if !reachable[p] {
                        continue;
                    }
                    new = Some(match new {
                        None => doms[p].clone(),
                        Some(set) => set.intersection(&doms[p]).copied().collect(),
                    });
                }
                if let Some(mut set) = new {
                    set.insert(b);
                    if set != doms[b] {
                        doms[b] = set;
                        changed = true;
                    }
                }
            }
        }
        Cfg {
            index,
            labels: function.blocks.iter().map(|b| b.label.clone()).collect(),
            preds,
            succs,
            doms,
            reachable,
        }
    }

    /// Whether `b` is the header of a loop: a predecessor of `b` that `b`
    /// dominates ends a back edge.
    fn is_header(&self, b: usize) -> bool {
        self.reachable[b] && self.preds[b].iter().any(|&p| self.dominates(b, p))
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        self.doms[b].contains(&a)
    }

    /// The natural loop of the header `h`: the blocks that reach a latch of
    /// `h` without passing through `h`.
    fn natural_loop(&self, h: usize) -> HashSet<usize> {
        let mut blocks = HashSet::from([h]);
        let mut stack: Vec<usize> = self.preds[h]
            .iter()
            .copied()
            .filter(|&p| self.dominates(h, p))
            .collect();
        while let Some(b) = stack.pop() {
            if blocks.insert(b) {
                stack.extend(self.preds[b].iter().copied());
            }
        }
        blocks
    }

    /// The header whose natural loop contains `b`, when one does.
    fn enclosing_header(&self, b: usize) -> Option<usize> {
        (0..self.labels.len())
            .find(|&h| h != b && self.is_header(h) && self.natural_loop(h).contains(&b))
    }
}

/// The labels a terminator may reach.
fn targets(term: &Terminator) -> Vec<&Label> {
    match term {
        Terminator::Jump { target, .. } => vec![target],
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![&then_edge.target, &else_edge.target],
        _ => Vec::new(),
    }
}

/// The arguments of the edge from `from` to `to`, when it exists.
fn edge_args(function: &Function, from: usize, to: usize) -> Option<Vec<ValueId>> {
    match &function.blocks[from].term {
        Terminator::Jump { target, args, .. } if function.blocks[to].label == *target => {
            Some(args.clone())
        }
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => {
            if then_edge.target == function.blocks[to].label {
                Some(then_edge.args.clone())
            } else if else_edge.target == function.blocks[to].label {
                Some(else_edge.args.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn br_loc(term: &Terminator) -> SourceLoc {
    match term {
        Terminator::Br { loc, .. } | Terminator::Jump { loc, .. } => *loc,
        _ => SourceLoc::new(1, 1),
    }
}

/// The definition of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Def {
    /// A parameter of the block.
    Param(usize, usize),
    /// A parameter of the function.
    FunctionParam(usize),
    Instr(usize, usize),
}

/// A value resolved at a block of the nest.
#[derive(Debug, Clone, PartialEq)]
enum Resolved {
    /// A parameter of a header.
    Root(usize),
    /// An integer constant.
    Const(i64),
    /// An instruction of the nest.
    Instr(usize, usize),
    /// A value defined before the nest.
    External(ValueId),
}

/// The update of a root in a latch.
#[derive(Debug, Clone, PartialEq)]
enum Update {
    /// An integer expression.
    Int(Expr),
    /// A float expression.
    Float(Expr),
}

/// The kind of a root during the classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Unknown,
    Counter(usize),
    Scalar(usize),
}

/// The canonical shape of a nest, found by [`Recognizer::nest`].
struct Shape<'a> {
    /// The blocks of the nest.
    blocks: &'a [usize],
    /// The headers, from the outermost one.
    headers: &'a [usize],
    /// The false edge of each header and the latch of each loop.
    done: &'a [usize],
    /// The latch of the innermost loop.
    innermost_latch: usize,
    /// The blocks of the nest, as a set.
    nest: &'a HashSet<usize>,
}

struct Recognizer<'a> {
    function: &'a Function,
    cfg: &'a Cfg,
    limits: &'a Limits,
    def: HashMap<ValueId, Def>,
    symbols: HashMap<(usize, usize), usize>,
    params: Vec<ParamValue>,
    bases: Vec<Elem>,
    /// For each root: the header that defines it and its entry argument.
    defined_at: Vec<(usize, ValueId)>,
    kinds: Vec<Kind>,
}

impl<'a> Recognizer<'a> {
    fn index_definitions(&mut self) {
        for (i, param) in self.function.params.iter().enumerate() {
            self.def.insert(param.name.clone(), Def::FunctionParam(i));
        }
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (i, param) in block.params.iter().enumerate() {
                self.def.insert(param.name.clone(), Def::Param(b, i));
            }
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Some(result) = &instr.result {
                    self.def.insert(result.clone(), Def::Instr(b, i));
                }
            }
        }
    }

    fn label(&self, b: usize) -> Label {
        self.cfg.labels[b].clone()
    }

    fn nest(&mut self, h0: usize) -> Result<Recognized, Reason> {
        let header = self.label(h0);
        let loop_blocks = self.cfg.natural_loop(h0);
        let latches: Vec<usize> = self.cfg.preds[h0]
            .iter()
            .copied()
            .filter(|p| loop_blocks.contains(p))
            .collect();
        let outside: Vec<usize> = self.cfg.preds[h0]
            .iter()
            .copied()
            .filter(|p| !loop_blocks.contains(p))
            .collect();
        if latches.len() != 1 || outside.len() != 1 {
            return Err(Reason::Shape { block: header });
        }
        let preheader = outside[0];
        // Walk the headers.
        let mut headers = vec![h0];
        let mut done = Vec::new();
        let mut exit = None;
        let body_first;
        loop {
            let h = *headers.last().expect("at least one header");
            let Terminator::Br {
                then_edge,
                else_edge,
                ..
            } = &self.function.blocks[h].term
            else {
                return Err(Reason::Shape {
                    block: self.label(h),
                });
            };
            // An edge to a label that no block has is not a shape of the nest.
            let (Some(&next), Some(&stop)) = (
                self.cfg.index.get(&then_edge.target),
                self.cfg.index.get(&else_edge.target),
            ) else {
                return Err(Reason::Shape {
                    block: self.label(h),
                });
            };
            if headers.len() == 1 {
                if loop_blocks.contains(&stop) || !self.cfg.reachable[stop] {
                    return Err(Reason::Shape {
                        block: self.label(h),
                    });
                }
                exit = Some(stop);
            }
            done.push(stop);
            if self.cfg.is_header(next) && self.cfg.natural_loop(next).len() < loop_blocks.len() {
                if headers.len() >= self.limits.max_depth {
                    return Err(Reason::OutOfSubset(OutOfSubset::TooDeep));
                }
                headers.push(next);
                continue;
            }
            body_first = next;
            break;
        }
        let depth = headers.len();
        // Walk the body: a chain of jumps that ends at the latch of the
        // innermost loop.
        let innermost = headers[depth - 1];
        let mut body = Vec::new();
        let mut current = body_first;
        let mut seen = HashSet::new();
        while current != innermost {
            if !loop_blocks.contains(&current)
                || !seen.insert(current)
                || self.cfg.is_header(current)
            {
                return Err(Reason::Shape {
                    block: self.label(current),
                });
            }
            body.push(current);
            // The block ends with one jump to a block of the function.
            let [successor] = self.cfg.succs[current][..] else {
                return Err(Reason::Shape {
                    block: self.label(current),
                });
            };
            current = successor;
        }
        let innermost_latch = *body.last().ok_or(Reason::Shape {
            block: self.label(innermost),
        })?;
        if self.cfg.preds[innermost].len() != 2
            || !self.cfg.preds[innermost].contains(&innermost_latch)
        {
            return Err(Reason::Shape {
                block: self.label(innermost),
            });
        }
        // The false edge of header k (k >= 1) is the latch of loop k-1.
        for k in 1..depth {
            let latch = done[k];
            let Terminator::Jump { target, .. } = &self.function.blocks[latch].term else {
                return Err(Reason::Shape {
                    block: self.label(latch),
                });
            };
            if self.cfg.index.get(target) != Some(&headers[k - 1])
                || self.cfg.preds[headers[k]].len() != 2
            {
                return Err(Reason::Shape {
                    block: self.label(latch),
                });
            }
        }
        let mut blocks: Vec<usize> = headers.clone();
        blocks.extend(body.iter().copied());
        blocks.extend(done.iter().copied().skip(1));
        let nest_set: HashSet<usize> = blocks.iter().copied().collect();
        if nest_set != loop_blocks {
            return Err(Reason::Shape {
                block: header.clone(),
            });
        }
        let exit = exit.expect("set for the outermost header");
        for &b in &blocks {
            if b != h0 && !headers.contains(&b) && self.cfg.preds[b].len() != 1 {
                return Err(Reason::Shape {
                    block: self.label(b),
                });
            }
            for &s in &self.cfg.succs[b] {
                if !nest_set.contains(&s) && !(b == h0 && s == exit) {
                    return Err(Reason::Shape {
                        block: self.label(b),
                    });
                }
            }
        }
        // The classification of every instruction: a call or a print refuses
        // the nest whatever the counters are.
        for &b in &blocks {
            for (i, instr) in self.function.blocks[b].instrs.iter().enumerate() {
                self.admissible(b, i, &instr.op)?;
            }
        }
        self.build(
            &Shape {
                blocks: &blocks,
                headers: &headers,
                done: &done,
                innermost_latch,
                nest: &nest_set,
            },
            preheader,
            exit,
        )
    }

    fn admissible(&self, b: usize, i: usize, op: &Op) -> Result<(), Reason> {
        macro_rules! at {
            ($variant:ident) => {
                Reason::$variant {
                    block: self.label(b),
                    index: i,
                }
            };
        }
        match op {
            Op::ConstInt(_) | Op::ConstFloat(_) => Ok(()),
            // The two reads of the pending error (AZ-0157): not modelled here.
            Op::ErrTake
            | Op::ErrCode
            | Op::ValueText { .. }
            | Op::StrGet { .. }
            | Op::StrSlice { .. }
            | Op::StrLen { .. }
            | Op::StrRepeat { .. }
            | Op::StrUpper { .. }
            | Op::StrSplit { .. }
            | Op::StrFind { .. }
            | Op::StrOrd { .. }
            | Op::IntChr { .. }
            | Op::IntHex { .. } => Err(at!(Unsupported)),
            | Op::DictKeys { .. }
            | Op::TypeName { .. }
            | Op::StrParseInt { .. }
            | Op::StrParseFloat { .. } => Err(at!(Unsupported)),
            Op::Unary {
                op: UnaryOp::INeg, ..
            } => Ok(()),
            Op::Unary { .. } => Err(at!(Unsupported)),
            Op::Binary { op, .. } => match op {
                BinaryOp::IAdd
                | BinaryOp::ISub
                | BinaryOp::IMul
                | BinaryOp::FAdd
                | BinaryOp::FSub
                | BinaryOp::FMul
                | BinaryOp::ILt
                | BinaryOp::ILe
                | BinaryOp::IGt
                | BinaryOp::IGe => Ok(()),
                BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::IPow
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod => Err(at!(MayRaise)),
                _ => Err(at!(Unsupported)),
            },
            Op::Call { .. } | Op::DynCall { .. } => Err(at!(Call)),
            Op::Print { .. } => Err(at!(Print)),
            Op::StoreBox { .. } | Op::LoadGlobal { .. } | Op::LoadLocal { .. } => Err(at!(Slot)),
            Op::Box { .. }
            | Op::Unbox { .. }
            | Op::KindTest { .. }
            | Op::Truthy { .. }
            | Op::DynTruthy { .. }
            | Op::DynBinop { .. }
            | Op::DynUnop { .. } => Err(at!(Dynamic)),
            Op::ConstBool(_) | Op::ConstStr(_) | Op::ConstNone => Err(at!(Unsupported)),
            // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`): a function
            // that holds one of its forms is refused, as every construct outside the subset.
            Op::MemBlockAlloc { .. }
            | Op::MemBlockBorrow { .. }
            | Op::MemBlockRead { .. }
            | Op::MemBlockRelease { .. }
            | Op::ListNew { .. }
            | Op::TupleNew { .. }
            | Op::ListLen { .. }
            | Op::ListGet { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::DictNew { .. }
            | Op::DictLen { .. }
            | Op::DictGet { .. }
            | Op::DictSet { .. }
            | Op::DictHas { .. }
            // The forms of a function value (AZ-0066): refused as Unsupported, as a function
            // that holds a form the loop nest does not model is.
            | Op::ListMap { .. }
            | Op::ListFilter { .. }
            | Op::FnClosure { .. }
            | Op::ClosureGet { .. }
            | Op::FnRef { .. }
            // The class forms (AZ-0158): refused as Unsupported, as every form
            // outside the subset the loop nest models is.
            | Op::ClassNew { .. }
            | Op::InstanceNew { .. }
            | Op::InstanceGet { .. }
            | Op::InstanceSet { .. }
            | Op::InstanceCall { .. } => Err(at!(Unsupported)),
        }
    }

    fn param(&mut self, value: ParamValue) -> usize {
        if let Some(p) = self.params.iter().position(|v| *v == value) {
            return p;
        }
        self.params.push(value);
        self.params.len() - 1
    }

    /// Resolves `v` used in the nest block `block`.
    fn resolve(
        &self,
        nest: &HashSet<usize>,
        block: usize,
        v: &ValueId,
    ) -> Result<Resolved, Reason> {
        match self.def.get(v) {
            None => Err(Reason::Type {
                block: self.label(block),
                index: 0,
            }),
            // A parameter of the function is defined before every block.
            Some(Def::FunctionParam(_)) => Ok(Resolved::External(v.clone())),
            Some(Def::Param(b, i)) => {
                if let Some(&root) = self.symbols.get(&(*b, *i)) {
                    return Ok(Resolved::Root(root));
                }
                if !nest.contains(b) {
                    return Ok(Resolved::External(v.clone()));
                }
                let [pred] = self.cfg.preds[*b][..] else {
                    return Err(Reason::Shape {
                        block: self.label(*b),
                    });
                };
                let args = edge_args(self.function, pred, *b).ok_or(Reason::Shape {
                    block: self.label(*b),
                })?;
                let arg = args.get(*i).ok_or(Reason::Shape {
                    block: self.label(*b),
                })?;
                self.resolve(nest, pred, arg)
            }
            Some(Def::Instr(b, i)) => {
                if nest.contains(b) {
                    return Ok(Resolved::Instr(*b, *i));
                }
                let instr = &self.function.blocks[*b].instrs[*i];
                match &instr.op {
                    Op::ConstInt(c) => Ok(Resolved::Const(*c)),
                    Op::ConstFloat(_) => Ok(Resolved::External(v.clone())),
                    _ => Ok(Resolved::External(v.clone())),
                }
            }
        }
    }

    /// The type of a value of the function.
    fn type_of(&self, v: &ValueId) -> Option<Type> {
        match self.def.get(v)? {
            Def::Param(b, i) => Some(self.function.blocks[*b].params[*i].ty.clone()),
            Def::FunctionParam(i) => Some(self.function.params[*i].ty.clone()),
            Def::Instr(b, i) => {
                let instr = &self.function.blocks[*b].instrs[*i];
                Some(match &instr.op {
                    Op::ConstInt(_)
                    | Op::Unary {
                        op: UnaryOp::INeg, ..
                    } => Type::Int,
                    Op::ConstFloat(_) => Type::Float,
                    Op::Binary { op, .. } => match op {
                        BinaryOp::IAdd | BinaryOp::ISub | BinaryOp::IMul => Type::Int,
                        BinaryOp::FAdd | BinaryOp::FSub | BinaryOp::FMul => Type::Float,
                        BinaryOp::ILt | BinaryOp::ILe | BinaryOp::IGt | BinaryOp::IGe => Type::Bool,
                        _ => return None,
                    },
                    _ => return None,
                })
            }
        }
    }

    /// Renders a root as an integer expression.
    fn root_expr(&self, root: usize) -> Expr {
        match self.kinds[root] {
            Kind::Counter(level) => expr_of_affine(&Affine::counter(level)),
            Kind::Scalar(base) => Expr::read(base, Affine::constant(0)),
            Kind::Unknown => expr_of_affine(&Affine::counter(root)),
        }
    }

    fn external_expr(&mut self, block: usize, v: &ValueId) -> Result<Expr, Reason> {
        match self.type_of(v) {
            Some(Type::Int) => Ok(expr_of_affine(&Affine::param(
                self.param(ParamValue::Ir(v.clone())),
            ))),
            _ => Err(Reason::Type {
                block: self.label(block),
                index: 0,
            }),
        }
    }

    /// The integer expression of `v` at `block`.
    fn int_expr(
        &mut self,
        nest: &HashSet<usize>,
        block: usize,
        v: &ValueId,
    ) -> Result<Expr, Reason> {
        let resolved = self.resolve(nest, block, v)?;
        self.int_expr_of(nest, block, v, resolved)
    }

    fn int_expr_of(
        &mut self,
        nest: &HashSet<usize>,
        block: usize,
        _v: &ValueId,
        resolved: Resolved,
    ) -> Result<Expr, Reason> {
        let type_error = || Reason::Type {
            block: self.label(block),
            index: 0,
        };
        match resolved {
            Resolved::Const(c) => Ok(Expr::ConstInt(c)),
            Resolved::Root(root) => match self.root_type(root) {
                Type::Int => Ok(self.root_expr(root)),
                _ => Err(type_error()),
            },
            Resolved::External(value) => self.external_expr(block, &value),
            Resolved::Instr(b, i) => {
                let instr = self.function.blocks[b].instrs[i].clone();
                let operand = |s: &mut Self, v: &ValueId| s.int_expr(nest, b, v);
                match &instr.op {
                    Op::ConstInt(c) => Ok(Expr::ConstInt(*c)),
                    Op::Unary {
                        op: UnaryOp::INeg,
                        operand: a,
                    } => Ok(Expr::int(IntOp::Sub, Expr::ConstInt(0), operand(self, a)?)),
                    Op::Binary { op, lhs, rhs } => {
                        let int_op = match op {
                            BinaryOp::IAdd => IntOp::Add,
                            BinaryOp::ISub => IntOp::Sub,
                            BinaryOp::IMul => IntOp::Mul,
                            _ => return Err(type_error()),
                        };
                        let lhs_expr = operand(self, lhs)?;
                        let rhs_expr = operand(self, rhs)?;
                        if let (Expr::ConstInt(a), Expr::ConstInt(b)) = (&lhs_expr, &rhs_expr) {
                            let value = match int_op {
                                IntOp::Add => a.wrapping_add(*b),
                                IntOp::Sub => a.wrapping_sub(*b),
                                IntOp::Mul => a.wrapping_mul(*b),
                            };
                            return Ok(Expr::ConstInt(value));
                        }
                        Ok(Expr::int(int_op, lhs_expr, rhs_expr))
                    }
                    _ => Err(type_error()),
                }
            }
        }
    }

    /// The float expression of `v` at `block`.
    fn float_expr(
        &mut self,
        nest: &HashSet<usize>,
        block: usize,
        v: &ValueId,
    ) -> Result<Expr, Reason> {
        let type_error = || Reason::Type {
            block: self.label(block),
            index: 0,
        };
        match self.resolve(nest, block, v)? {
            Resolved::Root(root) if self.root_type(root) == Type::Float => Ok(self.root_expr(root)),
            Resolved::Instr(b, i) => {
                let instr = self.function.blocks[b].instrs[i].clone();
                match &instr.op {
                    Op::ConstFloat(c) => Ok(Expr::ConstFloat(*c)),
                    Op::Binary {
                        op: BinaryOp::FAdd,
                        lhs,
                        rhs,
                    } => {
                        let (l, r) = (
                            self.float_expr(nest, b, lhs)?,
                            self.float_expr(nest, b, rhs)?,
                        );
                        Ok(Expr::float(FloatOp::Add, l, r))
                    }
                    Op::Binary {
                        op: BinaryOp::FSub,
                        lhs,
                        rhs,
                    } => {
                        let (l, r) = (
                            self.float_expr(nest, b, lhs)?,
                            self.float_expr(nest, b, rhs)?,
                        );
                        Ok(Expr::float(FloatOp::Sub, l, r))
                    }
                    Op::Binary {
                        op: BinaryOp::FMul,
                        lhs,
                        rhs,
                    } => {
                        let (l, r) = (
                            self.float_expr(nest, b, lhs)?,
                            self.float_expr(nest, b, rhs)?,
                        );
                        Ok(Expr::float(FloatOp::Mul, l, r))
                    }
                    _ => Err(type_error()),
                }
            }
            _ => Err(type_error()),
        }
    }

    fn root_type(&self, root: usize) -> Type {
        let (header, _) = self.defined_at[root];
        let position = self
            .root_position(header, root)
            .expect("a root is a parameter of its header");
        self.function.blocks[header].params[position].ty.clone()
    }

    fn root_position(&self, header: usize, root: usize) -> Option<usize> {
        (0..self.function.blocks[header].params.len())
            .find(|i| self.symbols.get(&(header, *i)) == Some(&root))
    }

    fn new_root(&mut self, header: usize, arg: ValueId) -> usize {
        let root = self.defined_at.len();
        self.defined_at.push((header, arg));
        self.kinds.push(Kind::Unknown);
        root
    }

    /// Threads the roots through the inner headers and classifies them.
    fn build(
        &mut self,
        shape: &Shape<'_>,
        preheader: usize,
        exit: usize,
    ) -> Result<Recognized, Reason> {
        let &Shape {
            blocks,
            headers,
            done,
            innermost_latch,
            nest,
        } = shape;
        let h0 = headers[0];
        let depth = headers.len();
        let header = self.label(h0);
        let roots = self.function.blocks[h0].params.clone();
        for (i, param) in roots.iter().enumerate() {
            let root = self.new_root(h0, param.name.clone());
            self.symbols.insert((h0, i), root);
        }
        let count = roots.len();
        for k in 1..depth {
            let entry = headers[k - 1];
            let args = edge_args(self.function, entry, headers[k]).ok_or(Reason::Shape {
                block: header.clone(),
            })?;
            for (i, param) in self.function.blocks[headers[k]].params.iter().enumerate() {
                let arg = args.get(i).ok_or(Reason::Shape {
                    block: header.clone(),
                })?;
                let threaded = match self.def.get(arg) {
                    Some(Def::Param(b, idx)) => self.symbols.get(&(*b, *idx)).copied(),
                    _ => None,
                };
                match threaded {
                    Some(root) => {
                        self.symbols.insert((headers[k], i), root);
                    }
                    None => {
                        if param.ty != Type::Int {
                            return Err(Reason::Carried {
                                block: self.label(headers[k]),
                                value: param.name.clone(),
                            });
                        }
                        // The root starts at the entry edge of its own header.
                        let root = self.new_root(headers[k], arg.clone());
                        self.symbols.insert((headers[k], i), root);
                    }
                }
            }
        }
        let latches: Vec<usize> = done[1..]
            .iter()
            .copied()
            .chain(std::iter::once(innermost_latch))
            .collect();
        // The update of every root in every latch that carries it.
        let total = self.defined_at.len();
        let mut updates: Vec<Vec<(usize, Update)>> = vec![Vec::new(); total];
        for (root, updates_of_root) in updates.iter_mut().enumerate() {
            for (level, &latch) in latches.iter().enumerate() {
                let Some(position) = self.root_position(headers[level], root) else {
                    continue;
                };
                let args =
                    edge_args(self.function, latch, headers[level]).ok_or(Reason::Shape {
                        block: self.label(latch),
                    })?;
                let arg = args.get(position).ok_or(Reason::Shape {
                    block: self.label(latch),
                })?;
                if self.resolve(nest, latch, arg)? == Resolved::Root(root) {
                    continue;
                }
                let update = match self.root_type(root) {
                    Type::Int => Update::Int(self.int_expr(nest, latch, arg)?),
                    Type::Float => Update::Float(self.float_expr(nest, latch, arg)?),
                    _ => {
                        return Err(Reason::Carried {
                            block: self.label(headers[level]),
                            value: self.function.blocks[headers[level]].params[position]
                                .name
                                .clone(),
                        });
                    }
                };
                updates_of_root.push((level, update));
            }
        }
        // A root updated as a counter at `level`: its single update is the
        // root plus an affine expression that reads no other root. The
        // expression was built before any root was classified, so the root
        // reads `Counter(root)`.
        let steps: Vec<Option<(usize, Affine)>> = updates
            .iter()
            .enumerate()
            .map(|(root, updates)| match updates.as_slice() {
                [(level, Update::Int(expr))] => affine_of(expr)
                    .filter(|a| {
                        a.div == 1
                            && a.counters
                                .iter()
                                .enumerate()
                                .all(|(k, &c)| k == root || c == 0)
                    })
                    .filter(|a| a.counters.get(root) == Some(&1))
                    .map(|a| (*level, a)),
                _ => None,
            })
            .collect();
        // The counter of a loop is the root that the condition of its header
        // compares when that root is updated as a counter, else the first
        // root that its latch updates as one. Any other root is a scalar.
        let condition_roots: Vec<Option<usize>> = headers
            .iter()
            .map(|&h| self.condition_root(nest, h))
            .collect();
        let mut counters: Vec<Option<usize>> = vec![None; depth];
        for level in 0..depth {
            counters[level] = match condition_roots[level] {
                Some(root) if steps[root].as_ref().is_some_and(|(l, _)| *l == level) => Some(root),
                _ => {
                    (0..total).find(|&root| steps[root].as_ref().is_some_and(|(l, _)| *l == level))
                }
            };
        }
        for root in 0..total {
            let [(level, update)] = updates[root].as_slice() else {
                return Err(self.carried(root));
            };
            if counters[*level] == Some(root) {
                let (_, step) = steps[root].as_ref().expect("a counter is updated as one");
                if !step.params.is_empty() || step.constant < 1 {
                    let value = self.function.blocks[headers[*level]].params[self
                        .root_position(headers[*level], root)
                        .expect("a root is a parameter")]
                    .name
                    .clone();
                    return Err(Reason::Step {
                        block: self.label(latches[*level]),
                        value,
                    });
                }
                if self.defined_at[root].0 != headers[*level] {
                    return Err(self.carried(root));
                }
                self.kinds[root] = Kind::Counter(*level);
                continue;
            }
            if *level + 1 != depth {
                return Err(Reason::OuterUpdate {
                    block: self.label(latches[*level]),
                });
            }
            if self.defined_at[root].0 != h0 {
                return Err(self.carried(root));
            }
            self.kinds[root] = Kind::Scalar(self.bases.len());
            self.bases.push(match update {
                Update::Int(_) => Elem::Int,
                Update::Float(_) => Elem::Float,
            });
        }
        let mut loops = Vec::with_capacity(depth);
        for (k, &h) in headers.iter().enumerate() {
            let counter = counters[k].ok_or(Reason::Condition {
                block: self.label(h),
            })?;
            // The first value of the counter: the argument of its entry edge.
            let start = if k == 0 {
                edge_args(self.function, preheader, h).ok_or(Reason::Shape {
                    block: header.clone(),
                })?
            } else {
                edge_args(self.function, headers[k - 1], h).ok_or(Reason::Shape {
                    block: header.clone(),
                })?
            };
            let position = self
                .root_position(h, counter)
                .expect("the counter is a parameter of its header");
            let start = start.get(position).ok_or(Reason::Shape {
                block: header.clone(),
            })?;
            let from = if k == 0 { preheader } else { headers[k - 1] };
            let start =
                affine_of(&self.int_expr(nest, from, start)?).ok_or(Reason::NonAffineStart {
                    block: self.label(h),
                })?;
            let upper = self.upper_bound(nest, h, counter)?;
            loops.push(Loop {
                lowers: vec![start],
                uppers: vec![upper],
                step: 1,
            });
        }
        // The statements, with the final kinds.
        let mut body = Vec::new();
        for root in 0..count {
            if let Kind::Scalar(base) = self.kinds[root] {
                let [(level, _)] = updates[root].as_slice() else {
                    continue;
                };
                let position = self
                    .root_position(headers[*level], root)
                    .expect("a root is a parameter");
                let args = edge_args(self.function, latches[*level], headers[*level]).ok_or(
                    Reason::Shape {
                        block: header.clone(),
                    },
                )?;
                let arg = args.get(position).ok_or(Reason::Shape {
                    block: header.clone(),
                })?;
                let value = match self.root_type(root) {
                    Type::Int => self.int_expr(nest, latches[*level], arg)?,
                    _ => self.float_expr(nest, latches[*level], arg)?,
                };
                body.push(Stmt {
                    target: base,
                    index: Affine::constant(0),
                    value,
                });
            }
        }
        let one = self.param(ParamValue::Const(1));
        let bases: Vec<Base> = self
            .bases
            .iter()
            .enumerate()
            .map(|(b, &elem)| Base {
                elem,
                len: one,
                class: b,
            })
            .collect();
        let proven_distinct: Vec<(usize, usize)> = (0..bases.len())
            .flat_map(|a| (a + 1..bases.len()).map(move |b| (a, b)))
            .collect();
        let recognized_roots: Vec<Root> = (0..count)
            .map(|r| match self.kinds[r] {
                Kind::Counter(level) => Root::Counter { level },
                Kind::Scalar(base) => Root::Scalar { base },
                Kind::Unknown => unreachable!("every root is classified"),
            })
            .collect();
        let init = edge_args(self.function, preheader, h0).ok_or(Reason::Shape {
            block: header.clone(),
        })?;
        let exit_args = edge_args(self.function, h0, exit).ok_or(Reason::Shape {
            block: header.clone(),
        })?;
        let nest_built = Nest {
            params: self.params.len(),
            bases,
            loops,
            body,
            proven_distinct,
        };
        Ok(Recognized {
            nest: nest_built,
            header,
            preheader: self.label(preheader),
            exit: self.label(exit),
            blocks: blocks.iter().map(|&b| self.label(b)).collect(),
            roots: recognized_roots,
            init,
            exit_args,
            params: self.params.clone(),
            header_loc: br_loc(&self.function.blocks[h0].term),
            body_loc: br_loc(&self.function.blocks[innermost_latch].term),
        })
    }

    /// The refusal of a root that no latch updates, that two latches update,
    /// or that a header threads without initializing.
    fn carried(&self, root: usize) -> Reason {
        let header = self.defined_at[root].0;
        let position = self
            .root_position(header, root)
            .expect("a root is a parameter of its header");
        Reason::Carried {
            block: self.label(header),
            value: self.function.blocks[header].params[position].name.clone(),
        }
    }

    /// The root that the condition of the header `h` compares, when it
    /// compares one.
    fn condition_root(&self, nest: &HashSet<usize>, h: usize) -> Option<usize> {
        let Terminator::Br { cond, .. } = &self.function.blocks[h].term else {
            return None;
        };
        let Resolved::Instr(b, i) = self.resolve(nest, h, cond).ok()? else {
            return None;
        };
        if b != h {
            return None;
        }
        let Op::Binary { op, lhs, rhs } = &self.function.blocks[b].instrs[i].op else {
            return None;
        };
        if !matches!(
            op,
            BinaryOp::ILt | BinaryOp::ILe | BinaryOp::IGt | BinaryOp::IGe
        ) {
            return None;
        }
        let root_of = |v: &ValueId| match self.resolve(nest, h, v) {
            Ok(Resolved::Root(root)) => Some(root),
            _ => None,
        };
        root_of(lhs).or_else(|| root_of(rhs))
    }

    /// The upper bound of the counter of a header: its condition compares the
    /// counter with an affine expression from above.
    fn upper_bound(
        &mut self,
        nest: &HashSet<usize>,
        h: usize,
        counter: usize,
    ) -> Result<Affine, Reason> {
        let condition = |reason: Reason| Err(reason);
        let Terminator::Br { cond, .. } = &self.function.blocks[h].term else {
            return condition(Reason::Condition {
                block: self.label(h),
            });
        };
        let Resolved::Instr(b, i) = self.resolve(nest, h, cond)? else {
            return condition(Reason::Condition {
                block: self.label(h),
            });
        };
        if b != h {
            return condition(Reason::Condition {
                block: self.label(h),
            });
        }
        let instr = self.function.blocks[b].instrs[i].clone();
        let Op::Binary { op, lhs, rhs } = &instr.op else {
            return condition(Reason::Condition {
                block: self.label(h),
            });
        };
        let is_counter = |s: &Self, v: &ValueId| matches!(s.resolve(nest, h, v), Ok(Resolved::Root(r)) if r == counter);
        let upper = |s: &mut Self, v: &ValueId| -> Result<Affine, Reason> {
            affine_of(&s.int_expr(nest, h, v)?).ok_or(Reason::Condition { block: s.label(h) })
        };
        match op {
            BinaryOp::ILt | BinaryOp::ILe if is_counter(self, lhs) => {
                let mut e = upper(self, rhs)?;
                if *op == BinaryOp::ILe {
                    e = e
                        .add(&Affine::constant(1))
                        .ok_or(Reason::OutOfSubset(OutOfSubset::CoefficientTooLarge))?;
                }
                Ok(e)
            }
            BinaryOp::IGt | BinaryOp::IGe if is_counter(self, rhs) => {
                let mut e = upper(self, lhs)?;
                if *op == BinaryOp::IGe {
                    e = e
                        .add(&Affine::constant(1))
                        .ok_or(Reason::OutOfSubset(OutOfSubset::CoefficientTooLarge))?;
                }
                Ok(e)
            }
            _ => condition(Reason::Condition {
                block: self.label(h),
            }),
        }
    }
}

/// The expression of an affine expression: a sum of a constant, counters and
/// parameters.
pub(crate) fn expr_of_affine(a: &Affine) -> Expr {
    let mut terms: Vec<Expr> = Vec::new();
    if a.constant != 0 || (a.counters.iter().all(|c| *c == 0) && a.params.iter().all(|c| *c == 0)) {
        terms.push(Expr::ConstInt(a.constant));
    }
    for (k, c) in a.counters.iter().enumerate() {
        if *c != 0 {
            terms.push(term(*c, Expr::Counter(k)));
        }
    }
    for (p, c) in a.params.iter().enumerate() {
        if *c != 0 {
            terms.push(term(*c, Expr::Param(p)));
        }
    }
    terms
        .into_iter()
        .reduce(|sum, t| Expr::int(IntOp::Add, sum, t))
        .unwrap_or(Expr::ConstInt(0))
}

fn term(coefficient: i64, variable: Expr) -> Expr {
    if coefficient == 1 {
        variable
    } else {
        Expr::int(IntOp::Mul, Expr::ConstInt(coefficient), variable)
    }
}

/// The affine expression of an integer expression, or `None` when it reads a
/// list, holds a product of two non-constant terms or exceeds the coefficients
/// the crate admits.
fn affine_of(expr: &Expr) -> Option<Affine> {
    match expr {
        Expr::ConstInt(c) => Some(Affine::constant(*c)),
        Expr::Counter(k) => Some(Affine::counter(*k)),
        Expr::Param(p) => Some(Affine::param(*p)),
        Expr::ConstFloat(_) | Expr::Read { .. } => None,
        Expr::IntOp { op, lhs, rhs } => {
            let (l, r) = (affine_of(lhs)?, affine_of(rhs)?);
            match op {
                IntOp::Add => l.add(&r),
                IntOp::Sub => l.sub(&r),
                IntOp::Mul => match (l.is_constant(), r.is_constant()) {
                    (true, false) => r.scale(l.constant),
                    (false, true) => l.scale(r.constant),
                    _ => None,
                },
            }
        }
        Expr::FloatOp { .. } => None,
    }
}
