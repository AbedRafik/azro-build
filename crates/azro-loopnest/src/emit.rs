//! The emission of the rewritten nest as a function of the Typed IR.
//!
//! [`emit`] receives a module, a nest that the recognition built from one of
//! its functions and the [`Rewritten`] of a transformation. It returns the
//! module where that function jumps from the preheader of the nest to a guard,
//! and the guard branches to the rewritten nest (the fast path) or to the
//! original header with the original arguments (the fallback). The
//! instructions outside the nest are unchanged and the blocks of the nest are
//! kept for the fallback.
//!
//! Every instruction the emission writes carries a location of the input: the
//! `br` of the outermost header for the guard and the control of the loops,
//! the `jump` of the innermost latch for the arithmetic of the body. The
//! result is verified by the structural verifier of the Typed IR before it is
//! returned: a function that fails it is refused, never returned.
//!
//! What the emission refuses: a value of the nest that the exit block uses
//! other than a scalar (a counter has no value in the fast path after the
//! nest); a guard that needs an identity comparison of two lists, which the
//! Typed IR cannot express today; a guard that never holds; a fusion, which
//! needs two recognized nests; a loop with several lower bounds or an index
//! that is not the constant of a scalar.

use std::collections::{HashMap, HashSet};

use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, FnName, Instruction, Label, Module, Op, Param, SourceLoc, Terminator, Type,
    ValueId,
};

use crate::affine::Affine;
use crate::nest::{Expr, Nest};
use crate::recognize::{ParamValue, Recognized, Root};
use crate::transform::Rewritten;

/// Why the emission does not produce a module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmissionRefused {
    /// The module has no function of that name.
    UnknownFunction,
    /// The rewritten nest does not have the lists of the recognized nest, or
    /// holds a loop with several lower bounds or an access the emission does
    /// not write (an index that is not the constant of a scalar).
    Mismatch,
    /// A fusion rewrites two nests; the emission takes one.
    Fusion,
    /// A value defined in the nest is used outside the exit block, or a
    /// counter or an instruction of the nest leaves it.
    LiveOut {
        /// The block that uses the value.
        block: Label,
        /// The value.
        value: ValueId,
    },
    /// The guard needs an identity comparison of two lists.
    IdentityGuard,
    /// A condition of the guard is a constant that does not hold: the fast
    /// path would never run.
    GuardNeverHolds,
    /// The edge of the preheader is not a `jump` to the header.
    Preheader,
    /// The emitted function fails the structural verifier.
    Verifier(String),
}

/// One condition of the guard.
enum Test {
    /// `lhs < rhs`.
    Lt(Affine, Affine),
    /// `lhs >= rhs`.
    Ge(Affine, Affine),
}

/// Writes the blocks of the fast path.
struct Builder {
    blocks: Vec<Block>,
    names: HashSet<String>,
    consts: HashMap<(usize, String), ValueId>,
    header_loc: SourceLoc,
    body_loc: SourceLoc,
}

/// A name that no value or block of the function has.
fn unique(names: &mut HashSet<String>, prefix: &str) -> String {
    let mut k = 0;
    loop {
        let name = if k == 0 {
            prefix.to_owned()
        } else {
            format!("{prefix}_{k}")
        };
        if names.insert(name.clone()) {
            return name;
        }
        k += 1;
    }
}

impl Builder {
    fn value(&mut self) -> ValueId {
        ValueId::from(unique(&mut self.names, "%ln"))
    }

    fn label(&mut self) -> Label {
        Label::from(unique(&mut self.names, "ln"))
    }

    fn block(&mut self, label: Label, params: Vec<Param>) -> usize {
        self.blocks.push(Block {
            label,
            params,
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
        self.blocks.len() - 1
    }

    fn instr(&mut self, b: usize, op: Op, ty: Option<Type>, loc: SourceLoc) -> Option<ValueId> {
        let result = has_result(&op).then(|| self.value());
        self.blocks[b].instrs.push(Instruction {
            result: result.clone(),
            ty,
            op,
            loc,
        });
        result
    }

    fn const_int(&mut self, b: usize, c: i64) -> ValueId {
        let key = (b, format!("i{c}"));
        if let Some(v) = self.consts.get(&key) {
            return v.clone();
        }
        let v = self
            .instr(b, Op::ConstInt(c), None, self.body_loc)
            .expect("a constant defines a value");
        self.consts.insert(key, v.clone());
        v
    }

    fn binary(
        &mut self,
        b: usize,
        op: BinaryOp,
        lhs: ValueId,
        rhs: ValueId,
        loc: SourceLoc,
    ) -> ValueId {
        self.instr(b, Op::Binary { op, lhs, rhs }, None, loc)
            .expect("a binary operation defines a value")
    }

    fn compare(&mut self, b: usize, op: BinaryOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        self.instr(
            b,
            Op::Binary { op, lhs, rhs },
            Some(Type::Bool),
            self.header_loc,
        )
        .expect("a comparison defines a value")
    }

    fn jump(&mut self, b: usize, target: Label, args: Vec<ValueId>) {
        self.blocks[b].term = Terminator::Jump {
            target,
            args,
            loc: self.header_loc,
        };
    }

    fn branch(
        &mut self,
        b: usize,
        cond: ValueId,
        then_label: Label,
        then_args: Vec<ValueId>,
        else_label: Label,
        else_args: Vec<ValueId>,
    ) {
        self.blocks[b].term = Terminator::Br {
            cond,
            then_edge: azro_ir::Edge {
                target: then_label,
                args: then_args,
            },
            else_edge: azro_ir::Edge {
                target: else_label,
                args: else_args,
            },
            loc: self.header_loc,
        };
    }

    /// The parameters of a block of the fast path: `counters` counters and
    /// one parameter per scalar of kind `kinds`.
    fn params(
        &mut self,
        counters: usize,
        kinds: &[Type],
    ) -> (Vec<Param>, Vec<ValueId>, Vec<ValueId>) {
        let mut params = Vec::with_capacity(counters + kinds.len());
        let mut counter_values = Vec::with_capacity(counters);
        for _ in 0..counters {
            let name = self.value();
            params.push(Param {
                name: name.clone(),
                ty: Type::Int,
            });
            counter_values.push(name);
        }
        let mut scalar_values = Vec::with_capacity(kinds.len());
        for ty in kinds {
            let name = self.value();
            params.push(Param {
                name: name.clone(),
                ty: ty.clone(),
            });
            scalar_values.push(name);
        }
        (params, counter_values, scalar_values)
    }

    /// The value of an affine expression at block `b`.
    fn eval(
        &mut self,
        b: usize,
        a: &Affine,
        counters: &[ValueId],
        params: &[ParamValue],
    ) -> ValueId {
        let mut terms: Vec<ValueId> = Vec::new();
        if a.constant != 0
            || (a.counters.iter().all(|c| *c == 0) && a.params.iter().all(|c| *c == 0))
        {
            terms.push(self.const_int(b, a.constant));
        }
        for (k, c) in a.counters.iter().enumerate() {
            if *c != 0 {
                terms.push(self.scaled(b, *c, counters[k].clone()));
            }
        }
        for (p, c) in a.params.iter().enumerate() {
            if *c != 0 {
                let v = match &params[p] {
                    ParamValue::Ir(v) => v.clone(),
                    ParamValue::Const(c0) => self.const_int(b, *c0),
                };
                terms.push(self.scaled(b, *c, v));
            }
        }
        let mut terms = terms.into_iter();
        let first = terms.next().unwrap_or_else(|| self.const_int(b, 0));
        terms.fold(first, |acc, t| {
            self.binary(b, BinaryOp::IAdd, acc, t, self.body_loc)
        })
    }

    fn scaled(&mut self, b: usize, c: i64, v: ValueId) -> ValueId {
        if c == 1 {
            v
        } else if c == -1 {
            self.instr(
                b,
                Op::Unary {
                    op: azro_ir::UnaryOp::INeg,
                    operand: v,
                },
                None,
                self.body_loc,
            )
            .expect("ineg defines a value")
        } else {
            let k = self.const_int(b, c);
            self.binary(b, BinaryOp::IMul, k, v, self.body_loc)
        }
    }

    /// Evaluates a test of the guard at block `b` and leaves its condition as
    /// the last instruction of the block. `Some` is the value of a test on two
    /// constants.
    fn test(&mut self, b: usize, test: &Test, params: &[ParamValue]) -> Option<bool> {
        let (lhs, rhs, op) = match test {
            Test::Lt(l, r) => (l, r, BinaryOp::ILt),
            Test::Ge(l, r) => (l, r, BinaryOp::IGe),
        };
        if lhs.is_constant() && rhs.is_constant() {
            return Some(match op {
                BinaryOp::ILt => lhs.constant < rhs.constant,
                _ => lhs.constant >= rhs.constant,
            });
        }
        let l = self.eval(b, lhs, &[], params);
        let r = self.eval(b, rhs, &[], params);
        self.compare(b, op, l, r);
        None
    }

    /// The value of an expression of the body at block `b`.
    fn expr(
        &mut self,
        b: usize,
        expr: &Expr,
        counters: &[ValueId],
        params: &[ParamValue],
        scalars: &[ValueId],
    ) -> Result<ValueId, EmissionRefused> {
        Ok(match expr {
            Expr::ConstInt(c) => self.const_int(b, *c),
            Expr::ConstFloat(c) => self
                .instr(b, Op::ConstFloat(*c), None, self.body_loc)
                .expect("a constant defines a value"),
            Expr::Counter(k) => counters[*k].clone(),
            Expr::Param(p) => match &params[*p] {
                ParamValue::Ir(v) => v.clone(),
                ParamValue::Const(c) => self.const_int(b, *c),
            },
            Expr::Read { base, index } => {
                if index.div == 1
                    && index.is_constant()
                    && index.constant == 0
                    && *base < scalars.len()
                {
                    scalars[*base].clone()
                } else {
                    return Err(EmissionRefused::Mismatch);
                }
            }
            Expr::IntOp { op, lhs, rhs } => {
                let (l, r) = (
                    self.expr(b, lhs, counters, params, scalars)?,
                    self.expr(b, rhs, counters, params, scalars)?,
                );
                let op = match op {
                    crate::nest::IntOp::Add => BinaryOp::IAdd,
                    crate::nest::IntOp::Sub => BinaryOp::ISub,
                    crate::nest::IntOp::Mul => BinaryOp::IMul,
                };
                self.binary(b, op, l, r, self.body_loc)
            }
            Expr::FloatOp { op, lhs, rhs } => {
                let (l, r) = (
                    self.expr(b, lhs, counters, params, scalars)?,
                    self.expr(b, rhs, counters, params, scalars)?,
                );
                let op = match op {
                    crate::nest::FloatOp::Add => BinaryOp::FAdd,
                    crate::nest::FloatOp::Sub => BinaryOp::FSub,
                    crate::nest::FloatOp::Mul => BinaryOp::FMul,
                };
                self.binary(b, op, l, r, self.body_loc)
            }
        })
    }

    /// Writes one nest of the fast path: its entry block (the parameters are
    /// the scalars) and its exit block (the parameters are the scalars), whose
    /// terminator the caller writes.
    fn nest(
        &mut self,
        nest: &Nest,
        kinds: &[Type],
        params: &[ParamValue],
    ) -> Result<(Label, usize, Vec<ValueId>), EmissionRefused> {
        let depth = nest.loops.len();
        if nest.loops.iter().any(|lp| lp.lowers.len() != 1) {
            return Err(EmissionRefused::Mismatch);
        }
        let entry = self.label();
        let exit = self.label();
        let starts: Vec<Label> = (0..depth).map(|_| self.label()).collect();
        let heads: Vec<Label> = (0..depth).map(|_| self.label()).collect();
        let latches: Vec<Label> = (0..depth.saturating_sub(1)).map(|_| self.label()).collect();
        let body = self.label();
        // The exit: the scalars leave the nest.
        let (exit_params, _, exit_scalars) = self.params(0, kinds);
        let exit_block = self.block(exit.clone(), exit_params);
        // The body: the statements, then the latch of the innermost loop.
        let (body_params, all_counters, mut scalars) = self.params(depth, kinds);
        let body_block = self.block(body.clone(), body_params);
        for stmt in &nest.body {
            let value = self.expr(body_block, &stmt.value, &all_counters, params, &scalars)?;
            if !(stmt.index.div == 1 && stmt.index.is_constant() && stmt.index.constant == 0)
                || stmt.target >= scalars.len()
            {
                return Err(EmissionRefused::Mismatch);
            }
            scalars[stmt.target] = value;
        }
        if depth > 0 {
            let last = depth - 1;
            let one = self.const_int(body_block, nest.loops[last].step);
            let next = self.binary(
                body_block,
                BinaryOp::IAdd,
                all_counters[last].clone(),
                one,
                self.body_loc,
            );
            let mut args = all_counters[..last].to_vec();
            args.push(next);
            args.extend(scalars.iter().cloned());
            self.jump(body_block, heads[last].clone(), args);
        }
        // The latches of the outer loops.
        for k in (0..depth.saturating_sub(1)).rev() {
            let (lp, counters, scalars) = self.params(k + 1, kinds);
            let latch = self.block(latches[k].clone(), lp);
            let step = self.const_int(latch, nest.loops[k].step);
            let next = self.binary(
                latch,
                BinaryOp::IAdd,
                counters[k].clone(),
                step,
                self.body_loc,
            );
            let mut args = counters[..k].to_vec();
            args.push(next);
            args.extend(scalars.iter().cloned());
            self.jump(latch, heads[k].clone(), args);
        }
        // The headers, the innermost first: each knows the entry of its body.
        for k in (0..depth).rev() {
            let (hp, counters, scalars) = self.params(k + 1, kinds);
            let head = self.block(heads[k].clone(), hp);
            let (done_label, done_args): (Label, Vec<ValueId>) = if k == 0 {
                (exit.clone(), scalars.clone())
            } else {
                let mut args = counters[..k].to_vec();
                args.extend(scalars.iter().cloned());
                (latches[k - 1].clone(), args)
            };
            let (next_label, next_args): (Label, Vec<ValueId>) = if k + 1 < depth {
                (
                    starts[k + 1].clone(),
                    counters
                        .iter()
                        .cloned()
                        .chain(scalars.iter().cloned())
                        .collect(),
                )
            } else {
                (
                    body.clone(),
                    counters
                        .iter()
                        .cloned()
                        .chain(scalars.iter().cloned())
                        .collect(),
                )
            };
            let same_args = || {
                counters
                    .iter()
                    .cloned()
                    .chain(scalars.iter().cloned())
                    .collect::<Vec<_>>()
            };
            let mut current = head;
            let uppers = nest.loops[k].uppers.len();
            for (i, upper) in nest.loops[k].uppers.iter().enumerate() {
                let end = self.eval(current, upper, &counters, params);
                let ok = self.compare(current, BinaryOp::ILt, counters[k].clone(), end);
                if i + 1 == uppers {
                    self.branch(
                        current,
                        ok,
                        next_label.clone(),
                        next_args.clone(),
                        done_label.clone(),
                        done_args.clone(),
                    );
                } else {
                    let label = self.label();
                    let (p, _, _) = self.params(k + 1, kinds);
                    let next = self.block(label.clone(), p);
                    self.branch(
                        current,
                        ok,
                        label,
                        same_args(),
                        done_label.clone(),
                        done_args.clone(),
                    );
                    current = next;
                }
            }
        }
        // The entry: the first value of the counter of the outermost loop.
        let (sp, counters, scalars) = self.params(0, kinds);
        let start = self.block(entry.clone(), sp);
        if depth > 0 {
            let first = self.eval(start, &nest.loops[0].lowers[0], &counters, params);
            let mut args = vec![first];
            args.extend(scalars.iter().cloned());
            self.jump(start, heads[0].clone(), args);
        } else {
            self.jump(start, body.clone(), scalars);
        }
        // The starts of the inner loops: the first value of their counter.
        for k in 1..depth {
            let (sp, counters, scalars) = self.params(k, kinds);
            let start = self.block(starts[k].clone(), sp);
            let first = self.eval(start, &nest.loops[k].lowers[0], &counters, params);
            let mut args = counters;
            args.push(first);
            args.extend(scalars);
            self.jump(start, heads[k].clone(), args);
        }
        Ok((entry, exit_block, exit_scalars))
    }
}

/// Whether the row of an operation defines a value: every row but the store
/// of a box, `print`, the release of a block of the explicit domain, the
/// two list forms that change a list in place and `dict.set`, which changes
/// a dict in place (R1 of the verifier).
fn has_result(op: &Op) -> bool {
    !matches!(
        op,
        Op::StoreBox { .. }
            | Op::Print { .. }
            | Op::MemBlockRelease { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::DictSet { .. }
            | Op::InstanceSet { .. }
    )
}

/// The operands of an instruction.
fn operands(op: &Op) -> Vec<&ValueId> {
    use Op::*;
    match op {
        ErrTake | ErrCode => Vec::new(),
        ConstInt(_)
        | ConstFloat(_)
        | ConstBool(_)
        | ConstStr(_)
        | ConstNone
        | LoadGlobal { .. } => Vec::new(),
        Box { operand }
        | Unbox { operand }
        | KindTest { operand, .. }
        | Truthy { operand }
        | DynTruthy { operand }
        | Unary { operand, .. }
        | DynUnop { operand, .. }
        | Print { operand }
        | ValueText { operand }
        | DictKeys { dict: operand }
        | TypeName { operand }
        | StrParseInt { operand }
        | StrParseFloat { operand }
        // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`): one operand each.
        | MemBlockAlloc { value: operand, .. }
        | MemBlockBorrow { owner: operand }
        | MemBlockRead { pointer: operand }
        | MemBlockRelease { owner: operand } => vec![operand],
        StrGet { string, index } | StrRepeat { string, count: index } => vec![string, index],
        StrSlice { string, start, stop, step } => vec![string, start, stop, step],
        StrLen { string } | StrUpper { string } => vec![string],
        StrOrd { string } => vec![string],
        IntChr { operand } | IntHex { operand } => vec![operand],
        StrSplit { string, separator } | StrFind { string, needle: separator } => {
            vec![string, separator]
        }
        StoreBox { operand, .. } => vec![operand],
        LoadLocal { .. } => Vec::new(),
        Binary { lhs, rhs, .. } | DynBinop { lhs, rhs, .. } => vec![lhs, rhs],
        Call { args, .. } => args.iter().collect(),
        DynCall {
            callee,
            args,
            kwargs,
        } => {
            let mut out = vec![callee];
            out.extend(args.iter());
            out.extend(kwargs.iter().map(|k| &k.value));
            out
        }
        // The list forms (AZ-0099, slice 4b): their true operands, although
        // `recognize.rs` refuses the five forms as Unsupported before anything
        // is emitted, so no pass reaches this arm today.
        ListNew { elements } | TupleNew { elements } => elements.iter().collect(),
        ListLen { list } => vec![list],
        ListGet { list, index } => vec![list, index],
        ListSet { list, index, value } => vec![list, index, value],
        ListAppend { list, value } => vec![list, value],
        DictNew { keys, values } => keys.iter().chain(values).collect(),
        DictLen { dict } => vec![dict],
        DictGet { dict, key } | DictHas { dict, key } => vec![dict, key],
        DictSet { dict, key, value } => vec![dict, key, value],
        // The forms of a function value (AZ-0066): their true operands, although
        // `recognize.rs` refuses the three forms as Unsupported before anything is emitted.
        FnRef { .. } => Vec::new(),
        ListMap { list, callback } | ListFilter { list, callback } => vec![list, callback],
        // The closure forms (AZ-0066, slice 2): their true operands, refused
        // as Unsupported by `recognize.rs` before anything is emitted.
        FnClosure { captured, .. } => captured.iter().collect(),
        ClosureGet { env, .. } => vec![env],
        // The class forms (AZ-0158): their true operands, refused as
        // Unsupported by `recognize.rs` before anything is emitted.
        ClassNew { base, .. } => base.iter().collect(),
        InstanceNew { class, args } => std::iter::once(class).chain(args.iter()).collect(),
        InstanceGet { instance, .. } => vec![instance],
        InstanceSet { instance, value, .. } => vec![instance, value],
        InstanceCall { instance, args, .. } => std::iter::once(instance).chain(args.iter()).collect(),
    }
}

fn map_operands(instr: &mut Instruction, f: &impl Fn(&ValueId) -> ValueId) {
    let renamed: Vec<ValueId> = operands(&instr.op).into_iter().map(f).collect();
    let mut it = renamed.into_iter();
    let mut next = || it.next().expect("one renamed value per operand");
    match &mut instr.op {
        Op::Box { operand }
        | Op::Unbox { operand }
        | Op::KindTest { operand, .. }
        | Op::Truthy { operand }
        | Op::DynTruthy { operand }
        | Op::Unary { operand, .. }
        | Op::DynUnop { operand, .. }
        | Op::Print { operand }
        | Op::StoreBox { operand, .. } => *operand = next(),
        Op::Binary { lhs, rhs, .. } | Op::DynBinop { lhs, rhs, .. } => {
            *lhs = next();
            *rhs = next();
        }
        Op::Call { args, .. } => {
            for a in args.iter_mut() {
                *a = next();
            }
        }
        Op::DynCall {
            callee,
            args,
            kwargs,
        } => {
            *callee = next();
            for a in args.iter_mut() {
                *a = next();
            }
            for k in kwargs.iter_mut() {
                k.value = next();
            }
        }
        _ => {}
    }
}

fn terminator_operands(term: &Terminator) -> Vec<&ValueId> {
    match term {
        Terminator::Jump { args, .. } => args.iter().collect(),
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            ..
        } => {
            let mut out = vec![cond];
            out.extend(then_edge.args.iter());
            out.extend(else_edge.args.iter());
            out
        }
        Terminator::Ret { value: Some(v), .. } => vec![v],
        _ => Vec::new(),
    }
}

fn map_terminator(term: &mut Terminator, f: &impl Fn(&ValueId) -> ValueId) {
    let renamed: Vec<ValueId> = terminator_operands(term).into_iter().map(f).collect();
    let mut it = renamed.into_iter();
    let mut next = || it.next().expect("one renamed value per operand");
    match term {
        Terminator::Jump { args, .. } => {
            for a in args.iter_mut() {
                *a = next();
            }
        }
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            ..
        } => {
            *cond = next();
            for a in then_edge.args.iter_mut().chain(else_edge.args.iter_mut()) {
                *a = next();
            }
        }
        Terminator::Ret { value: Some(v), .. } => *v = next(),
        _ => {}
    }
}

fn position(params: &[ParamValue], value: &ParamValue) -> usize {
    params
        .iter()
        .position(|p| p == value)
        .expect("a parameter of the nest")
}

/// Emits the guarded rewriting of the nest `recognized` of `function`.
pub fn emit(
    module: &Module,
    function: &FnName,
    recognized: &Recognized,
    rewritten: &Rewritten,
) -> Result<Module, EmissionRefused> {
    let mut module = module.clone();
    let Some(f) = module.functions.iter_mut().find(|f| f.name == *function) else {
        return Err(EmissionRefused::UnknownFunction);
    };
    if rewritten.original_second.is_some() {
        return Err(EmissionRefused::Fusion);
    }
    let nests = std::iter::once(&rewritten.nest)
        .chain(rewritten.second.iter())
        .collect::<Vec<_>>();
    if nests.iter().any(|n| n.bases != recognized.nest.bases) {
        return Err(EmissionRefused::Mismatch);
    }
    if !rewritten.guard.distinct.is_empty() {
        return Err(EmissionRefused::IdentityGuard);
    }
    let index: HashMap<Label, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.label.clone(), i))
        .collect();
    let h0 = index[&recognized.header];
    let preheader = index[&recognized.preheader];
    let exit = index[&recognized.exit];
    let nest_blocks: HashSet<usize> = recognized.blocks.iter().map(|l| index[l]).collect();
    let defined: HashSet<ValueId> = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(i, _)| nest_blocks.contains(i))
        .flat_map(|(_, b)| {
            b.params
                .iter()
                .map(|p| p.name.clone())
                .chain(b.instrs.iter().filter_map(|ins| ins.result.clone()))
        })
        .collect();
    let header_params: Vec<Param> = f.blocks[h0].params.clone();
    // Every block outside the nest that uses a value of the nest must be the
    // exit block.
    for (i, block) in f.blocks.iter().enumerate() {
        if nest_blocks.contains(&i) || i == exit {
            continue;
        }
        for v in block
            .instrs
            .iter()
            .flat_map(|ins| operands(&ins.op))
            .chain(terminator_operands(&block.term))
        {
            if defined.contains(v) {
                return Err(EmissionRefused::LiveOut {
                    block: block.label.clone(),
                    value: v.clone(),
                });
            }
        }
    }
    // The first value and the type of each scalar.
    let mut first = vec![None; recognized.nest.bases.len()];
    let mut kinds = vec![Type::Int; recognized.nest.bases.len()];
    for (r, root) in recognized.roots.iter().enumerate() {
        if let Root::Scalar { base } = root {
            first[*base] = Some(recognized.init[r].clone());
            kinds[*base] = header_params[r].ty.clone();
        }
    }
    let first: Vec<ValueId> = first.into_iter().flatten().collect();
    if first.len() != kinds.len() {
        return Err(EmissionRefused::Mismatch);
    }
    // The value in the fast path of a value of the outermost header: a scalar
    // keeps its value, a counter has none.
    let fast_of = |v: &ValueId, scalars: &[ValueId]| -> Result<ValueId, EmissionRefused> {
        header_params
            .iter()
            .position(|p| p.name == *v)
            .filter(|r| matches!(recognized.roots[*r], Root::Scalar { .. }))
            .map(|r| match recognized.roots[r] {
                Root::Scalar { base } => scalars[base].clone(),
                Root::Counter { .. } => unreachable!("filtered"),
            })
            .ok_or(EmissionRefused::LiveOut {
                block: recognized.exit.clone(),
                value: v.clone(),
            })
    };
    let mut names: HashSet<String> = f
        .blocks
        .iter()
        .flat_map(|b| {
            std::iter::once(b.label.as_str().to_owned())
                .chain(b.params.iter().map(|p| p.name.as_str().to_owned()))
                .chain(
                    b.instrs
                        .iter()
                        .filter_map(|i| i.result.as_ref().map(|v| v.as_str().to_owned())),
                )
        })
        .collect();
    // The exit block: the values of the nest it uses directly get a parameter.
    let mut found: Vec<ValueId> = Vec::new();
    {
        let block = &f.blocks[exit];
        for v in block
            .instrs
            .iter()
            .flat_map(|ins| operands(&ins.op))
            .chain(terminator_operands(&block.term))
            .filter(|v| defined.contains(*v))
        {
            if !found.contains(v) {
                found.push(v.clone());
            }
        }
    }
    let renamed: Vec<(ValueId, ValueId)> = found
        .iter()
        .map(|v| {
            let name = unique(&mut names, "%ln_x");
            (v.clone(), ValueId::from(name))
        })
        .collect();
    {
        let block = &mut f.blocks[exit];
        let rename = |v: &ValueId| {
            renamed
                .iter()
                .find(|(o, _)| o == v)
                .map_or_else(|| v.clone(), |(_, n)| n.clone())
        };
        for instr in block.instrs.iter_mut() {
            map_operands(instr, &rename);
        }
        map_terminator(&mut block.term, &rename);
        for (old, new) in &renamed {
            let ty = header_params
                .iter()
                .find(|p| p.name == *old)
                .map_or(Type::Int, |p| p.ty.clone());
            block.params.push(Param {
                name: new.clone(),
                ty,
            });
        }
    }
    let extra: Vec<ValueId> = found;
    let exit_params = f.blocks[exit].params.len() - extra.len();
    // The false edge of the header passes the new parameters.
    if let Terminator::Br { else_edge, .. } = &mut f.blocks[h0].term {
        else_edge.args.extend(extra.iter().cloned());
    }
    let original_args = match &f.blocks[preheader].term {
        Terminator::Jump { args, .. } => args.clone(),
        _ => return Err(EmissionRefused::Preheader),
    };
    let mut builder = Builder {
        blocks: Vec::new(),
        names,
        consts: HashMap::new(),
        header_loc: recognized.header_loc,
        body_loc: recognized.body_loc,
    };
    // The guard.
    let params = &recognized.params;
    let mut tests: Vec<Test> = Vec::new();
    let limit = rewritten.guard.param_limit;
    for value in params.iter() {
        if let ParamValue::Ir(_) = value {
            let p = position(params, value);
            tests.push(Test::Ge(Affine::param(p), Affine::constant(-limit)));
            tests.push(Test::Lt(Affine::param(p), Affine::constant(limit + 1)));
        }
    }
    for bound in &rewritten.guard.index_bounds {
        for lower in &bound.lower {
            tests.push(Test::Ge(lower.clone(), Affine::constant(0)));
        }
        for upper in &bound.upper {
            tests.push(Test::Lt(upper.clone(), Affine::param(bound.len)));
        }
    }
    let guard = builder.label();
    let mut current = builder.block(guard.clone(), Vec::new());
    f.blocks[preheader].term = Terminator::Jump {
        target: guard,
        args: Vec::new(),
        loc: recognized.header_loc,
    };
    for test in &tests {
        match builder.test(current, test, params) {
            Some(true) => continue,
            Some(false) => return Err(EmissionRefused::GuardNeverHolds),
            None => {}
        }
        let cond = builder.blocks[current]
            .instrs
            .last()
            .and_then(|i| i.result.clone())
            .expect("the test defines its condition");
        let next = builder.label();
        let block = builder.block(next.clone(), Vec::new());
        builder.branch(
            current,
            cond,
            next,
            Vec::new(),
            recognized.header.clone(),
            original_args.clone(),
        );
        current = block;
    }
    // The fast path: the nests in sequence, then the exit.
    let mut scalars = first;
    let mut exit_block = current;
    let mut exit_scalars = Vec::new();
    for nest in &nests {
        let (entry, block, values) = builder.nest(nest, &kinds, params)?;
        builder.jump(exit_block, entry, scalars);
        exit_block = block;
        exit_scalars = values;
        scalars = exit_scalars.clone();
    }
    let mut fast_args = Vec::with_capacity(exit_params + extra.len());
    for v in &recognized.exit_args {
        fast_args.push(fast_of(v, &exit_scalars)?);
    }
    for v in &extra {
        fast_args.push(fast_of(v, &exit_scalars)?);
    }
    builder.jump(exit_block, recognized.exit.clone(), fast_args);
    f.blocks.extend(builder.blocks);
    verify_module(&module).map_err(|error| EmissionRefused::Verifier(error.to_string()))?;
    Ok(module)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rows that define no value (C5 of VERIFY-41): the emitter gives a
    /// result to every row but the store of a box, `print`, the release of a
    /// block of the explicit domain and the two list forms that change a list
    /// in place, `list.set` and `list.append`; a module it emitted with a
    /// result on one of them would be refused by R1. No pass reaches the
    /// list forms today (the recognizer refuses them); the rule is complete.
    #[test]
    fn has_result_excludes_the_rows_that_define_no_value() {
        let v = |name: &str| ValueId::from(name);
        for op in [
            Op::StoreBox {
                slot: azro_ir::SlotId::from("s"),
                operand: v("x"),
            },
            Op::Print { operand: v("x") },
            Op::MemBlockRelease { owner: v("o") },
            Op::ListSet {
                list: v("l"),
                index: v("i"),
                value: v("x"),
            },
            Op::ListAppend {
                list: v("l"),
                value: v("x"),
            },
            Op::DictSet {
                dict: v("d"),
                key: v("k"),
                value: v("x"),
            },
            Op::InstanceSet {
                instance: v("p"),
                name: "x".to_owned(),
                value: v("x"),
            },
        ] {
            assert!(!has_result(&op), "{op:?} defines no value");
        }
        for op in [
            Op::ConstInt(1),
            Op::Box { operand: v("x") },
            Op::MemBlockAlloc {
                value: v("x"),
                align: 8,
            },
            Op::MemBlockBorrow { owner: v("o") },
            Op::MemBlockRead { pointer: v("p") },
            Op::ListNew {
                elements: vec![v("x")],
            },
            Op::ListLen { list: v("l") },
            Op::ListGet {
                list: v("l"),
                index: v("i"),
            },
        ] {
            assert!(has_result(&op), "{op:?} defines a value");
        }
    }
}
