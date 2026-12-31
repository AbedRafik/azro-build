//! The model of one function: the definition of every value, the dominators
//! of every block, V1 (a use after its definition, in a block that dominates
//! it), V2 (the type of every operand, and of a call) and the two readings of
//! a box of strings. The rules over the structure and the forms of the
//! function are in [`super::structure`], over this model.

use std::collections::{HashMap, HashSet};

use super::tables::*;
use super::{Checked, violate};

use azro_ir::{BinaryOp, FnName, Function, Module, Op, OperatorCode, Type, ValueId};

// ---- The rules of one function ---------------------------------------------

/// Where a value is defined.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {
    /// A parameter of the block, defined at its start.
    Param(usize),
    /// The instruction at the index of the block.
    Instr(usize, usize),
}

pub(super) struct Definition {
    pub(super) ty: Option<Type>,
    pub(super) site: Site,
}

/// What one function tells the rules: the definition of every value, the
/// first block of each label, the predecessors of every block and its
/// dominators.
pub(super) struct FunctionModel<'m> {
    pub(super) function: &'m Function,
    pub(super) defs: HashMap<&'m str, Definition>,
    pub(super) labels: HashMap<&'m str, usize>,
    pub(super) doms: Vec<HashSet<usize>>,
}

impl<'m> FunctionModel<'m> {
    pub(super) fn build(function: &'m Function) -> Self {
        let mut defs: HashMap<&'m str, Definition> = HashMap::new();
        let mut labels: HashMap<&'m str, usize> = HashMap::new();
        for param in &function.params {
            defs.entry(param.name.as_str()).or_insert(Definition {
                ty: Some(param.ty.clone()),
                site: Site::Param(0),
            });
        }
        for (b, block) in function.blocks.iter().enumerate() {
            labels.entry(block.label.as_str()).or_insert(b);
            for param in &block.params {
                defs.entry(param.name.as_str()).or_insert(Definition {
                    ty: Some(param.ty.clone()),
                    site: Site::Param(b),
                });
            }
            for (index, instr) in block.instrs.iter().enumerate() {
                let Some(result) = &instr.result else {
                    continue;
                };
                let ty = instr
                    .ty
                    .clone()
                    .or_else(|| row_result(&instr.op))
                    .or_else(|| operands_result(&instr.op, &defs));
                defs.entry(result.as_str()).or_insert(Definition {
                    ty,
                    site: Site::Instr(b, index),
                });
            }
        }
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); function.blocks.len()];
        for (b, block) in function.blocks.iter().enumerate() {
            for (target, _) in edges(&block.term) {
                if let Some(&t) = labels.get(target.as_str()) {
                    preds[t].push(b);
                }
            }
        }
        let doms = dominators(&preds);
        Self {
            function,
            defs,
            labels,
            doms,
        }
    }

    /// The type of a value as the rules fix it, when it has one.
    pub(super) fn type_of(&self, value: &ValueId) -> Option<&Type> {
        self.defs.get(value.as_str())?.ty.as_ref()
    }

    pub(super) fn position(&self, block: usize, index: usize) -> String {
        format!(
            "@{}/{}/{}",
            self.function.name.as_str(),
            self.function.blocks[block].label.as_str(),
            index
        )
    }

    /// V1: every operand is defined in the function, earlier in its block or
    /// in a block that dominates the use.
    pub(super) fn definition_before_use(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                for value in operands(&instr.op) {
                    self.defined_before(value, b, index)?;
                }
            }
            let index = block.instrs.len();
            for value in term_operands(&block.term) {
                self.defined_before(value, b, index)?;
            }
        }
        Ok(())
    }

    pub(super) fn defined_before(&self, value: &ValueId, block: usize, index: usize) -> Checked {
        let Some(def) = self.defs.get(value.as_str()) else {
            return Err(violate(
                "V1",
                self.position(block, index),
                format!(
                    "{value} is used and is not defined in {}",
                    self.function.name
                ),
            ));
        };
        let before = match def.site {
            Site::Instr(b, i) => {
                (b == block && i < index) || (b != block && self.doms[block].contains(&b))
            }
            Site::Param(b) => self.doms[block].contains(&b),
        };
        if before {
            return Ok(());
        }
        Err(violate(
            "V1",
            self.position(block, index),
            format!("{value} is used before its definition"),
        ))
    }

    /// V2: every operand has the type its row declares, under the
    /// compatibility of T3.
    pub(super) fn operand_types(&self, module: &Module) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                let want = |model: &Self, value: &ValueId, expected: &Type| -> Checked {
                    let Some(actual) = model.type_of(value) else {
                        return Ok(());
                    };
                    if compatible(actual, expected) {
                        return Ok(());
                    }
                    Err(violate(
                        "V2",
                        position.clone(),
                        format!("{value} has type {actual} where {expected} is needed"),
                    ))
                };
                match &instr.op {
                    Op::Box { operand } => {
                        if let (Some(actual), Some(Type::Union(members))) =
                            (self.type_of(operand), &instr.ty)
                            && !members.contains(actual)
                        {
                            return Err(violate(
                                "V2",
                                position,
                                format!(
                                    "box of {operand} of type {actual} into a union without that member"
                                ),
                            ));
                        }
                    }
                    Op::Unbox { operand } => {
                        if let (Some(actual), Some(member)) = (self.type_of(operand), &instr.ty) {
                            let holds = matches!(actual, Type::Union(members) if members.contains(member))
                                || (matches!(actual, Type::Dynamic)
                                    && matches!(member, Type::Int | Type::Float | Type::Bool));
                            if !holds {
                                return Err(violate(
                                    "V2",
                                    position,
                                    format!("unbox of {operand} of type {actual} into {member}"),
                                ));
                            }
                        }
                    }
                    Op::Unary { op, operand } => {
                        want(self, operand, &unary_operand(*op))?;
                    }
                    Op::Binary {
                        op:
                            BinaryOp::SEq
                            | BinaryOp::SNe
                            | BinaryOp::SLt
                            | BinaryOp::SLe
                            | BinaryOp::SGt
                            | BinaryOp::SGe,
                        lhs,
                        rhs,
                    } => {
                        for value in [lhs, rhs] {
                            let Some(actual) = self.type_of(value) else {
                                continue;
                            };
                            if *actual != Type::Dynamic && !compatible(actual, &Type::Str) {
                                return Err(violate(
                                    "V2",
                                    position.clone(),
                                    format!("{value} of type {actual} is neither str nor dynamic"),
                                ));
                            }
                            if *actual == Type::Dynamic && !self.proven_string_box(value) {
                                return Err(violate(
                                    "V2",
                                    position.clone(),
                                    format!("{value} is dynamic and is never a string box"),
                                ));
                            }
                        }
                    }
                    Op::Binary { op, lhs, rhs } => {
                        if let Some(expected) = binary_operand(*op) {
                            want(self, lhs, &expected)?;
                            want(self, rhs, &expected)?;
                        }
                    }
                    Op::Call { callee, args, .. } => {
                        self.call_types(module, callee, args, &instr.ty, &position)?;
                    }
                    Op::FnRef { callee } => {
                        if callee.as_str() == "module" {
                            return Err(violate(
                                "V2",
                                position,
                                "fn.ref names the module body".to_owned(),
                            ));
                        }
                        if !module.functions.iter().any(|f| f.name == *callee) {
                            return Err(violate(
                                "V2",
                                position,
                                format!(
                                    "fn.ref names {callee}, which is not a function of the module"
                                ),
                            ));
                        }
                    }
                    Op::ClosureGet { env, .. } => {
                        if let Some(actual) = self.type_of(env)
                            && *actual != Type::Function
                        {
                            return Err(violate(
                                "V2",
                                position,
                                format!("closure.get takes a function value and got {actual}"),
                            ));
                        }
                    }
                    Op::StoreBox { operand, .. } => {
                        if let Some(actual) = self.type_of(operand)
                            && !is_box(actual)
                        {
                            return Err(violate(
                                "V2",
                                position,
                                format!(
                                    "store.box stores {operand} of type {actual}, which is not a box"
                                ),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// V2 for a `call`: the callee is a function of the module, the
    /// arguments match its parameters, and the written result type is its
    /// result type.
    pub(super) fn call_types(
        &self,
        module: &Module,
        callee: &FnName,
        args: &[ValueId],
        written: &Option<Type>,
        position: &str,
    ) -> Checked {
        let Some(target) = module.functions.iter().find(|f| f.name == *callee) else {
            return Err(violate(
                "V2",
                position.to_owned(),
                format!("call names {callee}, which is not a function of the module"),
            ));
        };
        if args.len() != target.params.len() {
            return Err(violate(
                "V2",
                position.to_owned(),
                format!(
                    "call passes {} argument(s) and {} takes {} parameter(s)",
                    args.len(),
                    target.name,
                    target.params.len()
                ),
            ));
        }
        for (n, (arg, param)) in args.iter().zip(&target.params).enumerate() {
            let Some(actual) = self.type_of(arg) else {
                continue;
            };
            let built_string =
                *actual == Type::Dynamic && param.ty == Type::Str && self.proven_string_box(arg);
            let unboxed = *actual == Type::Dynamic
                && matches!(param.ty, Type::Int | Type::Float | Type::Bool);
            if !compatible(actual, &param.ty) && !built_string && !unboxed {
                return Err(violate(
                    "V2",
                    position.to_owned(),
                    format!(
                        "call passes {actual} for argument {} of {}",
                        n + 1,
                        target.name
                    ),
                ));
            }
            if param.ty == Type::Dynamic && !is_box(actual) && !actual.is_explicit() {
                return Err(violate(
                    "V2",
                    position.to_owned(),
                    format!(
                        "call passes {actual}, not a box, for the dynamic parameter {} of {}",
                        n + 1,
                        target.name
                    ),
                ));
            }
        }
        if let Some(written) = written
            && *written != target.result
        {
            return Err(violate(
                "V2",
                position.to_owned(),
                format!(
                    "call declares the result type {written} and {} returns {}",
                    target.name, target.result
                ),
            ));
        }
        Ok(())
    }

    /// Whether the definition of `value` is of a kind that is never a string
    /// box: the model refuses a `dynamic` operand of a comparison of strings
    /// or a `dynamic` argument of a parameter `str` only then.
    pub(super) fn proven_string_box(&self, value: &ValueId) -> bool {
        !self.refutes_string_box(value, 0)
    }

    /// The definitions that are never a string box: a parameter of the
    /// function, a block parameter no edge reaches or that an edge reaches
    /// with such a value, the `box` of a value that is not `str`, and every
    /// result but a concatenation and a call (whose callee the model does not
    /// read).
    pub(super) fn refutes_string_box(&self, value: &ValueId, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        let Some(def) = self.defs.get(value.as_str()) else {
            return true;
        };
        match def.site {
            Site::Param(0) => true,
            Site::Param(b) => {
                let Some(position) = self.function.blocks[b]
                    .params
                    .iter()
                    .position(|param| param.name == *value)
                else {
                    return true;
                };
                let label = self.function.blocks[b].label.as_str();
                let mut reached = false;
                for (target, args) in self
                    .function
                    .blocks
                    .iter()
                    .flat_map(|block| edges(&block.term))
                {
                    if target.as_str() != label {
                        continue;
                    }
                    reached = true;
                    match args.get(position) {
                        None => return true,
                        Some(arg) if self.refutes_string_box(arg, depth + 1) => return true,
                        Some(_) => {}
                    }
                }
                !reached
            }
            Site::Instr(b, i) => match &self.function.blocks[b].instrs[i].op {
                Op::Box { operand } => self.type_of(operand) != Some(&Type::Str),
                Op::DynBinop {
                    op: OperatorCode::Add,
                    lhs,
                    rhs,
                } => {
                    self.refutes_string_box(lhs, depth + 1)
                        || self.refutes_string_box(rhs, depth + 1)
                }
                Op::Call { .. } => false,
                _ => true,
            },
        }
    }
}

/// The result type of `band`, `bor` and `bxor`: the type of their left
/// operand.
fn operands_result(op: &Op, defs: &HashMap<&str, Definition>) -> Option<Type> {
    match op {
        Op::Binary {
            op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
            lhs,
            ..
        } => defs.get(lhs.as_str())?.ty.clone(),
        _ => None,
    }
}

/// The dominators of every block, by the iterative data-flow algorithm: a
/// block with no predecessor is unreachable and every block dominates it.
fn dominators(preds: &[Vec<usize>]) -> Vec<HashSet<usize>> {
    let count = preds.len();
    let all: HashSet<usize> = (0..count).collect();
    let mut doms: Vec<HashSet<usize>> = vec![all.clone(); count];
    if count > 0 {
        doms[0] = HashSet::from([0]);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..count {
            let mut new = all.clone();
            for &p in &preds[b] {
                new.retain(|block| doms[p].contains(block));
            }
            new.insert(b);
            if new != doms[b] {
                doms[b] = new;
                changed = true;
            }
        }
    }
    doms
}
