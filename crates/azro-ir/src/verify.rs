//! The structural verifier of the Typed IR (slice 0): invariants V1 to V10 of
//! section 7 of `docs/architecture/TYPED_IR.md`, then the additional rules
//! R1 to R6 of task AZ-0022. [`verify_module`] stops at the first failure,
//! in the order of section 7; each invariant walks the functions, the blocks
//! and the instructions in textual order.

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::{
    BinaryOp, Block, FnName, Function, Instruction, Label, Module, Op, SlotId, SourceLoc,
    Terminator, Type, UnaryOp, ValueId,
};

const V1: (&str, &str) = ("V1", "definition before use");
const V2: (&str, &str) = ("V2", "operand types");
const V4: (&str, &str) = ("V4", "unique labels");
const V5: (&str, &str) = ("V5", "valid control flow");
const V6: (&str, &str) = ("V6", "error block");
const V7: (&str, &str) = ("V7", "return and entry");
const V9: (&str, &str) = ("V9", "slots");
const V10: (&str, &str) = ("V10", "power with an int result");
const R1: (&str, &str) = ("R1", "written result type");
const R2: (&str, &str) = ("R2", "union members");
const R3: (&str, &str) = ("R3", "source location");
const R4: (&str, &str) = ("R4", "slot declarations");
const R5: (&str, &str) = ("R5", "operand kinds");
const R6: (&str, &str) = ("R6", "block structure");

/// A failure of the verifier.
///
/// Its `Display` writes `typed-ir error <id> (<name>) at <position>: <message>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifierError {
    /// `V1` to `V10`, or `R1` to `R6`.
    pub id: &'static str,
    /// The name of the invariant of section 7, or of the additional rule.
    pub name: &'static str,
    /// What is wrong, with the names of the value, the slot or the block.
    pub message: String,
    /// `@function/block/index` for an instruction or a terminator,
    /// `@function/block` for a block, `@function` for a function, `@$slot`
    /// for a slot.
    pub position: String,
}

impl fmt::Display for VerifierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "typed-ir error {} ({}) at {}: {}",
            self.id, self.name, self.position, self.message
        )
    }
}

impl std::error::Error for VerifierError {}

/// Checks the IR of one module before lowering.
///
/// The invariants V1 to V10 of section 7 of the specification run first, in
/// its order, then the additional rules R1 to R6. The first failure stops
/// the verifier.
pub fn verify_module(module: &Module) -> Result<(), VerifierError> {
    let facts: Vec<FnFacts> = module.functions.iter().map(FnFacts::build).collect();
    for facts in &facts {
        definition_before_use(facts)?;
    }
    for facts in &facts {
        operand_types(module, facts)?;
    }
    for function in &module.functions {
        for block in &function.blocks {
            terminated_blocks(block)?;
        }
    }
    unique_labels(module)?;
    for facts in &facts {
        valid_control_flow(facts)?;
    }
    for function in &module.functions {
        error_block(function)?;
    }
    for (function, facts) in module.functions.iter().zip(&facts) {
        return_and_entry(function, facts)?;
    }
    no_analysis_type();
    slots(module)?;
    for facts in &facts {
        power_with_int_result(facts)?;
    }
    written_result_types(&facts)?;
    union_members(module)?;
    source_locations(module)?;
    slot_declarations(module)?;
    for facts in &facts {
        operand_kinds(facts)?;
    }
    block_structure(module)?;
    Ok(())
}

/// The report of one failure.
fn failure(rule: (&'static str, &'static str), position: String, message: String) -> VerifierError {
    VerifierError {
        id: rule.0,
        name: rule.1,
        message,
        position,
    }
}

/// The position `@function/block/index` of an instruction or of a terminator.
fn at(function: &FnName, block: &str, index: usize) -> String {
    format!("@{}/{block}/{index}", function.as_str())
}

/// The position `@function/block` of a block, or of the start of its block
/// for a parameter.
fn at_block(function: &FnName, block: &str) -> String {
    format!("@{}/{block}", function.as_str())
}

/// The position `@function` of a function.
fn at_function(function: &FnName) -> String {
    format!("@{}", function.as_str())
}

/// T3 (`TYPE_MODEL.md`, line 55): `s` is compatible with `t` when they are
/// the same type, when `t` is `dynamic`, when `s` is a union whose members
/// are all compatible with `t`, or when `t` is a union with a member
/// compatible with `s`.
fn compatible(s: &Type, t: &Type) -> bool {
    if s == t || matches!(t, Type::Dynamic) {
        return true;
    }
    match (s, t) {
        (Type::Union(members), _) => members.iter().all(|member| compatible(member, t)),
        (_, Type::Union(members)) => members.iter().any(|member| compatible(s, member)),
        _ => false,
    }
}

/// A box (section 3): `union(...)` or `dynamic`.
fn is_box(ty: &Type) -> bool {
    matches!(ty, Type::Union(_) | Type::Dynamic)
}

/// The rank of a type in the table of section 2 of `TYPE_MODEL.md`, the
/// order T1 keeps for the members of a union. A union and `dynamic` have
/// no rank: they are never members.
fn rank(ty: &Type) -> Option<usize> {
    match ty {
        Type::Int => Some(0),
        Type::Float => Some(1),
        Type::Bool => Some(2),
        Type::Str => Some(3),
        Type::None => Some(4),
        Type::Function => Some(5),
        Type::Union(_) | Type::Dynamic => None,
    }
}

/// A value an operation reads, and how a message names it: `role` alone
/// ("the callee"), or `role` and its number ("operand 2") when `number` is
/// not zero.
#[derive(Clone, Copy)]
struct Use<'a> {
    value: &'a ValueId,
    role: &'static str,
    number: usize,
}

impl Use<'_> {
    fn new<'a>(value: &'a ValueId, role: &'static str) -> Use<'a> {
        Use {
            value,
            role,
            number: 0,
        }
    }

    fn numbered<'a>(value: &'a ValueId, role: &'static str, number: usize) -> Use<'a> {
        Use {
            value,
            role,
            number,
        }
    }

    /// "operand 2", "the callee".
    fn named(&self) -> String {
        if self.number == 0 {
            self.role.to_owned()
        } else {
            format!("{} {}", self.role, self.number)
        }
    }
}

/// Every value an instruction reads.
fn op_uses(op: &Op) -> Vec<Use<'_>> {
    match op {
        Op::ConstInt(_)
        | Op::ConstFloat(_)
        | Op::ConstBool(_)
        | Op::ConstStr(_)
        | Op::ConstNone
        | Op::LoadGlobal { .. }
        | Op::LoadLocal { .. } => Vec::new(),
        Op::Box { operand }
        | Op::Unbox { operand }
        | Op::KindTest { operand, .. }
        | Op::StoreBox { operand, .. }
        | Op::Truthy { operand }
        | Op::DynTruthy { operand }
        | Op::Unary { operand, .. }
        | Op::DynUnop { operand, .. }
        | Op::Print { operand } => vec![Use::numbered(operand, "operand", 1)],
        Op::Binary { lhs, rhs, .. } | Op::DynBinop { lhs, rhs, .. } => {
            vec![
                Use::numbered(lhs, "operand", 1),
                Use::numbered(rhs, "operand", 2),
            ]
        }
        Op::Call { args, .. } => args
            .iter()
            .enumerate()
            .map(|(n, value)| Use::numbered(value, "argument", n + 1))
            .collect(),
        Op::DynCall {
            callee,
            args,
            kwargs,
        } => {
            let mut uses = vec![Use::new(callee, "the callee")];
            uses.extend(
                args.iter()
                    .enumerate()
                    .map(|(n, value)| Use::numbered(value, "argument", n + 1)),
            );
            uses.extend(
                kwargs
                    .iter()
                    .map(|kw| Use::new(&kw.value, "a keyword argument")),
            );
            uses
        }
    }
}

/// Every value a terminator reads.
fn term_uses(term: &Terminator) -> Vec<Use<'_>> {
    match term {
        Terminator::Jump { args, .. } => args
            .iter()
            .enumerate()
            .map(|(n, value)| Use::numbered(value, "argument", n + 1))
            .collect(),
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            ..
        } => {
            let mut uses = vec![Use::new(cond, "the condition")];
            let edges = [
                (then_edge, "argument of the first edge"),
                (else_edge, "argument of the second edge"),
            ];
            for (edge, role) in edges {
                uses.extend(
                    edge.args
                        .iter()
                        .enumerate()
                        .map(|(k, value)| Use::numbered(value, role, k + 1)),
                );
            }
            uses
        }
        Terminator::Ret {
            value: Some(value), ..
        } => vec![Use::new(value, "the returned value")],
        Terminator::RaiseType { lhs, rhs, .. } => {
            let mut uses = vec![Use::numbered(lhs, "operand", 1)];
            if let Some(rhs) = rhs {
                uses.push(Use::numbered(rhs, "operand", 2));
            }
            uses
        }
        Terminator::Ret { value: None, .. }
        | Terminator::RetErr
        | Terminator::Raise { .. }
        | Terminator::RaiseUndefined { .. } => Vec::new(),
    }
}

/// The opname of an instruction, as the textual form writes it.
fn op_name(op: &Op) -> String {
    let name = match op {
        Op::ConstInt(_) => "const.int",
        Op::ConstFloat(_) => "const.float",
        Op::ConstBool(_) => "const.bool",
        Op::ConstStr(_) => "const.str",
        Op::ConstNone => "const.none",
        Op::Box { .. } => "box",
        Op::Unbox { .. } => "unbox",
        Op::KindTest { .. } => "kind.test",
        Op::StoreBox { .. } => "store.box",
        Op::LoadGlobal { .. } => "load.global",
        Op::LoadLocal { .. } => "load.local",
        Op::Truthy { .. } => "truthy",
        Op::DynTruthy { .. } => "dyn.truthy",
        Op::Call { .. } => "call",
        Op::DynCall { .. } => "dyn.call",
        Op::Print { .. } => "print",
        Op::DynBinop { .. } => "dyn.binop",
        Op::DynUnop { .. } => "dyn.unop",
        Op::Unary { op, .. } => return op.to_string(),
        Op::Binary { op, .. } => return op.to_string(),
    };
    name.to_owned()
}

/// The name of a terminator, as the textual form writes it.
fn term_name(term: &Terminator) -> &'static str {
    match term {
        Terminator::Jump { .. } => "jump",
        Terminator::Br { .. } => "br",
        Terminator::Ret { .. } => "ret",
        Terminator::RetErr => "ret_err",
        Terminator::Raise { .. } => "raise",
        Terminator::RaiseType { .. } => "raise.type",
        Terminator::RaiseUndefined { .. } => "raise.undefined",
    }
}

/// The operand type of a typed unary operation.
fn unary_operand(op: UnaryOp) -> Type {
    match op {
        UnaryOp::B2I => Type::Bool,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::I2F => Type::Int,
        UnaryOp::FNeg => Type::Float,
    }
}

/// The result type the row of a unary operation fixes.
fn unary_result(op: UnaryOp) -> Type {
    match op {
        UnaryOp::I2F | UnaryOp::FNeg => Type::Float,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::B2I => Type::Int,
    }
}

/// The operand type of a typed binary operation. `None` for `band`, `bor`
/// and `bxor`, which have one row on `int` and one on `bool` (R5).
fn binary_operand(op: BinaryOp) -> Option<Type> {
    use BinaryOp::*;
    Some(match op {
        IAdd | ISub | IMul | IShl | IShr | ITrueDiv | IFloorDiv | IMod | IPow | IEq | INe | ILt
        | ILe | IGt | IGe => Type::Int,
        FAdd | FSub | FMul | FPow | FDiv | FFloorDiv | FMod | FEq | FNe | FLt | FLe | FGt | FGe => {
            Type::Float
        }
        SEq | SNe | SLt | SLe | SGt | SGe => Type::Str,
        BEq | BNe => Type::Bool,
        BAnd | BOr | BXor => return None,
    })
}

/// The result type the row of a binary operation fixes: `None` when the
/// written type selects the lowering (`ipow`) or when the operands give it
/// (`band`, `bor`, `bxor`).
fn binary_result(op: BinaryOp) -> Option<Type> {
    use BinaryOp::*;
    match op {
        BAnd | BOr | BXor | IPow => None,
        BEq | BNe | IEq | INe | ILt | ILe | IGt | IGe | FEq | FNe | FLt | FLe | FGt | FGe | SEq
        | SNe | SLt | SLe | SGt | SGe => Some(Type::Bool),
        ITrueDiv => Some(Type::Float),
        FAdd | FSub | FMul | FPow | FDiv | FFloorDiv | FMod => Some(Type::Float),
        IAdd | ISub | IMul | IShl | IShr | IFloorDiv | IMod => Some(Type::Int),
    }
}

/// The result type the row of an operation fixes: `None` when the written
/// type selects the lowering (`box`, `unbox`, `ipow`, `call`) or when the
/// row has no result.
fn row_result(op: &Op) -> Option<Type> {
    match op {
        Op::ConstInt(_) => Some(Type::Int),
        Op::ConstFloat(_) => Some(Type::Float),
        Op::ConstBool(_) => Some(Type::Bool),
        Op::ConstStr(_) => Some(Type::Str),
        Op::ConstNone => Some(Type::None),
        Op::KindTest { .. } | Op::Truthy { .. } | Op::DynTruthy { .. } => Some(Type::Bool),
        Op::LoadGlobal { .. } | Op::LoadLocal { .. } => Some(Type::Dynamic),
        Op::Unary { op, .. } => Some(unary_result(*op)),
        Op::Binary { op, .. } => binary_result(*op),
        Op::DynCall { .. } | Op::DynBinop { .. } | Op::DynUnop { .. } => Some(Type::Dynamic),
        Op::Box { .. } | Op::Unbox { .. } | Op::Call { .. } => None,
        Op::StoreBox { .. } | Op::Print { .. } => None,
    }
}

/// The blocks a terminator goes to.
fn edge_targets(term: &Terminator) -> Vec<&Label> {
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

/// Where a value is defined.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    /// A parameter of the block, defined at its start.
    Param(usize),
    /// The instruction at the index of the block.
    Instr(usize, usize),
}

/// One definition of a value.
struct Def {
    /// The type of the value, or `None` when the instruction that defines it
    /// writes no result type where its row requires one (R1 reports it).
    ty: Option<Type>,
    site: Site,
    /// The position of the definition.
    position: String,
}

/// What the verifier computes for one function before the checks: the
/// definition of every value, the index of the first block of each label,
/// the predecessors of every block and its dominators.
struct FnFacts<'a> {
    function: &'a Function,
    defs: HashMap<&'a str, Def>,
    labels: HashMap<&'a str, usize>,
    preds: Vec<Vec<usize>>,
    doms: Vec<HashSet<usize>>,
}

impl<'a> FnFacts<'a> {
    /// Records a definition; when a value is defined twice (V4 reports it),
    /// the first definition in textual order is the one kept.
    fn define(&mut self, key: &'a str, ty: Option<Type>, site: Site, position: String) {
        self.defs.entry(key).or_insert(Def { ty, site, position });
    }

    /// The type of a value, or `None` when the value has no type.
    fn type_of(&self, value: &ValueId) -> Option<&Type> {
        self.defs.get(value.as_str())?.ty.as_ref()
    }

    fn build(function: &'a Function) -> Self {
        let name = &function.name;
        let entry_label = function
            .blocks
            .first()
            .map_or("entry", |block| block.label.as_str());
        let mut facts = FnFacts {
            function,
            defs: HashMap::new(),
            labels: HashMap::new(),
            preds: Vec::new(),
            doms: Vec::new(),
        };
        for param in &function.params {
            let position = at_block(name, entry_label);
            facts.define(
                param.name.as_str(),
                Some(param.ty.clone()),
                Site::Param(0),
                position,
            );
        }
        for (b, block) in function.blocks.iter().enumerate() {
            facts.labels.entry(block.label.as_str()).or_insert(b);
            for param in &block.params {
                let position = at_block(name, block.label.as_str());
                facts.define(
                    param.name.as_str(),
                    Some(param.ty.clone()),
                    Site::Param(b),
                    position,
                );
            }
            for (index, instr) in block.instrs.iter().enumerate() {
                let Some(result) = &instr.result else {
                    continue;
                };
                let ty = instr
                    .ty
                    .clone()
                    .or_else(|| row_result(&instr.op))
                    .or_else(|| operands_result(&instr.op, &facts.defs));
                let position = at(name, block.label.as_str(), index);
                facts.define(result.as_str(), ty, Site::Instr(b, index), position);
            }
        }
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); function.blocks.len()];
        for (b, block) in function.blocks.iter().enumerate() {
            for target in edge_targets(&block.term) {
                if let Some(&t) = facts.labels.get(target.as_str()) {
                    preds[t].push(b);
                }
            }
        }
        facts.doms = dominators(&preds);
        facts.preds = preds;
        facts
    }
}

/// The result type of `band`, `bor` and `bxor`: the type of their left
/// operand, which R5 requires to be the type of the right one.
fn operands_result(op: &Op, defs: &HashMap<&str, Def>) -> Option<Type> {
    match op {
        Op::Binary {
            op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
            lhs,
            ..
        } => defs.get(lhs.as_str())?.ty.clone(),
        _ => None,
    }
}

/// The dominators of every block, by the iterative data-flow algorithm. A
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

/// V1: every operand is defined in the same function, earlier in the same
/// block or in a block that dominates the use.
fn definition_before_use(facts: &FnFacts) -> Result<(), VerifierError> {
    for (b, block) in facts.function.blocks.iter().enumerate() {
        for (index, instr) in block.instrs.iter().enumerate() {
            let name = op_name(&instr.op);
            for u in op_uses(&instr.op) {
                facts.defined_before(u, b, index, &name)?;
            }
        }
        let index = block.instrs.len();
        for u in term_uses(&block.term) {
            facts.defined_before(u, b, index, term_name(&block.term))?;
        }
    }
    Ok(())
}

impl FnFacts<'_> {
    /// V1 for one use at `block` and `index`; the index of a terminator is
    /// the length of its block.
    fn defined_before(
        &self,
        u: Use<'_>,
        block: usize,
        index: usize,
        op: &str,
    ) -> Result<(), VerifierError> {
        let function = self.function;
        let position = at(&function.name, function.blocks[block].label.as_str(), index);
        let Some(def) = self.defs.get(u.value.as_str()) else {
            let message = format!(
                "{} {} of {op} is not defined in {}",
                u.role, u.value, function.name
            );
            return Err(failure(V1, position, message));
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
        let message = format!(
            "{} {} of {op} is used before its definition at {}",
            u.role, u.value, def.position
        );
        Err(failure(V1, position, message))
    }
}

/// V2: every operand has the type its row declares, under the compatibility
/// of T3; a typed operation never consumes a `dynamic` value; a slot
/// receives a box.
fn operand_types(module: &Module, facts: &FnFacts) -> Result<(), VerifierError> {
    for block in facts.function.blocks.iter() {
        for (index, instr) in block.instrs.iter().enumerate() {
            let position = at(&facts.function.name, block.label.as_str(), index);
            let name = op_name(&instr.op);
            let want = |u: Use<'_>, expected: &Type| -> Result<(), VerifierError> {
                let Some(actual) = facts.type_of(u.value) else {
                    return Ok(());
                };
                if compatible(actual, expected) {
                    return Ok(());
                }
                let message = format!("{name} needs {expected} for {} and got {actual}", u.named());
                Err(failure(V2, position.clone(), message))
            };
            match &instr.op {
                Op::Box { operand } => {
                    if let (Some(actual), Some(Type::Union(members))) =
                        (facts.type_of(operand), &instr.ty)
                        && !members.contains(actual)
                    {
                        let message = format!(
                            "box of {operand} of type {actual} into {}, which has no member {actual}",
                            Type::Union(members.clone())
                        );
                        return Err(failure(V2, position, message));
                    }
                }
                Op::Unbox { operand } => {
                    if let (Some(actual), Some(member)) = (facts.type_of(operand), &instr.ty) {
                        let holds =
                            matches!(actual, Type::Union(members) if members.contains(member));
                        if !holds {
                            let message = if matches!(actual, Type::Union(_)) {
                                format!(
                                    "unbox of {operand} of type {actual} into {member}, which is not a member of the union"
                                )
                            } else {
                                format!(
                                    "unbox needs a union with the member {member} for operand 1 and got {actual}"
                                )
                            };
                            return Err(failure(V2, position, message));
                        }
                    }
                }
                Op::Unary { op, operand } => {
                    want(Use::numbered(operand, "operand", 1), &unary_operand(*op))?;
                }
                Op::Binary { op, lhs, rhs } => {
                    if let Some(expected) = binary_operand(*op) {
                        want(Use::numbered(lhs, "operand", 1), &expected)?;
                        want(Use::numbered(rhs, "operand", 2), &expected)?;
                    }
                }
                Op::Call { callee, args } => {
                    let message = call_types(module, facts, callee, args, &instr.ty);
                    if let Err(message) = message {
                        return Err(failure(V2, position, message));
                    }
                }
                Op::StoreBox { slot, operand } => {
                    if let Some(actual) = facts.type_of(operand)
                        && !is_box(actual)
                    {
                        let message = format!(
                            "store.box stores {operand} of type {actual} into {slot} and a slot receives a box"
                        );
                        return Err(failure(V2, position, message));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// V2 for a `call`: the callee is a function of the module, the arguments
/// match its parameters in number and in type, and the written result type
/// is its result type. `Err` carries the message.
fn call_types(
    module: &Module,
    facts: &FnFacts,
    callee: &FnName,
    args: &[ValueId],
    written: &Option<Type>,
) -> Result<(), String> {
    let Some(target) = module.functions.iter().find(|f| f.name == *callee) else {
        return Err(format!(
            "call names {callee}, which is not a function of the module"
        ));
    };
    if args.len() != target.params.len() {
        return Err(format!(
            "call passes {} argument(s) and {} takes {} parameter(s)",
            args.len(),
            target.name,
            target.params.len()
        ));
    }
    for (n, (arg, param)) in args.iter().zip(&target.params).enumerate() {
        if let Some(actual) = facts.type_of(arg)
            && !compatible(actual, &param.ty)
        {
            return Err(format!(
                "call needs {} for argument {} and got {actual}",
                param.ty,
                n + 1
            ));
        }
    }
    if let Some(written) = written
        && *written != target.result
    {
        return Err(format!(
            "call declares the result type {written} and {} returns {}",
            target.name, target.result
        ));
    }
    Ok(())
}

/// V3: every block ends with exactly one terminator and no instruction
/// follows it. A [`Block`] keeps its terminator in its own field, after its
/// instructions, so the invariant holds for every value of the structure:
/// no program can fail it.
fn terminated_blocks(block: &Block) -> Result<(), VerifierError> {
    let _ = &block.term;
    Ok(())
}

/// V4: block labels are unique in a function, function and slot names are
/// unique in a module, and a value has one definition.
fn unique_labels(module: &Module) -> Result<(), VerifierError> {
    let mut slots: HashSet<&str> = HashSet::new();
    for slot in &module.slots {
        if !slots.insert(slot.name.as_str()) {
            let message = format!("slot {} is declared twice in the module", slot.name);
            return Err(failure(V4, format!("@{}", slot.name), message));
        }
    }
    let mut functions: HashSet<&str> = HashSet::new();
    for function in &module.functions {
        if !functions.insert(function.name.as_str()) {
            let message = format!("function {} is declared twice in the module", function.name);
            return Err(failure(V4, at_function(&function.name), message));
        }
        unique_in_function(function)?;
    }
    Ok(())
}

/// V4 for one definition: `values` holds the position of the first
/// definition of every value met so far.
fn define_once<'a>(
    values: &mut HashMap<&'a str, String>,
    value: &'a ValueId,
    position: String,
    function: &FnName,
) -> Result<(), VerifierError> {
    if let Some(first) = values.insert(value.as_str(), position.clone()) {
        let message = format!(
            "value {value} is defined a second time in {function}, after its definition at {first}"
        );
        return Err(failure(V4, position, message));
    }
    Ok(())
}

fn unique_in_function(function: &Function) -> Result<(), VerifierError> {
    let mut labels: HashSet<&str> = HashSet::new();
    let mut values: HashMap<&str, String> = HashMap::new();
    let entry_label = function
        .blocks
        .first()
        .map_or("entry", |block| block.label.as_str());
    for param in &function.params {
        let position = at_block(&function.name, entry_label);
        define_once(&mut values, &param.name, position, &function.name)?;
    }
    for block in &function.blocks {
        let label = block.label.as_str();
        if !labels.insert(label) {
            let message = format!("block label {label} is declared twice in {}", function.name);
            return Err(failure(V4, at_block(&function.name, label), message));
        }
        for param in &block.params {
            let position = at_block(&function.name, label);
            define_once(&mut values, &param.name, position, &function.name)?;
        }
        for (index, instr) in block.instrs.iter().enumerate() {
            if let Some(result) = &instr.result {
                let position = at(&function.name, label, index);
                define_once(&mut values, result, position, &function.name)?;
            }
        }
    }
    Ok(())
}

/// V5: every target is a block of the same function other than `entry`, the
/// arguments of an edge match the parameters of the target in number and
/// type, the two targets of a `br` are distinct, and no written edge goes
/// to `err`.
fn valid_control_flow(facts: &FnFacts) -> Result<(), VerifierError> {
    for (b, block) in facts.function.blocks.iter().enumerate() {
        let index = block.instrs.len();
        match &block.term {
            Terminator::Jump { target, args, .. } => {
                check_edge(facts, b, index, target, args, "the jump")?;
            }
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                check_edge(
                    facts,
                    b,
                    index,
                    &then_edge.target,
                    &then_edge.args,
                    "the first edge of the br",
                )?;
                check_edge(
                    facts,
                    b,
                    index,
                    &else_edge.target,
                    &else_edge.args,
                    "the second edge of the br",
                )?;
                if then_edge.target == else_edge.target {
                    let position = at(&facts.function.name, block.label.as_str(), index);
                    let message = format!(
                        "the two edges of the br go to the same block {}",
                        then_edge.target
                    );
                    return Err(failure(V5, position, message));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// V5 for one edge; `what` names the terminator in a message.
fn check_edge(
    facts: &FnFacts,
    b: usize,
    index: usize,
    target: &Label,
    args: &[ValueId],
    what: &str,
) -> Result<(), VerifierError> {
    let function = facts.function;
    let position = at(&function.name, function.blocks[b].label.as_str(), index);
    let Some(&t) = facts.labels.get(target.as_str()) else {
        let message = format!(
            "{what} targets {target}, which is not a block of {}",
            function.name
        );
        return Err(failure(V5, position, message));
    };
    if t == 0 {
        let message = format!(
            "{what} targets {target}, the entry block of {}",
            function.name
        );
        return Err(failure(V5, position, message));
    }
    if target.as_str() == "err" {
        let message =
            format!("{what} targets the err block: only the implicit error edges go to err");
        return Err(failure(V5, position, message));
    }
    let dest = &function.blocks[t];
    if args.len() != dest.params.len() {
        let message = format!(
            "{what} passes {} argument(s) and block {target} takes {} parameter(s)",
            args.len(),
            dest.params.len()
        );
        return Err(failure(V5, position, message));
    }
    for (n, (arg, param)) in args.iter().zip(&dest.params).enumerate() {
        if let Some(actual) = facts.type_of(arg)
            && !compatible(actual, &param.ty)
        {
            let message = format!(
                "argument {} of {what} has type {actual} and block {target} takes {}",
                n + 1,
                param.ty
            );
            return Err(failure(V5, position, message));
        }
    }
    Ok(())
}

/// Whether an instruction raises: the Raises column of its row is not "no"
/// (common rule 2, line 85). `dyn.truthy` is counted as raising although its
/// column says "no": its lowering takes the error edge on a status other
/// than `AZ_OK` (line 122).
fn raises(op: &Op) -> bool {
    match op {
        Op::Unbox { .. }
        | Op::LoadGlobal { .. }
        | Op::LoadLocal { .. }
        | Op::DynTruthy { .. }
        | Op::Call { .. }
        | Op::DynCall { .. }
        | Op::Print { .. }
        | Op::DynBinop { .. }
        | Op::DynUnop { .. } => true,
        Op::Binary { op, .. } => matches!(
            op,
            BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod
        ),
        _ => false,
    }
}

/// Whether a terminator is one of the three `raise` terminators of 4.12.
fn is_raise(term: &Terminator) -> bool {
    matches!(
        term,
        Terminator::Raise { .. } | Terminator::RaiseType { .. } | Terminator::RaiseUndefined { .. }
    )
}

/// The first raising instruction or `raise` terminator of a function, in
/// textual order, with what it is and its position.
fn first_raising(function: &Function) -> Option<(String, String)> {
    for block in &function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            if raises(&instr.op) {
                let what = format!("a raising instruction, {}", op_name(&instr.op));
                let position = at(&function.name, block.label.as_str(), index);
                return Some((what, position));
            }
        }
        if is_raise(&block.term) {
            let position = at(&function.name, block.label.as_str(), block.instrs.len());
            return Some(("a raise terminator".to_owned(), position));
        }
    }
    None
}

/// Whether the `err` block has no parameter, no instruction and ends with
/// `ret_err`.
fn error_block_is_bare(err: &Block) -> bool {
    err.params.is_empty() && err.instrs.is_empty() && err.term == Terminator::RetErr
}

/// V6: a function has at most one block named `err` (V4 reports two, since
/// labels are unique); a function with a raising instruction or a `raise`
/// terminator has one; the `err` block has no parameters and holds only
/// `ret_err`.
fn error_block(function: &Function) -> Result<(), VerifierError> {
    let err = function
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "err");
    let Some(err) = err else {
        if let Some((what, position)) = first_raising(function) {
            let message = format!("{} has {what} and no err block", function.name);
            return Err(failure(V6, position, message));
        }
        return Ok(());
    };
    if error_block_is_bare(err) {
        return Ok(());
    }
    let message = if !err.params.is_empty() {
        format!(
            "the err block of {} declares {} parameter(s) and must hold only ret_err",
            function.name,
            err.params.len()
        )
    } else if let Some(instr) = err.instrs.first() {
        format!(
            "the err block of {} holds {} and must hold only ret_err",
            function.name,
            op_name(&instr.op)
        )
    } else {
        format!(
            "the err block of {} ends with {} and must hold only ret_err",
            function.name,
            term_name(&err.term)
        )
    };
    Err(failure(V6, at_block(&function.name, "err"), message))
}

/// V7: the operand of `ret` is compatible with the result type of the
/// function, `ret` stands alone only when the result type is `none`, and the
/// parameters of `entry` are the parameters of the function: the entry block
/// declares none of its own.
fn return_and_entry(function: &Function, facts: &FnFacts) -> Result<(), VerifierError> {
    if let Some(entry) = function.blocks.first()
        && !entry.params.is_empty()
    {
        let message = format!(
            "the entry block of {} declares {} parameter(s): the parameters of a function are declared on the function",
            function.name,
            entry.params.len()
        );
        return Err(failure(
            V7,
            at_block(&function.name, entry.label.as_str()),
            message,
        ));
    }
    for block in &function.blocks {
        let Terminator::Ret { value, .. } = &block.term else {
            continue;
        };
        let position = at(&function.name, block.label.as_str(), block.instrs.len());
        let message = match (value, &function.result) {
            (Some(_), Type::None) => Some(format!(
                "ret returns a value in {}, which returns none",
                function.name
            )),
            (Some(value), result) => facts
                .type_of(value)
                .filter(|actual| !compatible(actual, result))
                .map(|actual| {
                    format!(
                        "ret returns {actual} and {} returns {result}",
                        function.name
                    )
                }),
            (None, Type::None) => None,
            (None, result) => Some(format!(
                "ret returns no value and {} returns {result}",
                function.name
            )),
        };
        if let Some(message) = message {
            return Err(failure(V7, position, message));
        }
    }
    Ok(())
}

/// V8: no instruction in reachable code reads or produces a value of type
/// `error` or `never`. Neither is a variant of [`Type`] (`lib.rs`), so no
/// value of the IR can have either: the invariant holds for every module and
/// no program can fail it.
fn no_analysis_type() {}

/// The function of the module, other than `function`, that declares the
/// slot as a function-local slot.
fn foreign_slot<'m>(
    module: &'m Module,
    function: &Function,
    slot: &SlotId,
) -> Option<&'m Function> {
    module
        .functions
        .iter()
        .find(|other| other.name != function.name && other.slots.iter().any(|s| s.name == *slot))
}

/// V9: a load or a store names a declared slot, and a function-local slot
/// is used only inside its function. A name is looked up in the slots of
/// the function first, then in the slots of the module. `load.global` reads
/// a module-level slot (T23) and `load.local` a function-local one (T8).
fn slots(module: &Module) -> Result<(), VerifierError> {
    for function in &module.functions {
        let module_slots: HashSet<&str> =
            module.slots.iter().map(|slot| slot.name.as_str()).collect();
        let local_slots: HashSet<&str> = function
            .slots
            .iter()
            .map(|slot| slot.name.as_str())
            .collect();
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&function.name, block.label.as_str(), index);
                let name = op_name(&instr.op);
                let undeclared = |slot: &SlotId| match foreign_slot(module, function, slot) {
                    Some(other) => format!(
                        "{name} names {slot}, which is a slot of {} and not a slot declared before {}",
                        other.name, function.name
                    ),
                    None => format!(
                        "{name} names {slot}, which is not a slot declared before {}",
                        function.name
                    ),
                };
                let not_module = |slot: &SlotId| {
                    format!("{name} names {slot}, which is not a module-level slot")
                };
                let message = match &instr.op {
                    Op::StoreBox { slot, .. } => {
                        if !local_slots.contains(slot.as_str())
                            && !module_slots.contains(slot.as_str())
                        {
                            Some(undeclared(slot))
                        } else {
                            None
                        }
                    }
                    Op::LoadGlobal { slot } => {
                        if module_slots.contains(slot.as_str()) {
                            None
                        } else {
                            Some(not_module(slot))
                        }
                    }
                    Op::LoadLocal {
                        slot, module_slot, ..
                    } => {
                        if !local_slots.contains(slot.as_str()) {
                            Some(format!(
                                "{name} names {slot}, which is not a slot of {}",
                                function.name
                            ))
                        } else if let Some(m) = module_slot
                            && !module_slots.contains(m.as_str())
                        {
                            Some(not_module(m))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(message) = message {
                    return Err(failure(V9, position, message));
                }
            }
        }
    }
    Ok(())
}

/// V10: `ipow` with result `int` requires an exponent operand that is
/// `const.int` of at least 0.
fn power_with_int_result(facts: &FnFacts) -> Result<(), VerifierError> {
    for block in &facts.function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            let Op::Binary {
                op: BinaryOp::IPow,
                rhs,
                ..
            } = &instr.op
            else {
                continue;
            };
            if instr.ty.as_ref() != Some(&Type::Int) {
                continue;
            }
            let exponent: Option<&Instruction> =
                match facts.defs.get(rhs.as_str()).map(|def| def.site) {
                    Some(Site::Instr(b, i)) => facts
                        .function
                        .blocks
                        .get(b)
                        .and_then(|block| block.instrs.get(i)),
                    _ => None,
                };
            let constant = match exponent.map(|def| &def.op) {
                Some(Op::ConstInt(n)) if *n >= 0 => None,
                Some(Op::ConstInt(n)) => Some(format!("= const.int {n}")),
                _ => Some("is not a constant int".to_owned()),
            };
            if let Some(constant) = constant {
                let message = format!(
                    "ipow returns int with the exponent {rhs} {constant}; use union(int, float)"
                );
                let position = at(&facts.function.name, block.label.as_str(), index);
                return Err(failure(V10, position, message));
            }
        }
    }
    Ok(())
}

/// R1: a written result type equals the type its row fixes; the rows whose
/// written type selects a lowering (`box`, `unbox`, `ipow`, `call`) always
/// have one; an instruction whose row has a result defines a value, and
/// `store.box` and `print` define none.
fn written_result_types(facts: &[FnFacts]) -> Result<(), VerifierError> {
    for facts in facts {
        for block in &facts.function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&facts.function.name, block.label.as_str(), index);
                let name = op_name(&instr.op);
                if instr.result.is_none()
                    && !matches!(instr.op, Op::StoreBox { .. } | Op::Print { .. })
                {
                    let message = format!("{name} defines no value and its row has one");
                    return Err(failure(R1, position, message));
                }
                let message = match &instr.op {
                    Op::StoreBox { .. } | Op::Print { .. } => match (&instr.ty, &instr.result) {
                        (Some(written), _) => Some(format!(
                            "{name} writes the result type {written} and its row has no result"
                        )),
                        (None, Some(result)) => {
                            Some(format!("{name} defines {result} and its row has no result"))
                        }
                        (None, None) => None,
                    },
                    Op::Box { .. } => match &instr.ty {
                        None => Some(format!(
                            "{name} writes no result type; its row requires one after ->"
                        )),
                        Some(Type::Dynamic | Type::Union(_)) => None,
                        Some(written) => Some(format!(
                            "{name} writes the result type {written} and its row gives dynamic or a union(...) that has the type of its operand"
                        )),
                    },
                    Op::Unbox { .. } | Op::Call { .. } => instr.ty.is_none().then(|| {
                        format!("{name} writes no result type; its row requires one after ->")
                    }),
                    Op::Binary {
                        op: BinaryOp::IPow, ..
                    } => match &instr.ty {
                        None => Some(
                            "ipow writes no result type; its rows give int or union(int, float)"
                                .to_owned(),
                        ),
                        Some(Type::Int) => None,
                        Some(Type::Union(members))
                            if members.len() == 2
                                && members[0] == Type::Int
                                && members[1] == Type::Float =>
                        {
                            None
                        }
                        Some(written) => Some(format!(
                            "ipow writes the result type {written}; its rows give int or union(int, float)"
                        )),
                    },
                    Op::Binary {
                        op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
                        lhs,
                        ..
                    } => match (instr.ty.as_ref(), facts.type_of(lhs)) {
                        (Some(written @ (Type::Int | Type::Bool)), Some(actual))
                            if written != actual =>
                        {
                            Some(format!(
                                "{name} writes the result type {written} and takes {actual} operands"
                            ))
                        }
                        (Some(Type::Int | Type::Bool), _) => None,
                        (Some(written), _) => Some(format!(
                            "{name} writes the result type {written}; its row gives the type of its operands, int or bool"
                        )),
                        (None, _) => None,
                    },
                    _ => match (&instr.ty, row_result(&instr.op)) {
                        (Some(written), Some(fixed)) if written != &fixed => Some(format!(
                            "{name} writes the result type {written} and its row gives {fixed}"
                        )),
                        _ => None,
                    },
                };
                if let Some(message) = message {
                    return Err(failure(R1, position, message));
                }
            }
        }
    }
    Ok(())
}

/// R2 for one written type at a position: a `union(...)` has one to four
/// members, in the table order of T1, without a repeated member and without
/// `dynamic` (or a union) as a member.
fn check_union(ty: &Type, position: String) -> Result<(), VerifierError> {
    let Type::Union(members) = ty else {
        return Ok(());
    };
    let fail = |message: String| failure(R2, position.clone(), message);
    if members.is_empty() {
        let message = format!("{ty} has no member; a union has one to four members");
        return Err(fail(message));
    }
    if members.len() > 4 {
        let message = format!(
            "{ty} has {} members; a union has at most four",
            members.len()
        );
        return Err(fail(message));
    }
    for (n, member) in members.iter().enumerate() {
        let message = match member {
            Type::Dynamic => Some(format!("{ty} has dynamic as member {}", n + 1)),
            Type::Union(_) => Some(format!(
                "{ty} has a union as member {}; a union never contains a union",
                n + 1
            )),
            _ => None,
        };
        if let Some(message) = message {
            return Err(fail(message));
        }
    }
    for pair in members.windows(2) {
        if rank(&pair[0]) >= rank(&pair[1]) {
            let message = if pair[0] == pair[1] {
                format!("{ty} repeats the member {}", pair[0])
            } else {
                format!(
                    "{ty} is not in the table order of T1: {} comes before {}",
                    pair[1], pair[0]
                )
            };
            return Err(fail(message));
        }
    }
    Ok(())
}

/// R2: every type written in the module is a union the analysis builds.
fn union_members(module: &Module) -> Result<(), VerifierError> {
    for function in &module.functions {
        let entry_label = function
            .blocks
            .first()
            .map_or("entry", |block| block.label.as_str());
        for param in &function.params {
            check_union(&param.ty, at_block(&function.name, entry_label))?;
        }
        check_union(&function.result, at_function(&function.name))?;
        for block in &function.blocks {
            let label = block.label.as_str();
            for param in &block.params {
                check_union(&param.ty, at_block(&function.name, label))?;
            }
            for (index, instr) in block.instrs.iter().enumerate() {
                if let Some(ty) = &instr.ty {
                    check_union(ty, at(&function.name, label, index))?;
                }
            }
        }
    }
    Ok(())
}

/// R3 for one source location: its line and its column are at least 1.
fn check_location(loc: &SourceLoc, position: String) -> Result<(), VerifierError> {
    let message = if loc.line == 0 {
        Some(format!("the location {loc} has a line below 1"))
    } else if loc.column == 0 {
        Some(format!("the location {loc} has a column below 1"))
    } else {
        None
    };
    match message {
        Some(message) => Err(failure(R3, position, message)),
        None => Ok(()),
    }
}

/// R3: every source location of the module is 1-based.
fn source_locations(module: &Module) -> Result<(), VerifierError> {
    for function in &module.functions {
        if let Some(loc) = function.loc {
            check_location(&loc, at_function(&function.name))?;
        }
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                check_location(&instr.loc, at(&function.name, block.label.as_str(), index))?;
            }
            let position = at(&function.name, block.label.as_str(), block.instrs.len());
            match &block.term {
                Terminator::Jump { loc, .. }
                | Terminator::Br { loc, .. }
                | Terminator::Ret { loc, .. }
                | Terminator::Raise { loc, .. }
                | Terminator::RaiseType { loc, .. }
                | Terminator::RaiseUndefined { loc, .. } => check_location(loc, position)?,
                Terminator::RetErr => {}
            }
        }
    }
    Ok(())
}

/// R4: a slot is declared once in a module (V4) and once in a function; a
/// function-local slot and a module-level slot never have the same name.
fn slot_declarations(module: &Module) -> Result<(), VerifierError> {
    let module_slots: HashSet<&str> = module.slots.iter().map(|slot| slot.name.as_str()).collect();
    let mut local_slots: HashSet<&str> = HashSet::new();
    for function in &module.functions {
        let mut function_slots: HashSet<&str> = HashSet::new();
        for slot in &function.slots {
            let position = format!("@{}", slot.name);
            let seen_in_function = !function_slots.insert(slot.name.as_str());
            let seen_in_module = !local_slots.insert(slot.name.as_str());
            let message = if seen_in_function {
                Some(format!(
                    "slot {} is declared twice in {}",
                    slot.name, function.name
                ))
            } else if seen_in_module {
                Some(format!(
                    "slot {} is declared in {} and in another function of the module",
                    slot.name, function.name
                ))
            } else if module_slots.contains(slot.name.as_str()) {
                Some(format!(
                    "slot {} is declared in {} and at the module level",
                    slot.name, function.name
                ))
            } else {
                None
            };
            if let Some(message) = message {
                return Err(failure(R4, position, message));
            }
        }
    }
    Ok(())
}

/// Whether a type is one of the five a `box` or a `truthy` takes.
fn is_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Int | Type::Float | Type::Bool | Type::Str | Type::None
    )
}

const A_BOX: &str = "a box, union(...) or dynamic";

/// R5: the operands of an instruction match the operand kinds of its row,
/// which the compatibility of T3 alone does not ensure.
fn operand_kinds(facts: &FnFacts) -> Result<(), VerifierError> {
    for block in &facts.function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            let position = at(&facts.function.name, block.label.as_str(), index);
            let name = op_name(&instr.op);
            let takes =
                |u: Use<'_>, expected: &str, ok: fn(&Type) -> bool| -> Result<(), VerifierError> {
                    let Some(actual) = facts.type_of(u.value) else {
                        return Ok(());
                    };
                    if ok(actual) {
                        return Ok(());
                    }
                    let message =
                        format!("{name} takes {expected} for {} and got {actual}", u.named());
                    Err(failure(R5, position.clone(), message))
                };
            fn operand(value: &ValueId, n: usize) -> Use<'_> {
                Use::numbered(value, "operand", n)
            }
            match &instr.op {
                Op::Box { operand: value } => takes(
                    operand(value, 1),
                    "int, float, bool, str or none",
                    is_scalar,
                )?,
                Op::Truthy { operand: value } => takes(
                    operand(value, 1),
                    "bool, int, float, str or none",
                    is_scalar,
                )?,
                Op::DynTruthy { operand: value } => takes(operand(value, 1), "dynamic", |ty| {
                    matches!(ty, Type::Dynamic)
                })?,
                Op::KindTest { operand: value, .. }
                | Op::Print { operand: value }
                | Op::DynUnop { operand: value, .. } => takes(operand(value, 1), A_BOX, is_box)?,
                Op::DynBinop { lhs, rhs, .. } => {
                    takes(operand(lhs, 1), A_BOX, is_box)?;
                    takes(operand(rhs, 2), A_BOX, is_box)?;
                }
                Op::DynCall {
                    callee,
                    args,
                    kwargs,
                } => {
                    takes(Use::new(callee, "the callee"), A_BOX, is_box)?;
                    for (n, arg) in args.iter().enumerate() {
                        takes(Use::numbered(arg, "argument", n + 1), A_BOX, is_box)?;
                    }
                    for kw in kwargs {
                        takes(Use::new(&kw.value, "a keyword argument"), A_BOX, is_box)?;
                    }
                }
                Op::Binary {
                    op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
                    lhs,
                    rhs,
                } => {
                    if let (Some(l), Some(r)) = (facts.type_of(lhs), facts.type_of(rhs))
                        && !matches!((l, r), (Type::Int, Type::Int) | (Type::Bool, Type::Bool))
                    {
                        let message = format!(
                            "{name} takes two int or two bool and got {l} for operand 1 and {r} for operand 2"
                        );
                        return Err(failure(R5, position.clone(), message));
                    }
                }
                _ => {}
            }
        }

        let index = block.instrs.len();
        let position = at(&facts.function.name, block.label.as_str(), index);
        let boxed = |value: &ValueId, named: &str| -> Result<(), VerifierError> {
            if let Some(actual) = facts.type_of(value)
                && !is_box(actual)
            {
                let message = format!("raise.type takes {A_BOX} for {named} and got {actual}");
                return Err(failure(R5, position.clone(), message));
            }
            Ok(())
        };
        match &block.term {
            Terminator::Br { cond, .. } => {
                if let Some(actual) = facts.type_of(cond)
                    && !matches!(actual, Type::Bool)
                {
                    let message = format!("br takes bool for the condition and got {actual}");
                    return Err(failure(R5, position, message));
                }
            }
            Terminator::RaiseType { lhs, rhs, .. } => {
                boxed(lhs, "operand 1")?;
                if let Some(rhs) = rhs {
                    boxed(rhs, "operand 2")?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// R6: the first block is named `entry`; a label is a non-empty name; a
/// block named `err` has no parameters, no instruction and the terminator
/// `ret_err`; a function that has a block named `err` has a raising
/// instruction or a `raise` terminator; the module body `@module` has the
/// result type `none` (section 5, line 237).
fn block_structure(module: &Module) -> Result<(), VerifierError> {
    for function in &module.functions {
        if function.name.as_str() == "module" && function.result != Type::None {
            let message = format!(
                "the module body {} has the result type {} and not none",
                function.name, function.result
            );
            return Err(failure(R6, at_function(&function.name), message));
        }
        let Some(entry) = function.blocks.first() else {
            let message = format!("function {} has no block", function.name);
            return Err(failure(R6, at_function(&function.name), message));
        };
        if entry.label.as_str() != "entry" {
            let message = format!(
                "the first block of {} is named {} and not entry",
                function.name, entry.label
            );
            return Err(failure(R6, at_function(&function.name), message));
        }
        for block in &function.blocks {
            if block.label.as_str().is_empty() {
                let message = format!("a block of {} has an empty label", function.name);
                return Err(failure(R6, at_function(&function.name), message));
            }
        }
        let err = function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == "err");
        let Some(err) = err else {
            continue;
        };
        let position = at_block(&function.name, "err");
        if !error_block_is_bare(err) {
            let message = format!(
                "the err block of {} must be empty and end with ret_err",
                function.name
            );
            return Err(failure(R6, position, message));
        }
        if first_raising(function).is_none() {
            let message = format!(
                "{} has an err block and no raising instruction or raise terminator",
                function.name
            );
            return Err(failure(R6, position, message));
        }
    }
    Ok(())
}
