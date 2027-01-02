//! The primitives of the builder, through which every module of the translation builds the Typed
//! IR: a fresh value, name or label; an instruction emitted and a value computed (`emit`,
//! `compute`, `compute_typed`, `compute_open`; [`raises`] and [`value_type`]), a block opened,
//! taken back and closed (`start`, `take`, `close`, `terminate`), the type of a value, the next
//! point and the function assembled at the end (`type_of`, `point`, `record_return`, `finish`).
//! It reads the blocks, the environment, the types and the result flags of `Builder`.

use std::collections::{BTreeMap, BTreeSet};

use azro_ast::{FnDef, Span};
use azro_ir::{
    BinaryOp, Block, FnName, Function, Instruction, Label, Op, Param, Terminator, Type,
    UnaryOp as IrUnaryOp, ValueId,
};

use super::{Builder, Pending, nullable};

/// Whether an instruction raises (`TYPED_IR.md`, common rule 2 of section 4):
/// its error edge goes to the `err` block of its function. These are the
/// raising instructions the fragment emits; the verifier counts the same.
pub(super) fn raises(op: &Op) -> bool {
    match op {
        // A guarded call sends its error to its catch target (AZ-0157).
        Op::Call { catch: None, .. } => true,
        // R42 builds a managed string: a failed allocation takes the error
        // edge, so a function with a `catch` block has its `err` block.
        Op::ErrTake => true,
        Op::Print { .. } => true,
        // R20 returns a status: a failed allocation takes the error edge.
        Op::MemBlockAlloc { .. } => true,
        // A module-level binding read inside a function (AZ-0149): R14 on a
        // slot nothing stored yet, and R16 for the unbox of its box.
        Op::LoadGlobal { .. } | Op::Unbox { .. } => true,
        // The concatenation (AZ-0140, slice (c)): R18 returns a status, its
        // lowering takes the error edge, and the verifier counts `dyn.binop`
        // as raising (V6); a function that holds one has its `err` block.
        Op::DynBinop { .. } | Op::DynUnop { .. } | Op::DynTruthy { .. } => true,
        // The list services return a status (R23 to R27; AZ-0099, slice 4b),
        // and R45 returns one for a tuple (AZ-0159).
        Op::ListNew { .. }
        | Op::TupleNew { .. }
        | Op::ListLen { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrLen { .. }
        | Op::StrRepeat { .. }
        // R60 to R62 return a status too (AZ-0171).
        | Op::StrUpper { .. }
        | Op::StrSplit { .. }
        | Op::StrFind { .. }
        | Op::StrOrd { .. }
        // R64 and R65 return a status too (AZ-0342).
        | Op::IntChr { .. }
        | Op::IntHex { .. }
        | Op::ListGet { .. }
        | Op::ListSet { .. }
        | Op::ListAppend { .. } => true,
        // The dict services return a status (R28 to R32; AZ-0099, slice 4d).
        Op::DictNew { .. }
        | Op::DictLen { .. }
        | Op::DictGet { .. }
        | Op::DictSet { .. }
        | Op::DictHas { .. } => true,
        // R46 to R50 return a status (AZ-0158): the class forms take the
        // error edge on a failure, as the collection forms do.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceSet { .. }
        | Op::InstanceCall { .. } => true,
        // R13 and R38 return a status (AZ-0066, slice 1): a call through a
        // value and the callback forms take the error edge on a failure.
        Op::DynCall { .. }
        | Op::ListMap { .. }
        | Op::ListFilter { .. }
        | Op::FnClosure { .. }
        | Op::ClosureGet { .. } => true,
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

fn value_type(op: &Op) -> Type {
    match op {
        Op::ConstInt(_) => Type::Int,
        Op::ConstFloat(_) => Type::Float,
        Op::ConstBool(_) => Type::Bool,
        Op::ConstStr(_) => Type::Str,
        Op::ConstNone => Type::None,
        Op::Unary { op, .. } => match op {
            IrUnaryOp::I2F | IrUnaryOp::FNeg | IrUnaryOp::FSqrt => Type::Float,
            _ => Type::Int,
        },
        Op::Binary { op, .. } => match op {
            BinaryOp::IEq
            | BinaryOp::INe
            | BinaryOp::ILt
            | BinaryOp::ILe
            | BinaryOp::IGt
            | BinaryOp::IGe
            | BinaryOp::BEq
            | BinaryOp::BNe
            | BinaryOp::FEq
            | BinaryOp::FNe
            | BinaryOp::FLt
            | BinaryOp::FLe
            | BinaryOp::FGt
            | BinaryOp::FGe
            | BinaryOp::SEq
            | BinaryOp::SNe
            | BinaryOp::SLt
            | BinaryOp::SLe
            | BinaryOp::SGt
            | BinaryOp::SGe => Type::Bool,
            // The rows whose result is a `float`: the true division of two
            // ints and the arithmetic on floats.
            BinaryOp::ITrueDiv
            | BinaryOp::FAdd
            | BinaryOp::FSub
            | BinaryOp::FMul
            | BinaryOp::FPow
            | BinaryOp::FDiv
            | BinaryOp::FFloorDiv
            | BinaryOp::FMod => Type::Float,
            _ => Type::Int,
        },
        Op::Call { .. } => Type::Dynamic,
        Op::FnRef { .. } | Op::FnClosure { .. } => Type::Function,
        Op::ClosureGet { .. } => Type::Dynamic,
        _ => Type::Dynamic,
    }
}

impl<'a> Builder<'a> {
    /// The point the next instruction of the open block has.
    pub(super) fn point(&self) -> crate::IrPoint {
        crate::IrPoint {
            block: self.current.label.as_str().to_owned(),
            index: self.current.instrs.len(),
        }
    }
    /// Whether the function is translated for the native entry.
    pub(super) fn executable(&self) -> bool {
        self.results.is_some()
    }
    /// `%v = op -> ty`: a value whose result type is written (R1).
    pub(super) fn compute_typed(&mut self, prefix: &str, op: Op, ty: Type, span: Span) -> ValueId {
        let value = self.fresh_value(prefix);
        self.types.insert(value.clone(), ty.clone());
        self.emit(Some(value.clone()), Some(ty), op, span);
        value
    }
    /// A call of a function whose result is not settled: its type is open.
    pub(super) fn compute_open(&mut self, prefix: &str, op: Op, span: Span) -> ValueId {
        let value = self.compute(prefix, op, span);
        self.unknown.insert(value.clone());
        value
    }
    pub(super) fn is_parameter(&self, name: &str) -> bool {
        self.parameters.iter().any(|param| param == name)
    }
    /// Whether a function of the file is named `name`.
    pub(super) fn is_function_of_file(&self, name: &str) -> bool {
        self.callees.iter().any(|(callee, _)| callee == name)
    }
    pub(super) fn fresh_name(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }
    pub(super) fn fresh_value(&mut self, prefix: &str) -> ValueId {
        ValueId::new(self.fresh_name(prefix))
    }
    pub(super) fn fresh_label(&mut self) -> Label {
        self.block_count += 1;
        Label::new(format!("b{}", self.block_count))
    }
    pub(super) fn start(&mut self, label: Label) {
        self.current = Pending {
            label,
            params: Vec::new(),
            instrs: Vec::new(),
        };
        self.dead = false;
    }
    pub(super) fn emit(&mut self, result: Option<ValueId>, ty: Option<Type>, op: Op, span: Span) {
        self.raising |= raises(&op);
        self.current.instrs.push(Instruction {
            result,
            ty,
            op,
            loc: self.lines.loc(span.start),
        });
    }
    pub(super) fn compute(&mut self, prefix: &str, op: Op, span: Span) -> ValueId {
        let value = self.fresh_value(prefix);
        self.types.insert(value.clone(), value_type(&op));
        if let Op::ConstInt(number) = op {
            self.constants.insert(value.clone(), number);
        }
        self.emit(Some(value.clone()), None, op, span);
        value
    }
    /// The type of `value`: the one its operation gave it, and `dynamic`
    /// for a value the builder did not define.
    pub(super) fn type_of(&self, value: &ValueId) -> Type {
        self.types.get(value).cloned().unwrap_or(Type::Dynamic)
    }
    /// The type of every parameter and every local, by name, as the name
    /// holds it where the body ends.
    pub(super) fn locals(&self) -> BTreeMap<String, Type> {
        self.env
            .iter()
            .map(|(name, value)| {
                let ty = self
                    .published_union(name)
                    .unwrap_or_else(|| nullable::published(self, name, value));
                (name.clone(), ty)
            })
            .collect()
    }
    /// The union `int | str` a module-level binding the body bound to an
    /// `int` and to a `str` alone is published as (AZ-0361; T5 of
    /// `TYPE_MODEL.md`): a function reads it as a box and dispatches on its
    /// kind. A binding of one kind, of three or more, or declared `T?` keeps
    /// the type of its last value.
    fn published_union(&self, name: &str) -> Option<Type> {
        if !self.module_body || self.declared.contains_key(name) {
            return None;
        }
        self.binding_kinds.get(name).and_then(|kinds| {
            (kinds.len() == 2 && kinds.contains(&Type::Int) && kinds.contains(&Type::Str))
                .then(|| Type::Union(vec![Type::Int, Type::Str]))
        })
    }
    /// The names whose value where the body ends is a built string: the one
    /// place the module body publishes the strings it built, beside the
    /// types of [`Self::locals`] (the decision (561)).
    pub(super) fn built_string_bindings(&self) -> BTreeSet<String> {
        self.env
            .iter()
            .filter(|(_, value)| self.built_strings.contains(value))
            .map(|(name, _)| name.clone())
            .collect()
    }
    /// Takes the open block; the next statements go to a new block.
    pub(super) fn take(&mut self, next: Label) -> Pending {
        std::mem::replace(
            &mut self.current,
            Pending {
                label: next,
                params: Vec::new(),
                instrs: Vec::new(),
            },
        )
    }
    pub(super) fn close(&mut self, pending: Pending, term: Terminator) {
        self.blocks.push(Block {
            label: pending.label,
            params: pending.params,
            instrs: pending.instrs,
            term,
        });
    }
    /// Records the final value of every parameter at the return that ends
    /// the open block (decision D0024). The value of a parameter is the
    /// value its name has here, as for a local.
    pub(super) fn record_return(&mut self) {
        let block = self.blocks.len();
        let values = self
            .parameters
            .iter()
            .map(|name| self.env[name].clone())
            .collect();
        self.at_return.insert(block, values);
    }
    /// Ends the open block with `term`; the next statements go to a block no
    /// edge reaches. The entry of the terminator is remembered: it is the
    /// `after` point of the statement that ends the flow (A1).
    pub(super) fn terminate(&mut self, term: Terminator) {
        self.last_exit = Some(self.point());
        let next = self.fresh_label();
        let pending = self.take(next);
        self.close(pending, term);
    }
    /// Ends the function. The open block is the one `terminate` left after
    /// the last `return`: no edge reaches it and it holds nothing, so it is
    /// left out; a `ret` there would return no value in a function that
    /// returns one. A function with a raising instruction has one `err`
    /// block, which holds `ret_err` alone (`TYPED_IR.md`, section 5 and V6).
    /// The caller sets the result type.
    pub(super) fn finish(mut self, def: &FnDef, params: Vec<Param>) -> Function {
        if self.raising {
            self.blocks.push(Block {
                label: Label::new("err".to_owned()),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            });
        }
        Function {
            name: FnName::new(def.name.clone()),
            params,
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: self.blocks,
        }
    }
}
