//! The structural rules of one function of the model, over its
//! [`FunctionModel`]: V5 to V7 (the edges, the `err` block, the entry and the
//! returns), V9 and V10, R1 and R5 (the result type and the operand kinds of
//! every row), and V11 to V14 and V16 (c) to (e) (the forms of the explicit
//! domain, of the collections and of the instances).

use std::collections::HashSet;

use azro_ir::{BinaryOp, Kind, Label, Module, Op, Terminator, Type, ValueId};

use super::function::{FunctionModel, Site};
use super::tables::*;
use super::{Checked, raises_anywhere, violate};

impl<'m> FunctionModel<'m> {
    /// V5: every edge goes to a block of the function other than `entry` and
    /// `err`, with one argument per parameter of a compatible type; the two
    /// edges of a `br` differ; a catch target is a block without parameters.
    pub(super) fn control_flow(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            let index = block.instrs.len();
            let position = self.position(b, index);
            match &block.term {
                Terminator::Jump { target, args, .. } => {
                    self.check_edge(target, args, &position)?;
                }
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => {
                    self.check_edge(&then_edge.target, &then_edge.args, &position)?;
                    self.check_edge(&else_edge.target, &else_edge.args, &position)?;
                    if then_edge.target == else_edge.target {
                        return Err(violate(
                            "V5",
                            position,
                            "the two edges of a br go to the same block".to_owned(),
                        ));
                    }
                }
                _ => {}
            }
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Op::Call {
                    catch: Some(target),
                    ..
                } = &instr.op
                {
                    let position = self.position(b, i);
                    let Some(&t) = self.labels.get(target.as_str()) else {
                        return Err(violate(
                            "V5",
                            position,
                            format!("the catch target {target} is not a block of the function"),
                        ));
                    };
                    if t == 0 || target.as_str() == "err" {
                        return Err(violate(
                            "V5",
                            position,
                            format!("the catch target {target} is the entry or the err block"),
                        ));
                    }
                    if !self.function.blocks[t].params.is_empty() {
                        return Err(violate(
                            "V5",
                            position,
                            format!("the catch target {target} takes parameters"),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// V5 for one edge.
    pub(super) fn check_edge(&self, target: &Label, args: &[ValueId], position: &str) -> Checked {
        let Some(&t) = self.labels.get(target.as_str()) else {
            return Err(violate(
                "V5",
                position.to_owned(),
                format!("an edge targets {target}, which is not a block of the function"),
            ));
        };
        if t == 0 {
            return Err(violate(
                "V5",
                position.to_owned(),
                format!("an edge targets {target}, the entry block"),
            ));
        }
        if target.as_str() == "err" {
            return Err(violate(
                "V5",
                position.to_owned(),
                "an edge targets the err block".to_owned(),
            ));
        }
        let dest = &self.function.blocks[t];
        if args.len() != dest.params.len() {
            return Err(violate(
                "V5",
                position.to_owned(),
                format!(
                    "an edge passes {} argument(s) and block {target} takes {} parameter(s)",
                    args.len(),
                    dest.params.len()
                ),
            ));
        }
        for (n, (arg, param)) in args.iter().zip(&dest.params).enumerate() {
            if let Some(actual) = self.type_of(arg)
                && !compatible(actual, &param.ty)
            {
                return Err(violate(
                    "V5",
                    position.to_owned(),
                    format!(
                        "argument {} of an edge has type {actual} and block {target} takes {}",
                        n + 1,
                        param.ty
                    ),
                ));
            }
        }
        Ok(())
    }

    /// V6: a function that raises has a bare `err` block, and the catch
    /// target of a guarded call starts with `err.take`, optionally preceded
    /// by `err.code`.
    pub(super) fn error_block(&self) -> Checked {
        let err = self
            .function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == "err");
        match err {
            None if raises_anywhere(self.function) => {
                return Err(violate(
                    "V6",
                    format!("@{}", self.function.name),
                    format!("{} raises and has no err block", self.function.name),
                ));
            }
            Some(err)
                if !(err.params.is_empty()
                    && err.instrs.is_empty()
                    && err.term == Terminator::RetErr) =>
            {
                return Err(violate(
                    "V6",
                    format!("@{}/err", self.function.name),
                    format!("the err block of {} is not bare", self.function.name),
                ));
            }
            _ => {}
        }
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Op::Call {
                    catch: Some(target),
                    ..
                } = &instr.op
                    && let Some(dest) = self.function.blocks.iter().find(|b| b.label == *target)
                {
                    let op_at = |n: usize| dest.instrs.get(n).map(|instr| &instr.op);
                    let starts = matches!(op_at(0), Some(Op::ErrTake))
                        || (matches!(op_at(0), Some(Op::ErrCode))
                            && matches!(op_at(1), Some(Op::ErrTake)));
                    if !starts {
                        return Err(violate(
                            "V6",
                            self.position(b, i),
                            format!("the catch target {target} does not start with err.take"),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// V7: the entry block declares no parameter of its own, and a `ret`
    /// returns a value compatible with the result type of the function, and
    /// one only when there is a result.
    pub(super) fn return_and_entry(&self) -> Checked {
        if let Some(entry) = self.function.blocks.first()
            && !entry.params.is_empty()
        {
            return Err(violate(
                "V7",
                self.position(0, 0),
                "the entry block declares parameters of its own".to_owned(),
            ));
        }
        for (b, block) in self.function.blocks.iter().enumerate() {
            let Terminator::Ret { value, .. } = &block.term else {
                continue;
            };
            let position = self.position(b, block.instrs.len());
            match (value, &self.function.result) {
                (Some(_), Type::None) => {
                    return Err(violate(
                        "V7",
                        position,
                        "ret returns a value in a function that returns none".to_owned(),
                    ));
                }
                (Some(value), result) => {
                    if let Some(actual) = self.type_of(value)
                        && !compatible(actual, result)
                    {
                        return Err(violate(
                            "V7",
                            position,
                            format!("ret returns {actual} and the function returns {result}"),
                        ));
                    }
                }
                (None, result) if *result != Type::None => {
                    return Err(violate(
                        "V7",
                        position,
                        format!("ret returns no value and the function returns {result}"),
                    ));
                }
                (None, _) => {}
            }
        }
        Ok(())
    }

    /// V9: a load or a store names a declared slot, of the right scope.
    pub(super) fn slots(&self, module: &Module) -> Checked {
        let module_slots: HashSet<&str> =
            module.slots.iter().map(|slot| slot.name.as_str()).collect();
        let local_slots: HashSet<&str> = self
            .function
            .slots
            .iter()
            .map(|slot| slot.name.as_str())
            .collect();
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                match &instr.op {
                    Op::StoreBox { slot, .. } => {
                        if !local_slots.contains(slot.as_str())
                            && !module_slots.contains(slot.as_str())
                        {
                            return Err(violate(
                                "V9",
                                position,
                                format!("store.box names {slot}, which is not a declared slot"),
                            ));
                        }
                    }
                    Op::LoadGlobal { slot } => {
                        if !module_slots.contains(slot.as_str()) {
                            return Err(violate(
                                "V9",
                                position,
                                format!(
                                    "load.global names {slot}, which is not a module-level slot"
                                ),
                            ));
                        }
                    }
                    Op::LoadLocal {
                        slot, module_slot, ..
                    } => {
                        if !local_slots.contains(slot.as_str()) {
                            return Err(violate(
                                "V9",
                                position,
                                format!(
                                    "load.local names {slot}, which is not a slot of the function"
                                ),
                            ));
                        }
                        if let Some(m) = module_slot
                            && !module_slots.contains(m.as_str())
                        {
                            return Err(violate(
                                "V9",
                                position,
                                format!("load.local names {m}, which is not a module-level slot"),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// V10: `ipow` with result `int` takes an exponent that is a constant
    /// `int` of at least 0.
    pub(super) fn power(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                if let Op::Binary {
                    op: BinaryOp::IPow,
                    rhs,
                    ..
                } = &instr.op
                    && instr.ty.as_ref() == Some(&Type::Int)
                {
                    let constant = match self.defs.get(rhs.as_str()).map(|def| def.site) {
                        Some(Site::Instr(b, i)) => matches!(
                            self.function
                                .blocks
                                .get(b)
                                .and_then(|block| block.instrs.get(i))
                                .map(|instr| &instr.op),
                            Some(Op::ConstInt(n)) if *n >= 0
                        ),
                        _ => false,
                    };
                    if !constant {
                        return Err(violate(
                            "V10",
                            self.position(b, index),
                            "ipow returns int with an exponent that is not a constant int of at least 0"
                                .to_owned(),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// R1: a written result type equals the type its row fixes, the rows
    /// that select a lowering write one, and a row with a result defines a
    /// value.
    pub(super) fn result_types(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                if is_no_result(&instr.op) {
                    if instr.ty.is_some() || instr.result.is_some() {
                        return Err(violate(
                            "R1",
                            position,
                            "a row without a result writes a type or defines a value".to_owned(),
                        ));
                    }
                    continue;
                }
                if instr.result.is_none() {
                    return Err(violate(
                        "R1",
                        position,
                        "a row with a result defines no value".to_owned(),
                    ));
                }
                let written = instr.ty.as_ref();
                let holds = match &instr.op {
                    Op::Box { .. } => {
                        matches!(written, Some(Type::Dynamic | Type::Union(_)))
                    }
                    Op::Unbox { .. } | Op::Call { .. } => written.is_some(),
                    Op::MemBlockAlloc { .. }
                    | Op::MemBlockBorrow { .. }
                    | Op::MemBlockRead { .. } => written.is_some(),
                    Op::Binary {
                        op: BinaryOp::IPow, ..
                    } => {
                        matches!(written, None | Some(Type::Int) | Some(Type::Union(_)))
                            && written.is_none_or(|ty| match ty {
                                Type::Int => true,
                                Type::Union(members) => {
                                    members.len() == 2
                                        && members[0] == Type::Int
                                        && members[1] == Type::Float
                                }
                                _ => false,
                            })
                    }
                    Op::Binary {
                        op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
                        lhs,
                        ..
                    } => match (written, self.type_of(lhs)) {
                        (None, _) => true,
                        (Some(written @ (Type::Int | Type::Bool)), Some(actual)) => {
                            written == actual
                        }
                        (Some(Type::Int | Type::Bool), _) => true,
                        (Some(_), _) => false,
                    },
                    _ => match (written, row_result(&instr.op)) {
                        (Some(written), Some(fixed)) => written == &fixed,
                        (None, _) => true,
                        (Some(_), None) => false,
                    },
                };
                if !holds {
                    return Err(violate(
                        "R1",
                        position,
                        format!(
                            "the written result type {} disagrees with the row of the instruction",
                            written.map_or("none".to_owned(), ToString::to_string)
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// R5: the operands of an instruction match the operand kinds of its row,
    /// and so do the operands of a terminator.
    pub(super) fn operand_kinds(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                let takes = |value: &ValueId, ok: fn(&Type) -> bool| -> Checked {
                    match self.type_of(value) {
                        Some(actual) if !ok(actual) => Err(violate(
                            "R5",
                            position.clone(),
                            format!("{value} has type {actual}, which its row does not take"),
                        )),
                        _ => Ok(()),
                    }
                };
                match &instr.op {
                    Op::Box { operand } | Op::Truthy { operand } => {
                        takes(operand, is_scalar)?;
                    }
                    Op::DynTruthy { operand } => {
                        takes(operand, |ty| *ty == Type::Dynamic)?;
                    }
                    Op::KindTest { operand, .. }
                    | Op::Print { operand }
                    | Op::DynUnop { operand, .. } => takes(operand, is_box)?,
                    Op::DynBinop { lhs, rhs, .. } => {
                        takes(lhs, is_box)?;
                        takes(rhs, is_box)?;
                    }
                    Op::DynCall {
                        callee,
                        args,
                        kwargs,
                    } => {
                        takes(callee, is_box)?;
                        for arg in args {
                            takes(arg, is_box)?;
                        }
                        for kw in kwargs {
                            takes(&kw.value, is_box)?;
                        }
                    }
                    Op::Binary {
                        op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
                        lhs,
                        rhs,
                    } => {
                        if let (Some(l), Some(r)) = (self.type_of(lhs), self.type_of(rhs))
                            && !matches!((l, r), (Type::Int, Type::Int) | (Type::Bool, Type::Bool))
                        {
                            return Err(violate(
                                "R5",
                                position,
                                format!("band, bor or bxor takes {l} and {r}"),
                            ));
                        }
                    }
                    _ => {}
                }
            }
            let index = block.instrs.len();
            let position = self.position(b, index);
            let boxed = |value: &ValueId| -> Checked {
                match self.type_of(value) {
                    Some(actual) if !is_box(actual) => Err(violate(
                        "R5",
                        position.clone(),
                        format!("{value} has type {actual}, which is not a box"),
                    )),
                    _ => Ok(()),
                }
            };
            match &block.term {
                Terminator::Br { cond, .. } => {
                    if let Some(actual) = self.type_of(cond)
                        && *actual != Type::Bool
                    {
                        return Err(violate(
                            "R5",
                            position,
                            format!("br takes bool for its condition and got {actual}"),
                        ));
                    }
                }
                Terminator::RaiseType { lhs, rhs, .. } => {
                    boxed(lhs)?;
                    if let Some(rhs) = rhs {
                        boxed(rhs)?;
                    }
                }
                Terminator::RaiseErr { code, text, .. } => {
                    if let Some(actual) = self.type_of(code)
                        && *actual != Type::Int
                    {
                        return Err(violate(
                            "R5",
                            position.clone(),
                            format!("raise.err takes int for its code and got {actual}"),
                        ));
                    }
                    boxed(text)?;
                }
                Terminator::RaiseValue { value, .. } => boxed(value)?,
                _ => {}
            }
        }
        Ok(())
    }

    /// V11: the structural rule of each form of the explicit domain.
    pub(super) fn explicit_forms(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                let written = instr.ty.as_ref();
                let operand = |value: &ValueId| self.type_of(value).cloned();
                match &instr.op {
                    Op::MemBlockAlloc { value, align } => {
                        let Some(Type::Own {
                            element,
                            align: written_align,
                        }) = written
                        else {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.alloc does not write own<T, A>".to_owned(),
                            ));
                        };
                        if !is_block_align(*align) || *written_align != *align {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.alloc writes an alignment the instruction does not have"
                                    .to_owned(),
                            ));
                        }
                        if !is_block_element(element) {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.alloc writes an element type other than int or float"
                                    .to_owned(),
                            ));
                        }
                        if let Some(actual) = operand(value)
                            && actual != **element
                        {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.alloc stores a value of another type than its element"
                                    .to_owned(),
                            ));
                        }
                    }
                    Op::MemBlockBorrow { owner } => {
                        let Some(Type::Ref { element }) = written else {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.borrow does not write ref<T>".to_owned(),
                            ));
                        };
                        if !is_block_element(element) {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.borrow writes an element type other than int or float"
                                    .to_owned(),
                            ));
                        }
                        match operand(owner) {
                            Some(Type::Own {
                                element: actual, ..
                            }) if &actual == element => {}
                            Some(_) => {
                                return Err(violate(
                                    "V11",
                                    position,
                                    "mem.block.borrow takes a value that is not an owner of its element"
                                        .to_owned(),
                                ));
                            }
                            None => {}
                        }
                    }
                    Op::MemBlockRead { pointer } => {
                        let Some(element) = written else {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.read writes no result type".to_owned(),
                            ));
                        };
                        if !is_block_element(element) {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.read writes an element type other than int or float"
                                    .to_owned(),
                            ));
                        }
                        match operand(pointer) {
                            Some(Type::Own {
                                element: actual, ..
                            }) if *actual == *element => {}
                            Some(Type::Ref { element: actual }) if *actual == *element => {}
                            Some(_) => {
                                return Err(violate(
                                    "V11",
                                    position,
                                    "mem.block.read takes a value that is neither an owner nor a reference of its element"
                                        .to_owned(),
                                ));
                            }
                            None => {}
                        }
                    }
                    Op::MemBlockRelease { owner } => {
                        if let Some(actual) = operand(owner)
                            && !matches!(actual, Type::Own { .. })
                        {
                            return Err(violate(
                                "V11",
                                position,
                                "mem.block.release takes a value that is not an owner".to_owned(),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// V12: a value of the explicit domain stays in its function and never
    /// reaches a box, a slot, an operation, a call, a function boundary or a
    /// `ret`; across an edge it goes to a block parameter of the same type.
    pub(super) fn explicit_values(&self) -> Checked {
        for param in &self.function.params {
            if param.ty.is_explicit() {
                return Err(violate(
                    "V12",
                    format!("@{}", self.function.name),
                    format!(
                        "the parameter {} has a type of the explicit domain",
                        param.name
                    ),
                ));
            }
        }
        if self.function.result.is_explicit() {
            return Err(violate(
                "V12",
                format!("@{}", self.function.name),
                format!(
                    "{} returns a value of the explicit domain",
                    self.function.name
                ),
            ));
        }
        let params_of = |label: &str| -> &[azro_ir::Param] {
            self.function
                .blocks
                .iter()
                .find(|block| block.label.as_str() == label)
                .map_or(&[], |block| block.params.as_slice())
        };
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                if matches!(
                    instr.op,
                    Op::MemBlockAlloc { .. }
                        | Op::MemBlockBorrow { .. }
                        | Op::MemBlockRead { .. }
                        | Op::MemBlockRelease { .. }
                ) {
                    continue;
                }
                for value in operands(&instr.op) {
                    if let Some(actual) = self.type_of(value)
                        && actual.is_explicit()
                    {
                        return Err(violate(
                            "V12",
                            position,
                            format!(
                                "{value} of the explicit domain reaches an instruction of the automatic domain"
                            ),
                        ));
                    }
                }
            }
            let index = block.instrs.len();
            let position = self.position(b, index);
            let edge = |args: &[ValueId], params: &[azro_ir::Param]| -> Checked {
                for (arg, param) in args.iter().zip(params) {
                    if let Some(actual) = self.type_of(arg)
                        && actual.is_explicit()
                        && &param.ty != actual
                    {
                        return Err(violate(
                            "V12",
                            position.clone(),
                            format!("an edge passes {actual} to a parameter of another type"),
                        ));
                    }
                }
                Ok(())
            };
            match &block.term {
                Terminator::Ret {
                    value: Some(value), ..
                } => {
                    if let Some(actual) = self.type_of(value)
                        && actual.is_explicit()
                    {
                        return Err(violate(
                            "V12",
                            position,
                            "ret returns a value of the explicit domain".to_owned(),
                        ));
                    }
                }
                Terminator::Jump { target, args, .. } => {
                    edge(args, params_of(target.as_str()))?;
                }
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => {
                    edge(&then_edge.args, params_of(then_edge.target.as_str()))?;
                    edge(&else_edge.args, params_of(else_edge.target.as_str()))?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// V13: the list and dict forms take boxes, the index of a list form is
    /// an `int` or a box, and a `dict.new` takes as many values as keys.
    pub(super) fn collection_forms(&self) -> Checked {
        let takes_box = |value: &ValueId, position: &str| -> Checked {
            match self.type_of(value) {
                Some(actual) if !is_box(actual) => Err(violate(
                    "V13",
                    position.to_owned(),
                    format!("{value} has type {actual}, which is not a box"),
                )),
                _ => Ok(()),
            }
        };
        let takes_index = |value: &ValueId, position: &str| -> Checked {
            match self.type_of(value) {
                Some(actual) if *actual != Type::Int && !is_box(actual) => Err(violate(
                    "V13",
                    position.to_owned(),
                    format!("{value} has type {actual} and is neither an int nor a box"),
                )),
                _ => Ok(()),
            }
        };
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                match &instr.op {
                    Op::ListNew { elements } | Op::TupleNew { elements } => {
                        for element in elements {
                            takes_box(element, &position)?;
                        }
                    }
                    Op::ListLen { list } => takes_box(list, &position)?,
                    Op::ListGet { list, index } => {
                        takes_box(list, &position)?;
                        takes_index(index, &position)?;
                    }
                    Op::ListSet { list, index, value } => {
                        takes_box(list, &position)?;
                        takes_index(index, &position)?;
                        takes_box(value, &position)?;
                    }
                    Op::ListAppend { list, value } => {
                        takes_box(list, &position)?;
                        takes_box(value, &position)?;
                    }
                    Op::StrGet { string, index } => {
                        takes_box(string, &position)?;
                        takes_index(index, &position)?;
                    }
                    Op::StrLen { string } => takes_box(string, &position)?,
                    Op::StrRepeat { string, count } => {
                        takes_box(string, &position)?;
                        takes_index(count, &position)?;
                    }
                    Op::StrSlice {
                        string,
                        start,
                        stop,
                        step,
                    } => {
                        takes_box(string, &position)?;
                        for bound in [start, stop, step] {
                            takes_index(bound, &position)?;
                        }
                    }
                    // The methods of a string (AZ-0171): a box for the string,
                    // the separator and the part.
                    Op::StrUpper { string } => takes_box(string, &position)?,
                    Op::StrOrd { string } => takes_box(string, &position)?,
                    Op::StrSplit { string, separator }
                    | Op::StrFind {
                        string,
                        needle: separator,
                    } => {
                        takes_box(string, &position)?;
                        takes_box(separator, &position)?;
                    }
                    Op::ListMap { list, callback } | Op::ListFilter { list, callback } => {
                        takes_box(list, &position)?;
                        takes_box(callback, &position)?;
                    }
                    Op::DictNew { keys, values } => {
                        if keys.len() != values.len() {
                            return Err(violate(
                                "V13",
                                position,
                                "dict.new takes as many values as keys".to_owned(),
                            ));
                        }
                        for key in keys.iter().chain(values.iter()) {
                            takes_box(key, &position)?;
                        }
                    }
                    Op::DictLen { dict } => takes_box(dict, &position)?,
                    Op::DictGet { dict, key } | Op::DictHas { dict, key } => {
                        takes_box(dict, &position)?;
                        takes_box(key, &position)?;
                    }
                    Op::DictSet { dict, key, value } => {
                        takes_box(dict, &position)?;
                        takes_box(key, &position)?;
                        takes_box(value, &position)?;
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// V14: the object of a collection form or of an instance form is a box
    /// of the kind the form takes, when the instruction that defines it
    /// states a kind.
    pub(super) fn managed_kinds(&self) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                let (object, wants): (&ValueId, &[Kind]) = match &instr.op {
                    Op::ListLen { list } | Op::ListGet { list, .. } => {
                        (list, &[Kind::List, Kind::Tuple][..])
                    }
                    Op::ListAppend { list, .. }
                    | Op::ListMap { list, .. }
                    | Op::ListFilter { list, .. }
                    | Op::ListSet { list, .. } => (list, &[Kind::List][..]),
                    Op::DictLen { dict }
                    | Op::DictGet { dict, .. }
                    | Op::DictHas { dict, .. }
                    | Op::DictSet { dict, .. } => (dict, &[Kind::Dict][..]),
                    Op::InstanceNew { class, .. } => (class, &[Kind::Class][..]),
                    Op::InstanceGet { instance, .. }
                    | Op::InstanceSet { instance, .. }
                    | Op::InstanceCall { instance, .. } => (instance, &[Kind::Instance][..]),
                    _ => continue,
                };
                let Some(def) = self.defs.get(object.as_str()) else {
                    continue;
                };
                let Site::Instr(b, i) = def.site else {
                    continue;
                };
                let Some(produced) = self
                    .function
                    .blocks
                    .get(b)
                    .and_then(|block| block.instrs.get(i))
                else {
                    continue;
                };
                let Some(kind) = produced_kind(&produced.op) else {
                    continue;
                };
                if !wants.contains(&kind) {
                    return Err(violate(
                        "V14",
                        position,
                        format!(
                            "{object} is a box of another managed kind than the one the form takes"
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// V16 (c) to (e): a `class.new` names a class of the module, the base
    /// of a class is a box or nothing, every operand of an instance form is a
    /// box, and the name of an attribute or of a method is not empty.
    pub(super) fn instance_forms(&self, module: &Module) -> Checked {
        for (b, block) in self.function.blocks.iter().enumerate() {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = self.position(b, index);
                let takes_box = |value: &ValueId| -> Checked {
                    match self.type_of(value) {
                        Some(actual) if !is_box(actual) => Err(violate(
                            "V16",
                            position.clone(),
                            format!("{value} has type {actual}, which is not a box"),
                        )),
                        _ => Ok(()),
                    }
                };
                let named = |name: &str| -> Checked {
                    if name.is_empty() {
                        return Err(violate(
                            "V16",
                            position.clone(),
                            "an instance form takes a name that is empty".to_owned(),
                        ));
                    }
                    Ok(())
                };
                match &instr.op {
                    Op::ClassNew { class, base } => {
                        if module.class(class).is_none() {
                            return Err(violate(
                                "V16",
                                position,
                                format!(
                                    "class.new names {class}, which is not a class of the module"
                                ),
                            ));
                        }
                        if let Some(base) = base {
                            takes_box(base)?;
                        }
                    }
                    Op::InstanceNew { class, args } => {
                        takes_box(class)?;
                        for arg in args {
                            takes_box(arg)?;
                        }
                    }
                    Op::InstanceGet { instance, name } => {
                        takes_box(instance)?;
                        named(name)?;
                    }
                    Op::InstanceSet {
                        instance,
                        name,
                        value,
                    } => {
                        takes_box(instance)?;
                        takes_box(value)?;
                        named(name)?;
                    }
                    Op::InstanceCall {
                        instance,
                        name,
                        args,
                    } => {
                        takes_box(instance)?;
                        for arg in args {
                            takes_box(arg)?;
                        }
                        named(name)?;
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}
