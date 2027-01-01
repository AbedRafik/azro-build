//! The generator of one function: its blocks, its instructions (one family
//! of operations at a time) and its terminators, over the plan of the module
//! ([`super::Plan`]) and the values in scope.

use azro_ir::{
    Block, FnName, Function, Instruction, Label, Op, Param, SlotDecl, SlotId, SourceLoc, Type,
    ValueId,
};

use crate::model::{self, is_scalar};
use crate::rng::Rng;

use super::{Def, FnSpec, POOL, Plan, Want, parameter_type, random_type, scalar, slot_decls};

/// What one family of instructions emits: the instructions its synthesized
/// operands need, its operation, the type a row of noise 0 writes (`None`
/// when its row fixes it or it has no result), and whether its row defines a
/// value.
pub(super) struct Emitted {
    pub(super) prefix: Vec<Instruction>,
    pub(super) op: Op,
    pub(super) written: Option<Type>,
    pub(super) has_result: bool,
}

/// The generator of one function.
pub(super) struct FunctionGen<'p> {
    pub(super) plan: &'p Plan,
    pub(super) spec: &'p FnSpec,
    pub(super) noise: f64,
    /// The position of the function in the plan: the prefix of its slots.
    pub(super) index: usize,
    pub(super) name: FnName,
    pub(super) params: Vec<Param>,
    pub(super) result: Type,
    pub(super) local_slots: Vec<SlotId>,
    pub(super) fresh: usize,
    /// The blocks of the plan, in order; the entry block is the first.
    pub(super) planned: Vec<Block>,
    /// The labels a guarded call names as its catch target, each a block
    /// generated after the planned ones.
    pub(super) catch_blocks: Vec<Label>,
    /// The labels of the planned blocks, known before their bodies.
    pub(super) labels: Vec<Label>,
    /// The parameters of each planned block.
    pub(super) block_params: Vec<Vec<Param>>,
}

impl<'p> FunctionGen<'p> {
    pub(super) fn new(plan: &'p Plan, spec: &'p FnSpec, noise: f64, index: usize) -> Self {
        Self {
            index,
            plan,
            spec,
            noise,
            name: FnName::from(spec.name.as_str()),
            params: Vec::new(),
            result: spec.result.clone(),
            local_slots: Vec::new(),
            fresh: 0,
            planned: Vec::new(),
            catch_blocks: Vec::new(),
            labels: vec![Label::from("entry")],
            block_params: Vec::new(),
        }
    }

    /// Generates the function.
    pub(super) fn function(mut self, rng: &mut Rng) -> Function {
        self.params = self
            .spec
            .params
            .iter()
            .enumerate()
            .map(|(n, ty)| Param {
                name: ValueId::from(format!("p{n}")),
                ty: ty.clone(),
            })
            .collect();
        if self.spec.declaration {
            return self.declaration(rng);
        }
        let taken: Vec<&str> = self
            .plan
            .module_slots
            .iter()
            .map(|slot| slot.name.as_str())
            .collect();
        // The slots of the function: under noise 0 a private pool whose
        // names no other function and the module use; under noise the names
        // of the shared pools.
        let private: Vec<String> = (0..3).map(|n| format!("l{}_{n}", self.index)).collect();
        let mut pool: Vec<&str> = private.iter().map(String::as_str).collect();
        if self.noise > 0.0 {
            pool.extend(["s", "t", "u", "v", "w"]);
        }
        pool.retain(|name| self.noise > 0.0 || !taken.contains(name));
        self.local_slots = slot_decls(rng, self.noise, &pool)
            .into_iter()
            .map(|slot| slot.name)
            .collect();
        let count = rng.between(1, 4);
        let labels: Vec<Label> = (1..count).map(|n| Label::from(format!("b{n}"))).collect();
        self.labels.extend(labels);
        for index in 0..count {
            let mut params = Vec::new();
            if index > 0 {
                for n in 0..rng.between(0, 3) {
                    params.push(Param {
                        name: ValueId::from(format!("q{index}_{n}")),
                        ty: parameter_type(rng, self.noise),
                    });
                }
            }
            self.block_params.push(params);
        }
        // The closure of the module: its `fn.closure` stands in the first
        // function of the plan, so that a `closure.get` of the target is
        // named by one.
        let closure_first = self.spec.closure_target && self.plan.closure_used;
        for index in 0..count {
            let block = self.block(rng, index, closure_first);
            self.planned.push(block);
        }
        let mut blocks = std::mem::take(&mut self.planned);
        let catches = std::mem::take(&mut self.catch_blocks);
        blocks.extend(catches.iter().map(|label| self.catch_block(rng, label)));
        // The err block: always there under noise 0, missing or not bare
        // under noise.
        if self.noise == 0.0 || rng.chance(0.9) {
            blocks.push(self.err_block(rng));
        }
        // A function of noise 0 in which nothing raises has no err block (R6).
        if self.noise == 0.0
            && !blocks.iter().any(|block| {
                block.instrs.iter().any(|instr| model::raises(&instr.op))
                    || model::is_raise(&block.term)
            })
        {
            blocks.retain(|block| block.label.as_str() != "err");
        }
        if self.noise > 0.0
            && rng.chance(self.noise)
            && let Some(entry) = blocks.first_mut()
        {
            entry.label = Label::from(*rng.pick(&["Entry", "start", ""]));
        }
        let slots = self
            .local_slots
            .iter()
            .map(|name| SlotDecl {
                name: name.clone(),
                comment: None,
            })
            .collect();
        Function {
            name: self.name.clone(),
            params: self.params.clone(),
            result: self.result.clone(),
            loc: Some(SourceLoc::new(1, 1)),
            slots,
            blocks,
        }
    }

    /// Whether this choice is arbitrary.
    pub(super) fn noisy(&self, rng: &mut Rng) -> bool {
        self.noise > 0.0 && rng.chance(self.noise)
    }

    /// The function of the plan as a declaration (AZ-0303): its parameters,
    /// its result, a location or none, no block and no slot. A declaration
    /// may carry a location; under noise it carries a slot, or a location
    /// below 1, which V17 and R3 refuse.
    fn declaration(self, rng: &mut Rng) -> Function {
        let slots = if self.noisy(rng) {
            vec![SlotDecl {
                name: SlotId::from("d"),
                comment: None,
            }]
        } else {
            Vec::new()
        };
        Function {
            name: self.name.clone(),
            params: self.params.clone(),
            result: self.result.clone(),
            loc: rng.chance(0.7).then(|| self.loc(rng)),
            slots,
            blocks: Vec::new(),
        }
    }

    pub(super) fn any_value(&self, rng: &mut Rng) -> ValueId {
        ValueId::from(*rng.pick(&POOL))
    }

    /// The name of a function of the plan, or under noise any name: one no
    /// plan holds, or the declaration of the plan, which a `fn.ref`, a
    /// `fn.closure` or a method must not name (V17).
    pub(super) fn any_function(&self, rng: &mut Rng) -> FnName {
        if self.noisy(rng) {
            let mut names: Vec<&str> = vec!["module", "f", "g", "h", "nowhere", ""];
            names.extend(self.plan.declaration().map(|spec| spec.name.as_str()));
            return FnName::from(*rng.pick(&names));
        }
        FnName::from(
            self.plan.functions[rng.below(self.plan.functions.len())]
                .name
                .as_str(),
        )
    }

    /// A slot of the module, or under noise any name.
    pub(super) fn any_slot(&self, rng: &mut Rng) -> SlotId {
        let module_slots: Vec<&str> = self
            .plan
            .module_slots
            .iter()
            .map(|slot| slot.name.as_str())
            .collect();
        if self.noisy(rng) || module_slots.is_empty() {
            return SlotId::from(*rng.pick(&["s", "t", "u", "v", "w"]));
        }
        SlotId::from(*rng.pick(&module_slots))
    }

    /// Whether the function or the module declares a slot.
    pub(super) fn has_any_slot(&self) -> bool {
        !self.local_slots.is_empty() || !self.plan.module_slots.is_empty()
    }

    /// A slot of the function or of the module, or under noise any name.
    pub(super) fn any_local_or_module_slot(&self, rng: &mut Rng) -> SlotId {
        let mut names: Vec<&str> = self.local_slots.iter().map(|slot| slot.as_str()).collect();
        names.extend(self.plan.module_slots.iter().map(|slot| slot.name.as_str()));
        if self.noisy(rng) || names.is_empty() {
            return self.any_slot(rng);
        }
        SlotId::from(*rng.pick(&names))
    }

    /// A slot of the function, or under noise any name.
    pub(super) fn any_local_slot(&self, rng: &mut Rng) -> SlotId {
        let names: Vec<&str> = self.local_slots.iter().map(|slot| slot.as_str()).collect();
        if self.noisy(rng) || names.is_empty() {
            return self.any_slot(rng);
        }
        SlotId::from(*rng.pick(&names))
    }

    pub(super) fn fresh_name(&mut self) -> ValueId {
        let name = format!("t{}", self.fresh);
        self.fresh += 1;
        ValueId::from(name)
    }

    /// The name of a result: fresh, or under noise a name of the pool (so
    /// that a value is defined twice) or no name.
    pub(super) fn result_name(&mut self, rng: &mut Rng) -> Option<ValueId> {
        if self.noisy(rng) && rng.chance(0.3) {
            return rng.chance(0.85).then(|| self.any_value(rng));
        }
        Some(self.fresh_name())
    }

    pub(super) fn loc(&self, rng: &mut Rng) -> SourceLoc {
        if self.noisy(rng) {
            SourceLoc::new(rng.between(0, 3) as u32, rng.between(0, 3) as u32)
        } else {
            SourceLoc::new(1, 1)
        }
    }

    /// The type the rules give to `value` in scope.
    pub(super) fn type_of(available: &[Def], value: &ValueId) -> Option<Type> {
        available
            .iter()
            .find(|def| def.id == *value)
            .and_then(|def| def.ty.clone())
    }

    /// The value in scope that satisfies `want`, when there is one.
    pub(super) fn find(&self, rng: &mut Rng, available: &[Def], want: &Want) -> Option<Def> {
        let candidates: Vec<&Def> = available.iter().filter(|def| want.accepts(def)).collect();
        candidates
            .get(rng.below(candidates.len()))
            .map(|def| (*def).clone())
    }

    /// The value an operand reads: one in scope that satisfies the rule, a
    /// synthesized one (whose instructions go to `prefix`), or an arbitrary
    /// name under noise.
    pub(super) fn pick(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        want: &Want,
    ) -> ValueId {
        let (value, more) = self.pick_with_prefix(rng, available, want);
        prefix.extend(more);
        value
    }

    /// As [`Self::pick`], with the instructions a synthesized value needs.
    pub(super) fn pick_with_prefix(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        want: &Want,
    ) -> (ValueId, Vec<Instruction>) {
        if self.noisy(rng) {
            return (self.any_value(rng), Vec::new());
        }
        if let Some(def) = self.find(rng, available, want) {
            return (def.id.clone(), Vec::new());
        }
        self.synthesize(rng, available, want)
    }

    /// Synthesizes a value that satisfies `want` with a few instructions.
    pub(super) fn synthesize(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        want: &Want,
    ) -> (ValueId, Vec<Instruction>) {
        let mut prefix = Vec::new();
        let simple = |this: &mut Self,
                      available: &mut Vec<Def>,
                      prefix: &mut Vec<Instruction>,
                      op: Op,
                      ty: Option<Type>| {
            let result = this.fresh_name();
            this.emit(available, prefix, instruction(Some(result.clone()), ty, op));
            result
        };
        let value = match want {
            Want::IntOrBox | Want::NonNegativeConst => {
                self.emit_const_int(available, &mut prefix, 1)
            }
            Want::Scalar => {
                let ty = scalar(rng);
                self.emit_const(rng, available, &mut prefix, &ty)
            }
            Want::Compatible(t) | Want::Exact(t) if is_scalar(t) => {
                self.emit_const(rng, available, &mut prefix, t)
            }
            Want::Compatible(Type::Function) | Want::Exact(Type::Function) => {
                match self.plan.plain_function() {
                    Some(callee) => self.emit_fn_ref(available, &mut prefix, callee),
                    None => return (self.any_value(rng), prefix),
                }
            }
            Want::Exact(Type::Dynamic) => {
                let int = self.emit_const_int(available, &mut prefix, 1);
                self.emit_box(available, &mut prefix, int, Type::Dynamic)
            }
            Want::Exact(_) => return (self.any_value(rng), prefix),
            // A value of a union: the box of one of its scalar members, or
            // a function value when it has none.
            Want::Compatible(Type::Union(members)) => {
                match members.iter().find(|member| is_scalar(member)) {
                    Some(member) => {
                        let scalar = self.emit_const(rng, available, &mut prefix, member);
                        self.emit_box(available, &mut prefix, scalar, Type::Union(members.clone()))
                    }
                    None => match self.plan.plain_function() {
                        Some(callee) => self.emit_fn_ref(available, &mut prefix, callee),
                        None => return (self.any_value(rng), prefix),
                    },
                }
            }
            Want::Compatible(Type::Dynamic) => {
                let int = self.emit_const_int(available, &mut prefix, 1);
                self.emit_box(available, &mut prefix, int, Type::Dynamic)
            }
            Want::Compatible(_) => return (self.any_value(rng), prefix),
            Want::StrOrStringBox => {
                if rng.chance(0.5) {
                    self.emit_const(rng, available, &mut prefix, &Type::Str)
                } else {
                    let text = self.emit_const(rng, available, &mut prefix, &Type::Str);
                    self.emit_box(available, &mut prefix, text, Type::Dynamic)
                }
            }
            Want::Dynamic | Want::Box => {
                let int = self.emit_const_int(available, &mut prefix, 1);
                self.emit_box(available, &mut prefix, int, Type::Dynamic)
            }
            Want::UnionOrDynamic => {
                let int = self.emit_const_int(available, &mut prefix, 1);
                self.emit_box(
                    available,
                    &mut prefix,
                    int,
                    Type::Union(vec![Type::Int, Type::Float]),
                )
            }
            Want::Owner => {
                let int = self.emit_const_int(available, &mut prefix, 1);
                let own = Type::Own {
                    element: Box::new(Type::Int),
                    align: 8,
                };
                simple(
                    self,
                    available,
                    &mut prefix,
                    Op::MemBlockAlloc {
                        value: int,
                        align: 8,
                    },
                    Some(own),
                )
            }
            Want::Reference => {
                let (owner, owner_prefix) = self.synthesize(rng, available, &Want::Owner);
                prefix.extend(owner_prefix);
                simple(
                    self,
                    available,
                    &mut prefix,
                    Op::MemBlockBorrow { owner },
                    Some(Type::Ref {
                        element: Box::new(Type::Int),
                    }),
                )
            }
            Want::ListReads | Want::ListOnly => simple(
                self,
                available,
                &mut prefix,
                Op::ListNew {
                    elements: Vec::new(),
                },
                None,
            ),
            Want::DictOnly => simple(
                self,
                available,
                &mut prefix,
                Op::DictNew {
                    keys: Vec::new(),
                    values: Vec::new(),
                },
                None,
            ),
            Want::ClassObject => match self.plan.classes.first() {
                Some(class) => {
                    let class = class.name.clone();
                    simple(
                        self,
                        available,
                        &mut prefix,
                        Op::ClassNew { class, base: None },
                        None,
                    )
                }
                None => {
                    let int = self.emit_const_int(available, &mut prefix, 1);
                    self.emit_box(available, &mut prefix, int, Type::Dynamic)
                }
            },
            Want::Instance => {
                let (class, class_prefix) = self.synthesize(rng, available, &Want::ClassObject);
                prefix.extend(class_prefix);
                simple(
                    self,
                    available,
                    &mut prefix,
                    Op::InstanceNew {
                        class,
                        args: Vec::new(),
                    },
                    None,
                )
            }
        };
        (value, prefix)
    }

    pub(super) fn emit_const_int(
        &mut self,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        n: i64,
    ) -> ValueId {
        let result = self.fresh_name();
        prefix.push(Instruction {
            result: Some(result.clone()),
            ty: None,
            op: Op::ConstInt(n),
            loc: SourceLoc::new(1, 1),
        });
        let mut def = Def::new(result.clone(), Some(Type::Int));
        def.constant = Some(n);
        available.push(def);
        result
    }

    pub(super) fn emit_const(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        ty: &Type,
    ) -> ValueId {
        let n = *rng.pick(&[0, 1, 2, -1, 7, i64::MIN, i64::MAX]);
        let op = match ty {
            Type::Float => Op::ConstFloat(*rng.pick(&[0.0, 1.5, -2.25, f64::INFINITY, f64::NAN])),
            Type::Bool => Op::ConstBool(rng.chance(0.5)),
            Type::Str => Op::ConstStr((*rng.pick(&["", "a", "héllo", "x\"y", "\n"])).to_owned()),
            Type::None => Op::ConstNone,
            _ => Op::ConstInt(n),
        };
        let result = self.fresh_name();
        let mut def = Def::new(result.clone(), Some(ty.clone()));
        if matches!(op, Op::ConstInt(_)) {
            def.constant = Some(n);
        }
        prefix.push(Instruction {
            result: Some(result.clone()),
            ty: None,
            op,
            loc: SourceLoc::new(1, 1),
        });
        available.push(def);
        result
    }

    pub(super) fn emit_box(
        &mut self,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        operand: ValueId,
        written: Type,
    ) -> ValueId {
        let string_box =
            written == Type::Dynamic && Self::type_of(available, &operand) == Some(Type::Str);
        let result = self.fresh_name();
        prefix.push(Instruction {
            result: Some(result.clone()),
            ty: Some(written.clone()),
            op: Op::Box { operand },
            loc: SourceLoc::new(1, 1),
        });
        let mut def = Def::new(result.clone(), Some(written));
        def.string_box = string_box;
        available.push(def);
        result
    }

    pub(super) fn emit_fn_ref(
        &mut self,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        callee: &str,
    ) -> ValueId {
        let result = self.fresh_name();
        prefix.push(Instruction {
            result: Some(result.clone()),
            ty: None,
            op: Op::FnRef {
                callee: FnName::from(callee),
            },
            loc: SourceLoc::new(1, 1),
        });
        available.push(Def::new(result.clone(), Some(Type::Function)));
        result
    }

    /// Pushes an instruction of noise 0 and records its result.
    pub(super) fn emit(
        &mut self,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        instr: Instruction,
    ) -> ValueId {
        let ty = instr.ty.clone().or_else(|| model::row_result(&instr.op));
        let result = instr
            .result
            .clone()
            .unwrap_or_else(|| ValueId::from("never"));
        available.push(Def::new(result.clone(), ty).with_kind(&instr.op));
        prefix.push(instr);
        result
    }

    /// The values in scope at the start of block `index`: the parameters of
    /// the function and those of the block.
    pub(super) fn available_at(&self, index: usize) -> Vec<Def> {
        let mut available: Vec<Def> = self
            .params
            .iter()
            .map(|param| Def::new(param.name.clone(), Some(param.ty.clone())))
            .collect();
        available.extend(
            self.block_params[index]
                .iter()
                .map(|param| Def::new(param.name.clone(), Some(param.ty.clone()))),
        );
        available
    }

    /// Generates block `index` of the plan; `closure_first` puts a
    /// `fn.closure` of the module's target first in its body.
    pub(super) fn block(&mut self, rng: &mut Rng, index: usize, closure_first: bool) -> Block {
        let label = self.labels[index].clone();
        let params = self.block_params[index].clone();
        let mut available = self.available_at(index);
        let mut instrs = Vec::new();
        if closure_first && index == 0 {
            let closure = self.fn_closure(rng, &mut available);
            instrs.extend(self.emitted(rng, &mut available, closure));
        }
        // The declaration of the plan is reached by a call: the entry block
        // of the first function of the plan starts with one, under noise as
        // arbitrary as any other.
        if index == 0
            && self.index == 0
            && let Some(spec) = self.plan.declaration()
        {
            let callee = FnName::from(spec.name.as_str());
            let call = self.call_of(rng, &mut available, &mut instrs, callee);
            instrs.extend(self.emitted(rng, &mut available, call));
        }
        for _ in 0..rng.between(0, 6) {
            instrs.extend(self.instructions(rng, &mut available));
        }
        let term = self.terminator(rng, index, &mut available, &mut instrs);
        Block {
            label,
            params,
            instrs,
            term,
        }
    }

    /// The instructions of one family: those its synthesized operands need,
    /// then its own.
    pub(super) fn instructions(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
    ) -> Vec<Instruction> {
        let family = rng.below(46);
        let emitted = self.family(rng, available, family);
        self.emitted(rng, available, emitted)
    }

    /// The instructions of one emitted operation: those its synthesized
    /// operands need, then the operation completed with its result, its
    /// written type and its location.
    pub(super) fn emitted(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        emitted: Emitted,
    ) -> Vec<Instruction> {
        let Emitted {
            prefix,
            op,
            written,
            has_result,
        } = emitted;
        let mut instrs = prefix;
        let result = if has_result {
            self.result_name(rng)
        } else if self.noisy(rng) && rng.chance(0.15) {
            Some(self.any_value(rng))
        } else {
            None
        };
        let ty = if self.noisy(rng) {
            match rng.below(4) {
                0 => None,
                _ => Some(random_type(rng)),
            }
        } else {
            written
        };
        let result_ty = ty.clone().or_else(|| model::row_result(&op));
        if let Some(result) = &result {
            let mut def = Def::new(result.clone(), result_ty).with_kind(&op);
            if let Op::Box { operand } = &op
                && ty.as_ref() == Some(&Type::Dynamic)
                && Self::type_of(available, operand) == Some(Type::Str)
            {
                def.string_box = true;
            }
            available.push(def);
        }
        instrs.push(Instruction {
            result,
            ty,
            op,
            loc: self.loc(rng),
        });
        instrs
    }
}

/// The location of every instruction and terminator of noise 0.
pub(super) const AT: SourceLoc = SourceLoc::new(1, 1);

/// An instruction at `@1:1`.
pub(super) fn instruction(result: Option<ValueId>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result,
        ty,
        op,
        loc: AT,
    }
}

/// What a family emits once its operands are picked.
pub(super) fn take(
    prefix: &mut Vec<Instruction>,
    op: Op,
    written: Option<Type>,
    has_result: bool,
) -> Emitted {
    Emitted {
        prefix: std::mem::take(prefix),
        op,
        written,
        has_result,
    }
}

/// `count` boxes.
pub(super) fn boxes_of(
    generator: &mut FunctionGen<'_>,
    rng: &mut Rng,
    available: &mut Vec<Def>,
    prefix: &mut Vec<Instruction>,
    count: usize,
) -> Vec<ValueId> {
    (0..count)
        .map(|_| generator.pick(rng, available, prefix, &Want::Box))
        .collect()
}
