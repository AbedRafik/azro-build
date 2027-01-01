//! The instruction families of the function generator: one operation of
//! the IR per family, its operands picked or synthesized to satisfy its row.

use azro_ir::{BinaryOp, ClassName, FnName, Instruction, KwArg, Label, Op, Type};

use crate::model::{binary_operand, is_scalar, is_string_comparison, unary_operand};
use crate::rng::Rng;

use super::function::{Emitted, FunctionGen, boxes_of, instruction, take};
use super::{
    ATTRIBUTES, BINARY_CODES, BINARY_OPS, Def, KINDS, UNARY_CODES, UNARY_OPS, Want, random_type,
    union_with,
};

impl<'p> FunctionGen<'p> {
    /// One family of instructions.
    pub(super) fn family(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        family: usize,
    ) -> Emitted {
        let mut prefix = Vec::new();
        macro_rules! pick {
            ($want:expr) => {{ self.pick(rng, available, &mut prefix, &$want) }};
        }
        macro_rules! picks {
            ($want:expr, $count:expr) => {{ (0..$count).map(|_| pick!($want)).collect::<Vec<_>>() }};
        }
        macro_rules! row {
            ($op:expr) => {
                take(&mut prefix, $op, None, true)
            };
        }
        macro_rules! effect {
            ($op:expr) => {
                take(&mut prefix, $op, None, false)
            };
        }
        match family {
            0 => row!(Op::ConstInt(*rng.pick(&[
                0,
                1,
                2,
                -1,
                7,
                i64::MIN,
                i64::MAX
            ]))),
            1 => row!(Op::ConstFloat(*rng.pick(&[
                0.0,
                1.5,
                -2.25,
                f64::INFINITY,
                f64::NAN
            ]))),
            2 => row!(Op::ConstBool(rng.chance(0.5))),
            3 => row!(Op::ConstStr(
                (*rng.pick(&["", "a", "héllo", "x\"y", "\n"])).to_owned()
            )),
            4 => row!(Op::ConstNone),
            5 => {
                // The box of a scalar, into dynamic or a union with it.
                let operand = pick!(Want::Scalar);
                let written = match Self::type_of(available, &operand) {
                    Some(ty) if is_scalar(&ty) => {
                        if rng.chance(0.5) {
                            Type::Dynamic
                        } else {
                            union_with(rng, &ty)
                        }
                    }
                    _ => Type::Dynamic,
                };
                take(&mut prefix, Op::Box { operand }, Some(written), true)
            }
            6 => {
                // The unbox of a union into one of its members, or of a box
                // into a scalar.
                let operand = pick!(Want::UnionOrDynamic);
                let member = match Self::type_of(available, &operand) {
                    Some(Type::Union(members)) => members
                        .get(rng.below(members.len()))
                        .cloned()
                        .unwrap_or(Type::Int),
                    _ => rng.pick(&[Type::Int, Type::Float, Type::Bool]).clone(),
                };
                take(&mut prefix, Op::Unbox { operand }, Some(member), true)
            }
            7 => {
                let operand = pick!(Want::Box);
                row!(Op::KindTest {
                    operand,
                    kind: *rng.pick(&KINDS),
                })
            }
            // The three slot forms name a declared slot, or under noise 0
            // give way to another read when their pool is empty.
            8 if self.noise > 0.0 || self.has_any_slot() => {
                let slot = self.any_local_or_module_slot(rng);
                let operand = pick!(Want::Box);
                effect!(Op::StoreBox { slot, operand })
            }
            9 if self.noise > 0.0 || !self.plan.module_slots.is_empty() => {
                let slot = self.any_slot(rng);
                row!(Op::LoadGlobal { slot })
            }
            10 if self.noise > 0.0 || !self.local_slots.is_empty() => {
                let slot = self.any_local_slot(rng);
                let name = (*rng.pick(&["x", "y", ""])).to_owned();
                let module_slot = if self.noise > 0.0 || !self.plan.module_slots.is_empty() {
                    rng.chance(0.3).then(|| self.any_slot(rng))
                } else {
                    None
                };
                row!(Op::LoadLocal {
                    slot,
                    name,
                    module_slot,
                })
            }
            8..=10 => row!(Op::ErrCode),
            11 => {
                let operand = pick!(Want::Scalar);
                row!(Op::Truthy { operand })
            }
            12 => {
                let operand = pick!(Want::Dynamic);
                row!(Op::DynTruthy { operand })
            }
            13 => {
                let op = *rng.pick(&UNARY_OPS);
                let operand = pick!(Want::Compatible(unary_operand(op)));
                row!(Op::Unary { op, operand })
            }
            14 => self.binary(rng, available, &mut prefix),
            15 => self.call(rng, available, &mut prefix),
            16 => {
                let callee = pick!(Want::Box);
                let args = picks!(Want::Box, rng.between(0, 3));
                let kwargs = (0..rng.between(0, 2))
                    .map(|_| KwArg {
                        name: (*rng.pick(&["k", "x"])).to_owned(),
                        value: pick!(Want::Box),
                    })
                    .collect();
                row!(Op::DynCall {
                    callee,
                    args,
                    kwargs,
                })
            }
            17 => {
                let operand = pick!(Want::Box);
                effect!(Op::Print { operand })
            }
            18 => {
                let op = *rng.pick(&BINARY_CODES);
                let lhs = pick!(Want::Box);
                let rhs = pick!(Want::Box);
                row!(Op::DynBinop { op, lhs, rhs })
            }
            19 => {
                let op = *rng.pick(&UNARY_CODES);
                let operand = pick!(Want::Box);
                row!(Op::DynUnop { op, operand })
            }
            20..=23 => self.explicit(rng, available, &mut prefix, family),
            24 => {
                let elements = picks!(Want::Box, rng.between(0, 3));
                row!(Op::ListNew { elements })
            }
            25 => {
                let elements = picks!(Want::Box, rng.between(0, 3));
                row!(Op::TupleNew { elements })
            }
            26 => {
                let list = pick!(Want::ListReads);
                row!(Op::ListLen { list })
            }
            27 => {
                let list = pick!(Want::ListReads);
                let index = pick!(Want::IntOrBox);
                row!(Op::ListGet { list, index })
            }
            28 => {
                let list = pick!(Want::ListOnly);
                let index = pick!(Want::IntOrBox);
                let value = pick!(Want::Box);
                effect!(Op::ListSet { list, index, value })
            }
            29 => {
                let list = pick!(Want::ListOnly);
                let value = pick!(Want::Box);
                effect!(Op::ListAppend { list, value })
            }
            30 => {
                let count = rng.between(0, 3);
                let keys = picks!(Want::Box, count);
                let values = picks!(Want::Box, count);
                row!(Op::DictNew { keys, values })
            }
            31 => {
                let dict = pick!(Want::DictOnly);
                row!(Op::DictLen { dict })
            }
            32 => {
                let dict = pick!(Want::DictOnly);
                let key = pick!(Want::Box);
                row!(Op::DictGet { dict, key })
            }
            33 => {
                let dict = pick!(Want::DictOnly);
                let key = pick!(Want::Box);
                row!(Op::DictHas { dict, key })
            }
            34 => {
                let dict = pick!(Want::DictOnly);
                let key = pick!(Want::Box);
                let value = pick!(Want::Box);
                effect!(Op::DictSet { dict, key, value })
            }
            35 => {
                let callee = match self.plan.plain_function() {
                    Some(name) if !self.noisy(rng) => FnName::from(name),
                    _ => self.any_function(rng),
                };
                row!(Op::FnRef { callee })
            }
            36 => self.fn_closure(rng, available),
            37 => self.closure_get(rng, &mut prefix),
            38 => self.class_new(rng, available, &mut prefix),
            39..=42 => self.instance_form(rng, available, &mut prefix, family),
            43 => row!(Op::ErrTake),
            44 => row!(Op::ErrCode),
            45 => {
                let list = pick!(Want::ListOnly);
                let callback = pick!(Want::Box);
                row!(if rng.chance(0.5) {
                    Op::ListMap { list, callback }
                } else {
                    Op::ListFilter { list, callback }
                })
            }
            _ => unreachable!("the families are numbered 0 to 45"),
        }
    }

    pub(super) fn explicit(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        family: usize,
    ) -> Emitted {
        let scalar_element = rng.pick(&[Type::Int, Type::Float]).clone();
        match family {
            20 => {
                let value = self.pick(rng, available, prefix, &Want::Exact(scalar_element.clone()));
                let align = *rng.pick(&[8, 16, 32]);
                take(
                    prefix,
                    Op::MemBlockAlloc { value, align },
                    Some(Type::Own {
                        element: Box::new(scalar_element),
                        align,
                    }),
                    true,
                )
            }
            21 => {
                let owner = self.pick(rng, available, prefix, &Want::Owner);
                let element = match Self::type_of(available, &owner) {
                    Some(Type::Own { element, .. }) => element,
                    _ => Box::new(Type::Int),
                };
                take(
                    prefix,
                    Op::MemBlockBorrow { owner },
                    Some(Type::Ref { element }),
                    true,
                )
            }
            22 => {
                let want = if rng.chance(0.5) {
                    Want::Owner
                } else {
                    Want::Reference
                };
                let pointer = self.pick(rng, available, prefix, &want);
                let element = match Self::type_of(available, &pointer) {
                    Some(Type::Own { element, .. }) | Some(Type::Ref { element }) => *element,
                    _ => Type::Int,
                };
                take(prefix, Op::MemBlockRead { pointer }, Some(element), true)
            }
            _ => {
                let owner = self.pick(rng, available, prefix, &Want::Owner);
                take(prefix, Op::MemBlockRelease { owner }, None, false)
            }
        }
    }

    /// Family 38: a `class.new` of a class of the module, with a base or
    /// without one.
    pub(super) fn class_new(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
    ) -> Emitted {
        let class = match self.plan.classes.first() {
            Some(class) if !self.noisy(rng) => class.name.clone(),
            // Without a class, a class.new of noise 0 breaks V16: another
            // creation stands here instead.
            None if !self.noisy(rng) => {
                return take(
                    prefix,
                    Op::DictNew {
                        keys: Vec::new(),
                        values: Vec::new(),
                    },
                    None,
                    true,
                );
            }
            _ => ClassName::from(*rng.pick(&["K", "L", "M"])),
        };
        let base = if rng.chance(0.3) {
            Some(self.pick(rng, available, prefix, &Want::Box))
        } else {
            None
        };
        take(prefix, Op::ClassNew { class, base }, None, true)
    }

    pub(super) fn instance_form(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        family: usize,
    ) -> Emitted {
        let name = if self.noisy(rng) {
            (*rng.pick(&["x", "m", ""])).to_owned()
        } else {
            (*rng.pick(&ATTRIBUTES)).to_owned()
        };
        match family {
            39 => {
                let class = self.pick(rng, available, prefix, &Want::ClassObject);
                let count = rng.between(0, 2);
                let args = boxes_of(self, rng, available, prefix, count);
                take(prefix, Op::InstanceNew { class, args }, None, true)
            }
            40 => {
                let instance = self.pick(rng, available, prefix, &Want::Instance);
                take(prefix, Op::InstanceGet { instance, name }, None, true)
            }
            41 => {
                let instance = self.pick(rng, available, prefix, &Want::Instance);
                let value = self.pick(rng, available, prefix, &Want::Box);
                take(
                    prefix,
                    Op::InstanceSet {
                        instance,
                        name,
                        value,
                    },
                    None,
                    false,
                )
            }
            _ => {
                let instance = self.pick(rng, available, prefix, &Want::Instance);
                let count = rng.between(0, 2);
                let args = boxes_of(self, rng, available, prefix, count);
                take(
                    prefix,
                    Op::InstanceCall {
                        instance,
                        name,
                        args,
                    },
                    None,
                    true,
                )
            }
        }
    }

    /// Family 37: the read of a captured value, in the function a
    /// `fn.closure` names and below the count it captures.
    pub(super) fn closure_get(&mut self, rng: &mut Rng, prefix: &mut Vec<Instruction>) -> Emitted {
        let in_target = self.spec.closure_target
            && self.plan.closure_used
            && self.plan.closure_count > 0
            && !self.noisy(rng);
        if !in_target && !self.noisy(rng) {
            // Outside its target a closure.get breaks V15: another read
            // stands here instead.
            return take(prefix, Op::ErrCode, None, true);
        }
        let (env, index) = if in_target {
            (
                self.params[0].name.clone(),
                rng.below(self.plan.closure_count) as u32,
            )
        } else {
            (self.any_value(rng), rng.between(0, 3) as u32)
        };
        take(prefix, Op::ClosureGet { env, index }, None, true)
    }

    pub(super) fn binary(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
    ) -> Emitted {
        let op = *rng.pick(&BINARY_OPS);
        let (lhs, rhs, written) = if is_string_comparison(op) {
            (
                self.pick(rng, available, prefix, &Want::StrOrStringBox),
                self.pick(rng, available, prefix, &Want::StrOrStringBox),
                None,
            )
        } else if matches!(op, BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor) {
            let want = if rng.chance(0.5) {
                Type::Int
            } else {
                Type::Bool
            };
            // R1: the written type of the row is the type of its operands.
            let lhs = self.pick(rng, available, prefix, &Want::Exact(want.clone()));
            let rhs = self.pick(rng, available, prefix, &Want::Exact(want.clone()));
            let written = rng.chance(0.3).then_some(want);
            (lhs, rhs, written)
        } else if op == BinaryOp::IPow {
            let lhs = self.pick(rng, available, prefix, &Want::Compatible(Type::Int));
            let rhs = match self.find(rng, available, &Want::NonNegativeConst) {
                Some(def) => def.id,
                None => self.emit_const_int(available, prefix, 1),
            };
            let written = if rng.chance(0.3) {
                Type::Int
            } else {
                Type::Union(vec![Type::Int, Type::Float])
            };
            (lhs, rhs, Some(written))
        } else {
            let expected = binary_operand(op).unwrap_or(Type::Int);
            let lhs = self.pick(rng, available, prefix, &Want::Compatible(expected.clone()));
            let rhs = self.pick(rng, available, prefix, &Want::Compatible(expected));
            (lhs, rhs, None)
        };
        take(prefix, Op::Binary { op, lhs, rhs }, written, true)
    }

    /// A `fn.closure` of the module's target, or under noise of any function.
    pub(super) fn fn_closure(&mut self, rng: &mut Rng, available: &mut Vec<Def>) -> Emitted {
        let mut prefix = Vec::new();
        let target = self.plan.functions.iter().find(|spec| spec.closure_target);
        // Outside its target, a fn.closure of noise 0 breaks V15: a
        // function value stands here instead.
        if target.is_none() && !self.noisy(rng) {
            let callee = match self.plan.plain_function() {
                Some(name) => FnName::from(name),
                None => return take(&mut prefix, Op::ErrCode, None, true),
            };
            return take(&mut prefix, Op::FnRef { callee }, None, true);
        }
        let (callee, count) = match target {
            Some(spec) if !self.noisy(rng) => {
                (FnName::from(spec.name.as_str()), self.plan.closure_count)
            }
            _ => (self.any_function(rng), rng.below(4)),
        };
        let captured = boxes_of(self, rng, available, &mut prefix, count);
        take(&mut prefix, Op::FnClosure { callee, captured }, None, true)
    }

    /// A `call` of a function of the plan, or under noise of any function.
    pub(super) fn call(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
    ) -> Emitted {
        let callee = self.any_function(rng);
        self.call_of(rng, available, prefix, callee)
    }

    /// A `call` of `callee`: its arguments follow the signature of `callee`
    /// when it is a function of the plan and the choice is not arbitrary. A
    /// function a `fn.closure` names is called with the closure that names
    /// it as its first argument (V15): a `fn.closure` of it stands before
    /// the call.
    pub(super) fn call_of(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        prefix: &mut Vec<Instruction>,
        callee: FnName,
    ) -> Emitted {
        let spec = (!self.noisy(rng))
            .then(|| self.plan.function(callee.as_str()))
            .flatten();
        let mut args = Vec::new();
        match spec {
            Some(spec) => {
                for (position, ty) in spec.params.iter().enumerate() {
                    if position == 0 && spec.closure_target {
                        let captured =
                            boxes_of(self, rng, available, prefix, self.plan.closure_count);
                        let closure = self.fresh_name();
                        let op = Op::FnClosure {
                            callee: callee.clone(),
                            captured,
                        };
                        self.emit(
                            available,
                            prefix,
                            instruction(Some(closure.clone()), None, op),
                        );
                        args.push(closure);
                        continue;
                    }
                    let want = match ty {
                        Type::Dynamic => Want::Box,
                        _ => Want::Compatible(ty.clone()),
                    };
                    args.push(self.pick(rng, available, prefix, &want));
                }
            }
            None => args.extend((0..rng.between(0, 3)).map(|_| self.any_value(rng))),
        }
        let written = match spec {
            Some(spec) => Some(spec.result.clone()),
            None if rng.chance(0.5) => Some(random_type(rng)),
            None => None,
        };
        let catch = if rng.chance(0.25) {
            Some(self.catch_label())
        } else if self.noisy(rng) && rng.chance(0.3) {
            Some(Label::from(*rng.pick(&["entry", "err", "nowhere", "b1"])))
        } else {
            None
        };
        take(
            prefix,
            Op::Call {
                callee,
                args,
                catch,
            },
            written,
            true,
        )
    }
}
