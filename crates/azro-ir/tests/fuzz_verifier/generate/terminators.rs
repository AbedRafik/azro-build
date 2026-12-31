//! The terminators of the function generator: the blocks a guarded call
//! names as its catch target, the `err` block, and the edges and the
//! returns of the planned blocks.

use azro_ir::{Block, Edge, Instruction, Label, Op, Param, Terminator, Type, ValueId};

use crate::rng::Rng;

use super::function::{AT, FunctionGen, instruction};
use super::{BINARY_CODES, Def, ERROR_CODES, UNARY_CODES, Want};

impl<'p> FunctionGen<'p> {
    /// The label of a new catch block, generated after the planned blocks.
    pub(super) fn catch_label(&mut self) -> Label {
        let label = Label::from(format!("catch{}", self.catch_blocks.len()));
        self.catch_blocks.push(label.clone());
        label
    }

    /// A catch block: it starts with `err.take`, optionally preceded by
    /// `err.code`, and returns when the function returns nothing or a value
    /// in scope fits its result; under noise its body is arbitrary.
    pub(super) fn catch_block(&mut self, rng: &mut Rng, label: &Label) -> Block {
        let mut available = self.available_at(0);
        if self.noisy(rng) {
            let mut instrs = Vec::new();
            for _ in 0..rng.between(0, 3) {
                instrs.extend(self.instructions(rng, &mut available));
            }
            let term = self.arbitrary_terminator(rng);
            return Block {
                label: label.clone(),
                params: Vec::new(),
                instrs,
                term,
            };
        }
        let mut instrs = Vec::new();
        if rng.chance(0.3) {
            let code = self.fresh_name();
            instrs.push(instruction(Some(code.clone()), None, Op::ErrCode));
            available.push(Def::new(code, Some(Type::Int)));
        }
        let taken = self.fresh_name();
        instrs.push(instruction(Some(taken.clone()), None, Op::ErrTake));
        available.push(Def::new(taken, Some(Type::Dynamic)));
        let returned = (self.result != Type::None)
            .then(|| self.find(rng, &available, &Want::Compatible(self.result.clone())))
            .flatten();
        let term = match returned {
            Some(def) => Terminator::Ret {
                value: Some(def.id.clone()),
                loc: AT,
            },
            None if self.result == Type::None => Terminator::Ret {
                value: None,
                loc: AT,
            },
            None => self.raise(rng, &mut available, &mut instrs),
        };
        Block {
            label: label.clone(),
            params: Vec::new(),
            instrs,
            term,
        }
    }

    /// The `err` block: bare under noise 0; under noise with a parameter, an
    /// instruction or another terminator.
    pub(super) fn err_block(&mut self, rng: &mut Rng) -> Block {
        let mut err = Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        };
        if self.noisy(rng) {
            match rng.below(3) {
                0 => err.params.push(Param {
                    name: ValueId::from("x"),
                    ty: Type::Dynamic,
                }),
                1 => err.instrs.push(instruction(None, None, Op::ErrCode)),
                _ => {
                    err.term = Terminator::Ret {
                        value: None,
                        loc: AT,
                    }
                }
            }
        }
        err
    }

    /// The terminator of planned block `index`; an operand it synthesizes
    /// adds its instructions to `instrs`, before the terminator.
    pub(super) fn terminator(
        &mut self,
        rng: &mut Rng,
        index: usize,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
    ) -> Terminator {
        if self.noisy(rng) {
            return self.arbitrary_terminator(rng);
        }
        match rng.below(10) {
            3..=5 => self.jump_forward(rng, index, available, instrs),
            6..=7 => self.br_forward(rng, index, available, instrs),
            8 => self.raise(rng, available, instrs),
            _ => self.ret(rng, available, instrs),
        }
    }

    /// A `ret` that returns a value compatible with the result type of the
    /// function, or nothing when it returns `none`.
    pub(super) fn ret(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
    ) -> Terminator {
        if self.result == Type::None {
            return Terminator::Ret {
                value: None,
                loc: AT,
            };
        }
        let value = self.pick(
            rng,
            available,
            instrs,
            &Want::Compatible(self.result.clone()),
        );
        Terminator::Ret {
            value: Some(value),
            loc: AT,
        }
    }

    /// An edge to a planned block after `index`, with one argument per
    /// parameter of its block; `None` when no such block exists.
    pub(super) fn forward_edge(
        &mut self,
        rng: &mut Rng,
        index: usize,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
        exclude: Option<usize>,
    ) -> Option<(usize, Edge)> {
        let candidates: Vec<usize> = (index + 1..self.labels.len())
            .filter(|&target| Some(target) != exclude)
            .collect();
        let &target = candidates.get(rng.below(candidates.len()))?;
        let mut args = Vec::new();
        for param in &self.block_params[target].clone() {
            let want = match param.ty {
                Type::Dynamic => Want::Box,
                ref ty => Want::Compatible(ty.clone()),
            };
            args.push(self.pick(rng, available, instrs, &want));
        }
        Some((
            target,
            Edge {
                target: self.labels[target].clone(),
                args,
            },
        ))
    }

    pub(super) fn jump_forward(
        &mut self,
        rng: &mut Rng,
        index: usize,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
    ) -> Terminator {
        match self.forward_edge(rng, index, available, instrs, None) {
            Some((_, edge)) => Terminator::Jump {
                target: edge.target,
                args: edge.args,
                loc: AT,
            },
            None => self.ret(rng, available, instrs),
        }
    }

    pub(super) fn br_forward(
        &mut self,
        rng: &mut Rng,
        index: usize,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
    ) -> Terminator {
        let Some((then_target, then_edge)) = self.forward_edge(rng, index, available, instrs, None)
        else {
            return self.ret(rng, available, instrs);
        };
        let Some((_, else_edge)) =
            self.forward_edge(rng, index, available, instrs, Some(then_target))
        else {
            return Terminator::Jump {
                target: then_edge.target,
                args: then_edge.args,
                loc: AT,
            };
        };
        let cond = self.pick(rng, available, instrs, &Want::Exact(Type::Bool));
        Terminator::Br {
            cond,
            then_edge,
            else_edge,
            loc: AT,
        }
    }

    /// One of the five `raise` terminators, whose operands follow R5.
    pub(super) fn raise(
        &mut self,
        rng: &mut Rng,
        available: &mut Vec<Def>,
        instrs: &mut Vec<Instruction>,
    ) -> Terminator {
        match rng.below(5) {
            0 => Terminator::Raise {
                code: *rng.pick(&ERROR_CODES),
                loc: AT,
            },
            1 => {
                let unary = rng.chance(0.3);
                let op = if unary {
                    *rng.pick(&UNARY_CODES)
                } else {
                    *rng.pick(&BINARY_CODES)
                };
                let lhs = self.pick(rng, available, instrs, &Want::Box);
                let rhs = (!unary).then(|| self.pick(rng, available, instrs, &Want::Box));
                Terminator::RaiseType {
                    op,
                    lhs,
                    rhs,
                    loc: AT,
                }
            }
            2 => Terminator::RaiseUndefined {
                name: (*rng.pick(&["x", "y", ""])).to_owned(),
                loc: AT,
            },
            3 => {
                let code = self.pick(rng, available, instrs, &Want::Exact(Type::Int));
                let text = self.pick(rng, available, instrs, &Want::Box);
                Terminator::RaiseErr {
                    code,
                    text,
                    loc: AT,
                }
            }
            _ => {
                let value = self.pick(rng, available, instrs, &Want::Box);
                Terminator::RaiseValue { value, loc: AT }
            }
        }
    }

    /// A terminator of any shape, with labels and values of the pools.
    pub(super) fn arbitrary_terminator(&mut self, rng: &mut Rng) -> Terminator {
        let label =
            |rng: &mut Rng| Label::from(*rng.pick(&["entry", "err", "b1", "b2", "nowhere", ""]));
        let args = |generator: &mut Self, rng: &mut Rng| {
            (0..rng.between(0, 3))
                .map(|_| generator.any_value(rng))
                .collect::<Vec<_>>()
        };
        let loc = self.loc(rng);
        match rng.below(9) {
            0 => Terminator::Jump {
                target: label(rng),
                args: args(self, rng),
                loc,
            },
            1 => Terminator::Br {
                cond: self.any_value(rng),
                then_edge: Edge {
                    target: label(rng),
                    args: args(self, rng),
                },
                else_edge: Edge {
                    target: label(rng),
                    args: args(self, rng),
                },
                loc,
            },
            2 => Terminator::Ret {
                value: Some(self.any_value(rng)),
                loc,
            },
            3 => Terminator::Ret { value: None, loc },
            4 => Terminator::RetErr,
            5 => Terminator::Raise {
                code: *rng.pick(&ERROR_CODES),
                loc,
            },
            6 => Terminator::RaiseType {
                op: *rng.pick(&BINARY_CODES),
                lhs: self.any_value(rng),
                rhs: rng.chance(0.5).then(|| self.any_value(rng)),
                loc,
            },
            7 => Terminator::RaiseUndefined {
                name: (*rng.pick(&["x", ""])).to_owned(),
                loc,
            },
            _ => Terminator::RaiseValue {
                value: self.any_value(rng),
                loc,
            },
        }
    }
}
