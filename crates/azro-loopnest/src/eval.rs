//! A bounded interpreter for the nests of the crate.
//!
//! The interpreter runs a nest on a memory of lists and reports the memory
//! after the nest, or the fault that stops it. It serves two purposes: the
//! equivalence tests, which compare the original nest and its rewriting on
//! exhaustive small inputs, and [`validate_bounded`], which runs the guarded
//! fast path on a list of inputs.
//!
//! The interpreter is a model, not the Azro runtime: an index that does not
//! fit in an `i64` is a fault instead of a wrapped value. Inside the guarded
//! subset that never happens, since the guard bounds every parameter so that
//! no index arithmetic wraps.

use crate::affine::Affine;
use crate::nest::{Elem, Expr, FloatOp, IntOp, Nest};
use crate::transform::Rewritten;

/// One element of a list.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Word {
    /// An integer.
    Int(i64),
    /// A float, by its bits: two floats are equal when their bits are equal.
    Float(u64),
}

impl Word {
    /// The zero of the type of the elements.
    pub fn zero(elem: Elem) -> Word {
        match elem {
            Elem::Int => Word::Int(0),
            Elem::Float => Word::Float(0),
        }
    }
}

/// The lists of a program, by object.
#[derive(Debug, Clone, PartialEq)]
pub struct Memory {
    /// The elements of each object.
    pub objects: Vec<Vec<Word>>,
}

/// The inputs of a run: the parameters, the object of each class of names
/// and the memory before the nest.
#[derive(Debug, Clone, PartialEq)]
pub struct Input {
    /// The values of the parameters.
    pub params: Vec<i64>,
    /// For each class of names, the object it designates.
    pub objects: Vec<usize>,
    /// The memory before the nest.
    pub memory: Memory,
}

/// Why a nest stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fault {
    /// An index outside its list.
    OutOfBounds {
        /// The statement.
        stmt: usize,
        /// The list.
        base: usize,
        /// The index.
        index: i64,
    },
    /// An index, a bound or a counter that does not fit in an `i64`.
    Overflow {
        /// The statement, or the depth of the loop.
        at: usize,
    },
    /// The input does not match the nest: a parameter, a class or an object
    /// is missing.
    BadInput,
}

impl Input {
    /// An input where every list holds the zero of its type.
    pub fn zeros(nest: &Nest, params: &[i64], objects: &[usize]) -> Input {
        let count = nest
            .bases
            .len()
            .max(objects.iter().copied().max().map_or(0, |o| o + 1));
        let mut memory = Memory {
            objects: vec![Vec::new(); count],
        };
        for info in &nest.bases {
            let (Some(object), Some(len)) = (
                objects.get(info.class).copied(),
                params.get(info.len).copied(),
            ) else {
                continue;
            };
            if memory.objects[object].is_empty() && len > 0 {
                memory.objects[object] = vec![Word::zero(info.elem); len as usize];
            }
        }
        Input {
            params: params.to_vec(),
            objects: objects.to_vec(),
            memory,
        }
    }
}

/// The memory of the run, with the parameters and the objects of the classes.
struct State<'a> {
    memory: &'a mut Memory,
    params: &'a [i64],
    objects: &'a [usize],
}

fn value(
    expr: &Expr,
    nest: &Nest,
    state: &State<'_>,
    counters: &[i64],
    stmt: usize,
) -> Result<Word, Fault> {
    let read = |base: usize, index: &Affine| -> Result<Word, Fault> {
        let index = index
            .evaluate(counters, state.params)
            .ok_or(Fault::Overflow { at: stmt })?;
        let object = *state
            .objects
            .get(nest.bases[base].class)
            .ok_or(Fault::BadInput)?;
        let list = &state.memory.objects[object];
        if index >= 0 && (index as usize) < list.len() {
            Ok(list[index as usize])
        } else {
            Err(Fault::OutOfBounds { stmt, base, index })
        }
    };
    match expr {
        Expr::ConstInt(c) => Ok(Word::Int(*c)),
        Expr::ConstFloat(c) => Ok(Word::Float(c.to_bits())),
        Expr::Counter(k) => counters
            .get(*k)
            .copied()
            .map(Word::Int)
            .ok_or(Fault::BadInput),
        Expr::Param(p) => state
            .params
            .get(*p)
            .copied()
            .map(Word::Int)
            .ok_or(Fault::BadInput),
        Expr::Read { base, index } => read(*base, index),
        Expr::IntOp { op, lhs, rhs } => {
            let (Word::Int(a), Word::Int(b)) = (
                value(lhs, nest, state, counters, stmt)?,
                value(rhs, nest, state, counters, stmt)?,
            ) else {
                return Err(Fault::BadInput);
            };
            Ok(Word::Int(match op {
                IntOp::Add => a.wrapping_add(b),
                IntOp::Sub => a.wrapping_sub(b),
                IntOp::Mul => a.wrapping_mul(b),
            }))
        }
        Expr::FloatOp { op, lhs, rhs } => {
            let (Word::Float(a), Word::Float(b)) = (
                value(lhs, nest, state, counters, stmt)?,
                value(rhs, nest, state, counters, stmt)?,
            ) else {
                return Err(Fault::BadInput);
            };
            let (a, b) = (f64::from_bits(a), f64::from_bits(b));
            Ok(Word::Float(
                match op {
                    FloatOp::Add => a + b,
                    FloatOp::Sub => a - b,
                    FloatOp::Mul => a * b,
                }
                .to_bits(),
            ))
        }
    }
}

fn body(nest: &Nest, state: &mut State<'_>, counters: &[i64]) -> Result<(), Fault> {
    for (stmt, statement) in nest.body.iter().enumerate() {
        let index = statement
            .index
            .evaluate(counters, state.params)
            .ok_or(Fault::Overflow { at: stmt })?;
        let value = value(&statement.value, nest, state, counters, stmt)?;
        let object = *state
            .objects
            .get(nest.bases[statement.target].class)
            .ok_or(Fault::BadInput)?;
        let list = &mut state.memory.objects[object];
        if index < 0 || index as usize >= list.len() {
            return Err(Fault::OutOfBounds {
                stmt,
                base: statement.target,
                index,
            });
        }
        list[index as usize] = value;
    }
    Ok(())
}

fn level(nest: &Nest, state: &mut State<'_>, counters: &mut [i64], l: usize) -> Result<(), Fault> {
    if l == nest.loops.len() {
        return body(nest, state, counters);
    }
    let lp = &nest.loops[l];
    let evaluate = |e: &Affine| {
        e.evaluate(counters, state.params)
            .ok_or(Fault::Overflow { at: l })
    };
    let mut start = None;
    for lower in &lp.lowers {
        start = Some(start.map_or_else(|| evaluate(lower), |s: i64| Ok(s.max(evaluate(lower)?)))?);
    }
    let mut end = None;
    for upper in &lp.uppers {
        end = Some(end.map_or_else(|| evaluate(upper), |e: i64| Ok(e.min(evaluate(upper)?)))?);
    }
    let (Some(mut counter), Some(end)) = (start, end) else {
        return Err(Fault::BadInput);
    };
    while counter < end {
        counters[l] = counter;
        level(nest, state, counters, l + 1)?;
        counter = counter
            .checked_add(lp.step)
            .ok_or(Fault::Overflow { at: l })?;
    }
    Ok(())
}

/// Runs `first`, then `second` when it is given, on an input.
fn run_sequence(first: &Nest, second: Option<&Nest>, input: &Input) -> Result<Memory, Fault> {
    let mut memory = input.memory.clone();
    let mut state = State {
        memory: &mut memory,
        params: &input.params,
        objects: &input.objects,
    };
    let mut counters = vec![0; first.loops.len()];
    level(first, &mut state, &mut counters, 0)?;
    if let Some(second) = second {
        let mut counters = vec![0; second.loops.len()];
        level(second, &mut state, &mut counters, 0)?;
    }
    Ok(memory)
}

/// Runs a nest on an input.
pub fn run(nest: &Nest, input: &Input) -> Result<Memory, Fault> {
    run_sequence(nest, None, input)
}

/// The outcome of [`validate_bounded`] on a list of inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundedReport {
    /// The number of inputs.
    pub inputs: usize,
    /// The number of inputs on which the fast path and the original nest
    /// gave the same memory, or the same fault.
    pub equivalent: usize,
    /// The number of inputs on which the guard did not hold, so that the
    /// original nest ran.
    pub fallbacks: usize,
    /// The positions of the inputs on which the results differ.
    pub mismatches: Vec<usize>,
}

/// Runs the guarded rewriting of `rewritten` and the original nest on every
/// input and compares the results.
///
/// The guarded rewriting runs the rewritten nest when the guard holds for
/// the input, and the original nest otherwise. For a fusion the original is
/// the first nest followed by [`Rewritten::original_second`]. The result is a
/// count of the inputs on which the two agree: it is an evidence gathered on
/// these inputs, never a proof that the rewriting is equivalent on every
/// input.
pub fn validate_bounded(original: &Nest, rewritten: &Rewritten, inputs: &[Input]) -> BoundedReport {
    let mut report = BoundedReport {
        inputs: inputs.len(),
        equivalent: 0,
        fallbacks: 0,
        mismatches: Vec::new(),
    };
    for (position, input) in inputs.iter().enumerate() {
        let same = |a: usize, b: usize| input.objects.get(a) == input.objects.get(b);
        let following = rewritten.original_second.as_ref();
        let reference = run_sequence(original, following, input);
        let fast = rewritten.guard.holds(&input.params, &same);
        let result = if fast {
            let mut memory = input.memory.clone();
            let mut counters = vec![0; rewritten.nest.loops.len()];
            let mut state = State {
                memory: &mut memory,
                params: &input.params,
                objects: &input.objects,
            };
            let first = level(&rewritten.nest, &mut state, &mut counters, 0);
            let second = first.and_then(|_| {
                let Some(second) = &rewritten.second else {
                    return Ok(());
                };
                let mut counters = vec![0; second.loops.len()];
                level(second, &mut state, &mut counters, 0)
            });
            second.map(|_| memory)
        } else {
            report.fallbacks += 1;
            reference.clone()
        };
        if result == reference {
            report.equivalent += 1;
        } else {
            report.mismatches.push(position);
        }
    }
    report
}
