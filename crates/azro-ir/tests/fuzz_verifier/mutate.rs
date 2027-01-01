//! The mutator of the fuzz target: it breaks one rule of the model in a
//! module that follows every rule, at a random site.
//!
//! A module of noise above 0 breaks rules at random, and the verifier stops
//! at its first failure: V1 then hides the rules after it. A mutation breaks
//! one rule and leaves the others whole, so the refusal path of that rule is
//! the one that runs. Every rule with a refusal path has its mutation in
//! [`MUTATIONS`]; [`mutate`] applies one that fits the module, when one does.

use azro_ir::{
    BinaryOp, ClassName, FnName, Instruction, Label, Op, SlotId, SourceLoc, Terminator, Type,
    ValueId,
};

use crate::rng::Rng;

/// A mutation: its rule, and whether it applied.
type Mutation = (&'static str, fn(&mut azro_ir::Module, &mut Rng) -> bool);

/// One instruction at `@1:1` that precedes the one being changed.
fn inserted(result: Option<&str>, op: Op) -> Instruction {
    Instruction {
        result: result.map(ValueId::from),
        ty: None,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// A function of the module, when there is one.
fn function<'m>(
    module: &'m mut azro_ir::Module,
    rng: &mut Rng,
) -> Option<&'m mut azro_ir::Function> {
    let index = rng.below(module.functions.len());
    module.functions.get_mut(index)
}

/// A block of `function` and the index of an instruction of it that `fits`.
fn site(
    function: &mut azro_ir::Function,
    rng: &mut Rng,
    fits: fn(&Op) -> bool,
) -> Option<(usize, usize)> {
    let sites: Vec<(usize, usize)> = function
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, block)| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter(|(_, instr)| fits(&instr.op))
                .map(move |(i, _)| (b, i))
        })
        .collect();
    let index = rng.below(sites.len());
    sites.get(index).copied()
}

/// The site of the instruction that defines `value` in `function`.
fn definition(function: &azro_ir::Function, value: &ValueId) -> Option<(usize, usize)> {
    function
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, block)| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter(move |(_, instr)| instr.result.as_ref() == Some(value))
                .map(move |(i, _)| (b, i))
        })
        .next()
}

/// V14: the object of a collection or an instance form becomes a box of a
/// managed kind the form refuses: its definition creates the other kind.
fn other_managed_kind(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let wants = |op: &Op| {
        matches!(
            op,
            Op::ListSet { .. }
                | Op::ListAppend { .. }
                | Op::ListMap { .. }
                | Op::ListFilter { .. }
                | Op::DictLen { .. }
                | Op::DictGet { .. }
                | Op::DictHas { .. }
                | Op::DictSet { .. }
                | Op::InstanceNew { .. }
                | Op::InstanceGet { .. }
                | Op::InstanceSet { .. }
                | Op::InstanceCall { .. }
        )
    };
    let Some((b, i)) = site(function, rng, wants) else {
        return false;
    };
    let Some(object) = crate::model::operands(&function.blocks[b].instrs[i].op)
        .into_iter()
        .next()
    else {
        return false;
    };
    let Some((db, di)) = definition(function, object) else {
        return false;
    };
    if crate::model::produced_kind(&function.blocks[db].instrs[di].op).is_none() {
        return false;
    }
    // The kinds the form admits, then a creation of a kind it refuses.
    let admitted: &[azro_ir::Kind] = match &function.blocks[b].instrs[i].op {
        Op::DictLen { .. } | Op::DictGet { .. } | Op::DictHas { .. } | Op::DictSet { .. } => {
            &[azro_ir::Kind::Dict][..]
        }
        Op::InstanceNew { .. } => &[azro_ir::Kind::Class][..],
        Op::InstanceGet { .. } | Op::InstanceSet { .. } | Op::InstanceCall { .. } => {
            &[azro_ir::Kind::Instance][..]
        }
        _ => &[azro_ir::Kind::List][..],
    };
    let refused = [
        Op::DictNew {
            keys: Vec::new(),
            values: Vec::new(),
        },
        Op::ListNew {
            elements: Vec::new(),
        },
        Op::TupleNew {
            elements: Vec::new(),
        },
        Op::ClassNew {
            class: ClassName::from("M"),
            base: None,
        },
    ]
    .into_iter()
    .find(|op| crate::model::produced_kind(op).is_some_and(|kind| !admitted.contains(&kind)));
    let Some(refused) = refused else {
        return false;
    };
    function.blocks[db].instrs[di].op = refused;
    true
}

/// V16: a `class.new` names a class the module does not declare, or an
/// instance form takes an empty name.
fn class_form(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let is_form = |op: &Op| {
        matches!(
            op,
            Op::ClassNew { .. }
                | Op::InstanceGet { .. }
                | Op::InstanceSet { .. }
                | Op::InstanceCall { .. }
        )
    };
    let Some((b, i)) = site(function, rng, is_form) else {
        return false;
    };
    match &mut function.blocks[b].instrs[i].op {
        Op::ClassNew { class, .. } => *class = ClassName::from("M"),
        Op::InstanceGet { name, .. }
        | Op::InstanceSet { name, .. }
        | Op::InstanceCall { name, .. } => *name = String::new(),
        _ => return false,
    }
    true
}

/// V16 (b): a method of a class names the module body.
fn method_names_the_body(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let index = rng.below(module.classes.len());
    let Some(class) = module.classes.get_mut(index) else {
        return false;
    };
    let method = rng.below(class.methods.len());
    let Some((_, target)) = class.methods.get_mut(method) else {
        return false;
    };
    *target = FnName::from("module");
    true
}

/// V15: a `closure.get` reads past the environment, a `fn.closure` captures
/// one more value than the others, or a `fn.ref` names a closure target.
fn closure_form(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let targets: Vec<String> = module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .filter_map(|instr| match &instr.op {
            Op::FnClosure { callee, .. } => Some(callee.as_str().to_owned()),
            _ => None,
        })
        .collect();
    // A fn.closure that captures more than the others breaks V15 only when
    // another closure of its callee states the count.
    let counted: Vec<&String> = targets
        .iter()
        .filter(|target| {
            targets
                .iter()
                .filter(|other| other.as_str() == target.as_str())
                .count()
                >= 2
        })
        .collect();
    if targets.is_empty() {
        return false;
    }
    let Some(function) = function(module, rng) else {
        return false;
    };
    let counted = counted.first().cloned();
    let Some((b, i)) = site(function, rng, |op| {
        matches!(
            op,
            Op::ClosureGet { .. } | Op::FnClosure { .. } | Op::FnRef { .. }
        )
    }) else {
        return false;
    };
    match &mut function.blocks[b].instrs[i].op {
        Op::ClosureGet { index, .. } => *index = u32::MAX,
        Op::FnClosure {
            callee, captured, ..
        } => {
            let Some(counted) = counted else {
                return false;
            };
            if *callee.as_str() != *counted {
                return false;
            }
            captured.push(
                captured
                    .first()
                    .cloned()
                    .unwrap_or_else(|| ValueId::from("a")),
            );
        }
        Op::FnRef { callee } => {
            let target = targets[rng.below(targets.len())].clone();
            *callee = FnName::from(target);
        }
        _ => return false,
    }
    true
}

/// Whether `op` is a `fn.closure` naming `callee`.
fn is_closure_of(op: &Op, callee: &str) -> bool {
    matches!(op, Op::FnClosure { callee: named, .. } if named.as_str() == callee)
}

/// Whether `op` is a `call` of one of `targets` that takes an argument.
fn calls_target(op: &Op, targets: &[&str]) -> bool {
    matches!(op, Op::Call { callee, args, .. } if !args.is_empty() && targets.contains(&callee.as_str()))
}

/// The count every `fn.closure` of `callee` captures in the module; 0 when
/// none does.
fn captured_count(module: &azro_ir::Module, callee: &str) -> usize {
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .find_map(|instr| match &instr.op {
            Op::FnClosure {
                callee: named,
                captured,
            } if named.as_str() == callee => Some(captured.len()),
            _ => None,
        })
        .unwrap_or(0)
}

/// Whether a parameter or an instruction of `function` defines `value`.
fn defines(function: &azro_ir::Function, value: &ValueId) -> bool {
    function.params.iter().any(|param| param.name == *value)
        || function
            .blocks
            .iter()
            .any(|block| block.params.iter().any(|param| param.name == *value))
        || function
            .blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .any(|instr| instr.result.as_ref() == Some(value))
}

/// The definition of `value` that reaches the instruction `i` of the block
/// `b` of `function`: a parameter of the function, or the result of an
/// instruction of the block before it. The type is the one the rules give.
fn reaching_definition<'f>(
    function: &'f azro_ir::Function,
    b: usize,
    i: usize,
    value: &ValueId,
) -> Option<(Option<Type>, Option<&'f Op>)> {
    if let Some(param) = function.params.iter().find(|param| param.name == *value) {
        return Some((Some(param.ty.clone()), None));
    }
    let instr = function
        .blocks
        .get(b)?
        .instrs
        .get(..i)?
        .iter()
        .find(|instr| instr.result.as_ref() == Some(value))?;
    Some((
        instr
            .ty
            .clone()
            .or_else(|| crate::model::row_result(&instr.op)),
        Some(&instr.op),
    ))
}

/// A `fn.closure` of `callee` capturing `count` boxes, whose result is named
/// `prefix`: the instructions that precede it (one int box, captured `count`
/// times) and its own, and the name of its result.
fn closure_of(callee: &FnName, count: usize, prefix: &str) -> (Vec<Instruction>, ValueId) {
    let mut instrs = Vec::new();
    let mut captured = Vec::new();
    if count > 0 {
        let int = format!("{prefix}c");
        let boxed = format!("{prefix}b");
        instrs.push(inserted(Some(&int), Op::ConstInt(1)));
        instrs.push(Instruction {
            result: Some(ValueId::from(boxed.as_str())),
            ty: Some(Type::Dynamic),
            op: Op::Box {
                operand: ValueId::from(int.as_str()),
            },
            loc: SourceLoc::new(1, 1),
        });
        captured = vec![ValueId::from(boxed.as_str()); count];
    }
    instrs.push(inserted(
        Some(prefix),
        Op::FnClosure {
            callee: callee.clone(),
            captured,
        },
    ));
    let name = ValueId::from(prefix);
    (instrs, name)
}

/// The wrong environment of a `call` of a function a `fn.closure` names.
struct WrongEnvironment {
    /// The name of the first argument of the call.
    name: ValueId,
    /// Define that name in the calling function, before the call.
    defines: Vec<Instruction>,
    /// A function of another index and the instructions its entry block
    /// ends with: they build a closure of that name there.
    elsewhere: Option<(usize, Vec<Instruction>)>,
}

/// V15 (AZ-0316): the first argument of a `call` of a function a `fn.closure`
/// names is not a closure of that callee built in the calling function. The
/// wrong shape is the name of a closure another function builds, which a
/// function value of the calling function holds or a `fn.ref` of a plain
/// function takes before the call (another function builds the closure when
/// no closure of another function has a name the calling function can take),
/// or a closure of another callee built in the calling function. V1, V2, V4
/// and V6 admit both; V15 alone refuses. The target checks the mutation over
/// its stream.
pub(crate) fn closure_call(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    // The functions a `fn.closure` names, and the closures of the module by
    // the function that builds them.
    let mut targets: Vec<&str> = Vec::new();
    let mut closures: Vec<(usize, &str)> = Vec::new();
    for (f, function) in module.functions.iter().enumerate() {
        for instr in function.blocks.iter().flat_map(|block| &block.instrs) {
            if let Op::FnClosure { callee, .. } = &instr.op {
                targets.push(callee.as_str());
                if let Some(result) = &instr.result {
                    closures.push((f, result.as_str()));
                }
            }
        }
    }
    // The calls of such a function that take an argument, and the one mutated.
    let targets = targets.as_slice();
    let sites: Vec<(usize, usize, usize)> = module
        .functions
        .iter()
        .enumerate()
        .flat_map(|(f, function)| {
            function
                .blocks
                .iter()
                .enumerate()
                .flat_map(move |(b, block)| {
                    block
                        .instrs
                        .iter()
                        .enumerate()
                        .filter(|(_, instr)| calls_target(&instr.op, targets))
                        .map(move |(i, _)| (f, b, i))
                })
        })
        .collect();
    let Some(&(f, b, i)) = sites.get(rng.below(sites.len())) else {
        return false;
    };
    let Some(calling) = module.functions.get(f) else {
        return false;
    };
    let Some(Op::Call { callee, .. }) = calling
        .blocks
        .get(b)
        .and_then(|block| block.instrs.get(i))
        .map(|instr| &instr.op)
    else {
        return false;
    };
    let callee = callee.as_str();
    let has_err = |function: &azro_ir::Function| {
        function
            .blocks
            .iter()
            .any(|block| block.label.as_str() == "err")
    };
    // A function of the module a `fn.ref` may name: with blocks, neither the
    // module body nor a function a `fn.closure` names (V15, V17).
    let plain = module.functions.iter().find(|function| {
        function.name.as_str() != "module"
            && !function.blocks.is_empty()
            && !targets.contains(&function.name.as_str())
    });

    // The name of a closure another function builds. The calling function
    // already holds a function value under that name, or a `fn.ref` of a
    // plain function takes the name before the call.
    let foreign: Vec<&str> = closures
        .iter()
        .filter(|(g, _)| *g != f)
        .map(|(_, name)| *name)
        .collect();
    let named = foreign
        .get(rng.below(foreign.len()))
        .copied()
        .and_then(|name| {
            let value = ValueId::from(name);
            match reaching_definition(calling, b, i, &value) {
                // A function value of the calling function that is no
                // closure of the callee.
                Some((Some(ty), op)) if !op.is_some_and(|op| is_closure_of(op, callee)) => {
                    crate::model::compatible(&ty, &Type::Function).then(|| WrongEnvironment {
                        name: value,
                        defines: Vec::new(),
                        elsewhere: None,
                    })
                }
                // The calling function does not define the name: a `fn.ref`
                // of a function no `fn.closure` names defines it.
                None if !defines(calling, &value) => plain.map(|plain| WrongEnvironment {
                    name: value,
                    defines: vec![inserted(
                        Some(name),
                        Op::FnRef {
                            callee: plain.name.clone(),
                        },
                    )],
                    elsewhere: None,
                }),
                _ => None,
            }
        });
    // No closure of another function has a name the calling function can
    // take: another function with an `err` block builds one of the callee
    // under a fresh name, which a `fn.ref` takes in the calling function.
    let named = named.or_else(|| {
        let host = module
            .functions
            .iter()
            .enumerate()
            .find(|(g, function)| {
                *g != f
                    && has_err(function)
                    && function
                        .blocks
                        .first()
                        .is_some_and(|block| block.label.as_str() == "entry")
            })
            .map(|(g, _)| g);
        let prefix = format!("e{b}_{i}");
        let closure = FnName::from(callee);
        let (elsewhere, _) = closure_of(&closure, captured_count(module, callee), &prefix);
        host.zip(plain).map(|(host, plain)| WrongEnvironment {
            name: ValueId::from(prefix.as_str()),
            defines: vec![inserted(
                Some(prefix.as_str()),
                Op::FnRef {
                    callee: plain.name.clone(),
                },
            )],
            elsewhere: Some((host, elsewhere)),
        })
    });

    // A closure of another callee, built in the calling function: that
    // callee takes an environment, and the calling function has the `err`
    // block the `fn.closure` needs (V6).
    let other = module.functions.iter().find(|function| {
        function.name.as_str() != callee
            && function.name.as_str() != "module"
            && !function.blocks.is_empty()
            && function
                .params
                .first()
                .is_some_and(|param| param.ty == Type::Function)
    });
    let built = other.filter(|_| has_err(calling)).map(|other| {
        let (defines, name) = closure_of(
            &other.name,
            captured_count(module, other.name.as_str()),
            &format!("e{b}_{i}"),
        );
        WrongEnvironment {
            name,
            defines,
            elsewhere: None,
        }
    });

    let wrong = match (named, built) {
        (Some(named), Some(built)) => {
            if rng.chance(0.5) {
                named
            } else {
                built
            }
        }
        (Some(wrong), None) | (None, Some(wrong)) => wrong,
        (None, None) => return false,
    };
    // The closure of another function ends the entry block of its function.
    if let Some((g, instrs)) = wrong.elsewhere
        && let Some(entry) = module
            .functions
            .get_mut(g)
            .and_then(|function| function.blocks.first_mut())
    {
        entry.instrs.extend(instrs);
    }
    let Some(block) = module
        .functions
        .get_mut(f)
        .and_then(|function| function.blocks.get_mut(b))
    else {
        return false;
    };
    // The definitions precede the call, which follows them.
    let added = wrong.defines.len();
    for (n, instr) in wrong.defines.into_iter().enumerate() {
        block.instrs.insert(i + n, instr);
    }
    let Some(instr) = block.instrs.get_mut(i + added) else {
        return false;
    };
    let Op::Call { args, .. } = &mut instr.op else {
        return false;
    };
    let Some(first) = args.first_mut() else {
        return false;
    };
    *first = wrong.name;
    true
}

/// V13: a `dict.new` takes one value fewer than keys, or a collection form
/// receives a scalar in place of a box.
fn collection_form(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let takes_boxes = |op: &Op| {
        matches!(
            op,
            Op::ListNew { .. }
                | Op::TupleNew { .. }
                | Op::ListSet { .. }
                | Op::ListAppend { .. }
                | Op::ListMap { .. }
                | Op::ListFilter { .. }
                | Op::DictNew { .. }
                | Op::DictSet { .. }
                | Op::DictGet { .. }
                | Op::DictHas { .. }
        )
    };
    let Some((b, i)) = site(function, rng, takes_boxes) else {
        return false;
    };
    // The scalar that takes the place of a box: a constant defined just
    // before the form.
    let scalar = ValueId::from(format!("m{b}_{i}"));
    let swap_last = |values: &mut Vec<ValueId>| match values.last_mut() {
        Some(last) => {
            *last = scalar.clone();
            true
        }
        None => false,
    };
    let swapped = match &mut function.blocks[b].instrs[i].op {
        // A dict.new of equal lengths loses one value.
        Op::DictNew { keys, values }
            if keys.len() == values.len() && !values.is_empty() && rng.chance(0.5) =>
        {
            values.pop();
            true
        }
        Op::DictNew { keys, .. } if !keys.is_empty() => swap_last(keys),
        Op::ListNew { elements } | Op::TupleNew { elements } if !elements.is_empty() => {
            swap_last(elements)
        }
        Op::ListSet { value, .. } | Op::ListAppend { value, .. } | Op::DictSet { value, .. } => {
            *value = scalar.clone();
            true
        }
        Op::ListMap { callback, .. } | Op::ListFilter { callback, .. } => {
            *callback = scalar.clone();
            true
        }
        Op::DictGet { key, .. } | Op::DictHas { key, .. } => {
            *key = scalar.clone();
            true
        }
        _ => false,
    };
    // The constant is inserted for a swapped operand only: a popped value
    // needs none.
    let popped = matches!(&function.blocks[b].instrs[i].op, Op::DictNew { keys, values } if keys.len() != values.len());
    if swapped && !popped {
        function.blocks[b]
            .instrs
            .insert(i, inserted(Some(scalar.as_str()), Op::ConstInt(1)));
    }
    swapped
}

/// V12: a parameter of a function nothing reads becomes an owner.
fn explicit_parameter(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let used: Vec<String> = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instrs
                .iter()
                .flat_map(|instr| crate::model::operands(&instr.op))
                .chain(crate::model::term_operands(&block.term))
        })
        .map(|value| value.as_str().to_owned())
        .collect();
    let index = rng.below(function.params.len());
    let Some(param) = function.params.get_mut(index) else {
        return false;
    };
    if used.contains(&param.name.as_str().to_owned()) {
        return false;
    }
    param.ty = Type::Own {
        element: Box::new(Type::Int),
        align: 8,
    };
    true
}

/// V11: the written alignment of an allocation differs from the instruction.
fn allocation_alignment(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some((b, i)) = site(function, rng, |op| matches!(op, Op::MemBlockAlloc { .. })) else {
        return false;
    };
    let instr = &mut function.blocks[b].instrs[i];
    let Some(Type::Own { align, .. }) = &mut instr.ty else {
        return false;
    };
    *align *= 2;
    true
}

/// V6: the `err` block of a function that raises disappears, or a catch
/// target no longer starts with `err.take`.
fn error_block(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let catches: Vec<Label> = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instr| match &instr.op {
            Op::Call {
                catch: Some(target),
                ..
            } => Some(target.clone()),
            _ => None,
        })
        .collect();
    if !catches.is_empty() && rng.chance(0.5) {
        let target = catches[rng.below(catches.len())].clone();
        let Some(block) = function
            .blocks
            .iter_mut()
            .find(|block| block.label == target)
        else {
            return false;
        };
        block
            .instrs
            .insert(0, inserted(Some("early"), Op::ConstInt(1)));
        return true;
    }
    let Some(index) = function
        .blocks
        .iter()
        .position(|block| block.label.as_str() == "err")
    else {
        return false;
    };
    function.blocks.remove(index);
    true
}

/// V7: a `ret` returns a scalar of another type than the function.
fn returned_value(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    // A scalar result: the other scalar is refused, where a union might
    // hold the value returned.
    if matches!(function.result, Type::Dynamic | Type::None | Type::Union(_)) {
        return false;
    }
    let other = if function.result == Type::Str {
        Type::Int
    } else {
        Type::Str
    };
    let index = rng.below(function.blocks.len());
    let Some(block) = function.blocks.get_mut(index) else {
        return false;
    };
    if !matches!(block.term, Terminator::Ret { .. }) {
        return false;
    }
    let value = ValueId::from("returned");
    block.instrs.push(inserted(
        Some(value.as_str()),
        match other {
            Type::Int => Op::ConstInt(1),
            _ => Op::ConstStr(String::new()),
        },
    ));
    block.term = Terminator::Ret {
        value: Some(value),
        loc: SourceLoc::new(1, 1),
    };
    true
}

/// V5: an edge goes to the entry block.
fn edge_to_entry(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let index = rng.below(function.blocks.len());
    let Some(block) = function.blocks.get_mut(index) else {
        return false;
    };
    match &mut block.term {
        Terminator::Jump { target, .. } => *target = Label::from("entry"),
        Terminator::Br { then_edge, .. } => then_edge.target = Label::from("entry"),
        _ => return false,
    }
    true
}

/// R1: a constant writes the result type of another row.
fn written_result_type(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some((b, i)) = site(function, rng, |op| matches!(op, Op::ConstInt(_))) else {
        return false;
    };
    function.blocks[b].instrs[i].ty = Some(Type::Float);
    true
}

/// R2: a parameter has a union that repeats a member.
fn repeated_member(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let index = rng.below(function.params.len());
    let Some(param) = function.params.get_mut(index) else {
        return false;
    };
    param.ty = Type::Union(vec![Type::Int, Type::Int]);
    true
}

/// R4: a function declares one of its slots twice.
fn duplicated_slot(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some(slot) = function.slots.first().cloned() else {
        return false;
    };
    function.slots.push(slot);
    let _ = rng;
    true
}

/// V9: a `load.global` names a slot nothing declares.
fn undeclared_slot(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some((b, i)) = site(function, rng, |op| matches!(op, Op::LoadGlobal { .. })) else {
        return false;
    };
    if let Op::LoadGlobal { slot } = &mut function.blocks[b].instrs[i].op {
        *slot = SlotId::from("nowhere");
    }
    true
}

/// V10: an `ipow` of result `int` takes a negative constant exponent.
fn negative_exponent(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    // V10 reads an ipow of result int alone.
    let Some((b, i)) = site(function, rng, |op| {
        matches!(
            op,
            Op::Binary {
                op: BinaryOp::IPow,
                ..
            }
        )
    }) else {
        return false;
    };
    if function.blocks[b].instrs[i].ty.as_ref() != Some(&Type::Int) {
        return false;
    }
    let Op::Binary { rhs, .. } = &function.blocks[b].instrs[i].op else {
        return false;
    };
    let Some((db, di)) = definition(function, rhs) else {
        return false;
    };
    if let Op::ConstInt(n) = &mut function.blocks[db].instrs[di].op {
        *n = -1;
        return true;
    }
    false
}

/// V2: a `call` passes one argument fewer than its callee takes.
fn argument_count(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some((b, i)) = site(function, rng, |op| matches!(op, Op::Call { .. })) else {
        return false;
    };
    if let Op::Call { args, .. } = &mut function.blocks[b].instrs[i].op
        && !args.is_empty()
    {
        args.pop();
        return true;
    }
    false
}

/// V4: two blocks of a function share a label.
fn duplicated_label(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    if function.blocks.len() < 2 {
        return false;
    }
    // Two distinct blocks: the first takes the label of the second.
    let first = rng.below(function.blocks.len());
    let second = (first + 1 + rng.below(function.blocks.len() - 1)) % function.blocks.len();
    let other = function.blocks[second].label.clone();
    let Some(block) = function.blocks.get_mut(first) else {
        return false;
    };
    if block.label == other {
        return false;
    }
    block.label = other;
    true
}

/// R6: the first block of a function is not `entry`.
fn renamed_entry(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some(entry) = function.blocks.first_mut() else {
        return false;
    };
    entry.label = Label::from("start");
    let _ = rng;
    true
}

/// V17: a `fn.ref` names a declaration of the module, or a declaration and
/// everything that names it take a name of another shape than a symbol of
/// the ABI.
fn declaration_form(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(declaration) = module
        .functions
        .iter()
        .find(|function| function.blocks.is_empty())
        .map(|function| function.name.clone())
    else {
        return false;
    };
    if rng.chance(0.5) {
        // The fn.ref stands last of the instructions of a random block that
        // is not `err` (which holds `ret_err` alone, V6) in a function that
        // has blocks.
        let callers: Vec<usize> = module
            .functions
            .iter()
            .enumerate()
            .filter(|(_, function)| !function.blocks.is_empty())
            .map(|(index, _)| index)
            .collect();
        let Some(&caller) = callers.get(rng.below(callers.len())) else {
            return false;
        };
        let function = &mut module.functions[caller];
        let blocks: Vec<usize> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| block.label.as_str() != "err")
            .map(|(index, _)| index)
            .collect();
        let Some(&b) = blocks.get(rng.below(blocks.len())) else {
            return false;
        };
        let block = &mut function.blocks[b];
        block.instrs.push(inserted(
            Some(&format!("d{b}")),
            Op::FnRef {
                callee: declaration,
            },
        ));
        return true;
    }
    // A name no mangling writes; the calls of the declaration follow it, so
    // that the name alone is refused.
    let plain = FnName::from("declared");
    for function in &mut module.functions {
        if function.name == declaration {
            function.name = plain.clone();
        }
        for instr in function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instrs)
        {
            if let Op::Call { callee, .. } | Op::FnRef { callee } | Op::FnClosure { callee, .. } =
                &mut instr.op
                && *callee == declaration
            {
                *callee = plain.clone();
            }
        }
    }
    for target in module
        .classes
        .iter_mut()
        .flat_map(|class| &mut class.methods)
        .map(|(_, target)| target)
    {
        if *target == declaration {
            *target = plain.clone();
        }
    }
    true
}

/// R3: an instruction has a location below 1.
fn zero_location(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let Some((b, i)) = site(function, rng, |_| true) else {
        return false;
    };
    function.blocks[b].instrs[i].loc = SourceLoc::new(0, 0);
    true
}

/// R5: the condition of a `br` is an `int`.
fn integer_condition(module: &mut azro_ir::Module, rng: &mut Rng) -> bool {
    let Some(function) = function(module, rng) else {
        return false;
    };
    let index = rng.below(function.blocks.len());
    let Some(block) = function.blocks.get_mut(index) else {
        return false;
    };
    if !matches!(block.term, Terminator::Br { .. }) {
        return false;
    }
    let cond = ValueId::from("cond");
    block
        .instrs
        .push(inserted(Some(cond.as_str()), Op::ConstInt(1)));
    if let Terminator::Br { cond: target, .. } = &mut block.term {
        *target = cond;
    }
    true
}

/// The mutations, by the rule each breaks.
const MUTATIONS: &[Mutation] = &[
    ("V14", other_managed_kind),
    ("V16", class_form),
    ("V16", method_names_the_body),
    ("V15", closure_form),
    ("V15", closure_call),
    ("V13", collection_form),
    ("V12", explicit_parameter),
    ("V11", allocation_alignment),
    ("V6", error_block),
    ("V7", returned_value),
    ("V5", edge_to_entry),
    ("R1", written_result_type),
    ("R2", repeated_member),
    ("R4", duplicated_slot),
    ("V9", undeclared_slot),
    ("V10", negative_exponent),
    ("V2", argument_count),
    ("V4", duplicated_label),
    ("R6", renamed_entry),
    ("R3", zero_location),
    ("R5", integer_condition),
    ("V17", declaration_form),
];

/// Applies one mutation that fits `module`, when one does: `Some` with the
/// rule it breaks, `None` when none of them applies.
pub fn mutate(module: &mut azro_ir::Module, rng: &mut Rng) -> Option<&'static str> {
    for _ in 0..MUTATIONS.len() {
        let (rule, mutation) = MUTATIONS[rng.below(MUTATIONS.len())];
        if mutation(module, rng) {
            return Some(rule);
        }
    }
    None
}
