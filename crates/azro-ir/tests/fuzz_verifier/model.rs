//! The model of a well-formed Typed IR module: an independent restatement, in
//! this test binary, of the invariants the verifier claims (`azro_ir::verify`):
//! V1, V2 and V4 to V7, V9 to V17, and R1 to R6.
//!
//! Two readers share it. The fuzz target uses it as the oracle: a module the
//! verifier accepts and the model refuses is a defect of the verifier. The
//! generator uses its tables (the result type of a row, the raising rows, the
//! kind of a box) to build modules that follow the rules.
//!
//! The model is written from the rules and not from the verifier: every table
//! is restated here and nothing of `azro_ir::verify` is called, so that a
//! table copied wrong in one of the two shows as a disagreement. A module is
//! checked function by function and the first violation is returned.
//!
//! The two limits of the model: the `dynamic` operand of a comparison of
//! strings, or the `dynamic` argument of a parameter `str`, is refused only
//! when its definition is of a kind that is never a string box (the fixpoint
//! of `azro_ir::strings` is not restated); and V3 and V8 hold for every value
//! of the structures, so neither is checked.

mod function;
mod structure;
mod tables;

use function::FunctionModel;
pub use tables::*;

use std::collections::{HashMap, HashSet};

use azro_ir::{Function, Module, Op, SourceLoc, Terminator, Type};

/// A violation of one invariant of the model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    /// The identifier of the invariant: `V1` to `V17` or `R1` to `R6`.
    pub rule: &'static str,
    /// Where: `@function/block/index`, as the verifier writes it.
    pub position: String,
    /// What is wrong.
    pub message: String,
}

impl std::fmt::Display for Violation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "model refuses ({} at {}): {}",
            self.rule, self.position, self.message
        )
    }
}

pub(super) type Checked = Result<(), Violation>;

pub(super) fn violate(rule: &'static str, position: String, message: String) -> Violation {
    Violation {
        rule,
        position,
        message,
    }
}

/// Checks the whole module: `Ok` when no invariant of the model is violated.
pub fn check(module: &Module) -> Checked {
    unique_names(module)?;
    block_structure(module)?;
    locations(module)?;
    unions(module)?;
    slot_declarations(module)?;
    class_table(module)?;
    closure_table(module)?;
    for function in &module.functions {
        let model = FunctionModel::build(function);
        model.definition_before_use()?;
        model.operand_types(module)?;
        model.control_flow()?;
        model.error_block()?;
        model.return_and_entry()?;
        model.slots(module)?;
        model.power()?;
        model.result_types()?;
        model.operand_kinds()?;
        model.explicit_forms()?;
        model.explicit_values()?;
        model.collection_forms()?;
        model.managed_kinds()?;
        model.instance_forms(module)?;
    }
    declarations(module)?;
    Ok(())
}

// ---- The module-wide rules ------------------------------------------------

/// V4: a slot, a function, a label or a value is declared once.
fn unique_names(module: &Module) -> Checked {
    let mut slots: HashSet<&str> = HashSet::new();
    for slot in &module.slots {
        if !slots.insert(slot.name.as_str()) {
            return Err(violate(
                "V4",
                format!("@{}", slot.name),
                format!("slot {} is declared twice in the module", slot.name),
            ));
        }
    }
    let mut functions: HashSet<&str> = HashSet::new();
    for function in &module.functions {
        if !functions.insert(function.name.as_str()) {
            return Err(violate(
                "V4",
                format!("@{}", function.name),
                format!("function {} is declared twice in the module", function.name),
            ));
        }
        let mut labels: HashSet<&str> = HashSet::new();
        let mut values: HashSet<&str> = HashSet::new();
        for param in &function.params {
            if !values.insert(param.name.as_str()) {
                return Err(violate(
                    "V4",
                    format!("@{}", function.name),
                    format!("value {} is defined twice in {}", param.name, function.name),
                ));
            }
        }
        for block in &function.blocks {
            if !labels.insert(block.label.as_str()) {
                return Err(violate(
                    "V4",
                    format!("@{}/{}", function.name, block.label),
                    format!("block label {} is declared twice", block.label),
                ));
            }
            for param in &block.params {
                if !values.insert(param.name.as_str()) {
                    return Err(violate(
                        "V4",
                        format!("@{}/{}", function.name, block.label),
                        format!("value {} is defined twice in {}", param.name, function.name),
                    ));
                }
            }
            for instr in &block.instrs {
                if let Some(result) = &instr.result
                    && !values.insert(result.as_str())
                {
                    return Err(violate(
                        "V4",
                        format!("@{}/{}", function.name, block.label),
                        format!("value {result} is defined twice in {}", function.name),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Whether a function has a raising instruction or a `raise` terminator.
pub(super) fn raises_anywhere(function: &Function) -> bool {
    function
        .blocks
        .iter()
        .any(|block| block.instrs.iter().any(|instr| raises(&instr.op)) || is_raise(&block.term))
}

/// R6: the first block is `entry`, a label is not empty, the `err` block is
/// bare and a function that has one raises, and the module body returns
/// `none`. A function without blocks is a declaration (V17), which these
/// rules do not concern: they read blocks.
fn block_structure(module: &Module) -> Checked {
    for function in &module.functions {
        let at = format!("@{}", function.name);
        if function.name.as_str() == "module" && function.result != Type::None {
            return Err(violate(
                "R6",
                at,
                "the module body has a result type other than none".to_owned(),
            ));
        }
        let Some(entry) = function.blocks.first() else {
            continue;
        };
        if entry.label.as_str() != "entry" {
            return Err(violate(
                "R6",
                at,
                format!("the first block of {} is not entry", function.name),
            ));
        }
        for block in &function.blocks {
            if block.label.as_str().is_empty() {
                return Err(violate(
                    "R6",
                    at.clone(),
                    format!("a block of {} has an empty label", function.name),
                ));
            }
        }
        if let Some(err) = function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == "err")
        {
            let bare =
                err.params.is_empty() && err.instrs.is_empty() && err.term == Terminator::RetErr;
            if !bare {
                return Err(violate(
                    "R6",
                    format!("@{}/err", function.name),
                    format!(
                        "the err block of {} is not empty and ended by ret_err",
                        function.name
                    ),
                ));
            }
            if !raises_anywhere(function) {
                return Err(violate(
                    "R6",
                    format!("@{}/err", function.name),
                    format!("{} has an err block and nothing raises", function.name),
                ));
            }
        }
    }
    Ok(())
}

/// R3 for one source location: its line and its column are at least 1.
fn check_location(loc: &SourceLoc, position: String) -> Checked {
    if loc.line == 0 || loc.column == 0 {
        return Err(violate(
            "R3",
            position,
            format!("the location {loc} is not 1-based"),
        ));
    }
    Ok(())
}

/// R3: every source location of the module is 1-based.
fn locations(module: &Module) -> Checked {
    for function in &module.functions {
        if let Some(loc) = &function.loc {
            check_location(loc, format!("@{}", function.name))?;
        }
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                check_location(
                    &instr.loc,
                    format!("@{}/{}/{}", function.name, block.label, index),
                )?;
            }
            let position = format!("@{}/{}", function.name, block.label);
            match &block.term {
                Terminator::Jump { loc, .. }
                | Terminator::Br { loc, .. }
                | Terminator::Ret { loc, .. }
                | Terminator::Raise { loc, .. }
                | Terminator::RaiseType { loc, .. }
                | Terminator::RaiseUndefined { loc, .. }
                | Terminator::RaiseErr { loc, .. }
                | Terminator::RaiseValue { loc, .. } => check_location(loc, position)?,
                Terminator::RetErr => {}
            }
        }
    }
    Ok(())
}

/// R2 for one written type: a union has one to four members in the order of
/// T1, and never `dynamic`, a union or an explicit type as a member.
fn check_union(ty: &Type, position: &str) -> Checked {
    let Type::Union(members) = ty else {
        return Ok(());
    };
    let fail = |message: String| violate("R2", position.to_owned(), message);
    if members.is_empty() || members.len() > 4 {
        return Err(fail(format!("{ty} has a number of members outside 1 to 4")));
    }
    for member in members {
        if matches!(
            member,
            Type::Dynamic | Type::Union(_) | Type::Own { .. } | Type::Ref { .. }
        ) {
            return Err(fail(format!("{ty} has {member} as a member")));
        }
    }
    for pair in members.windows(2) {
        if rank(&pair[0]) >= rank(&pair[1]) {
            return Err(fail(format!(
                "{ty} is not in the order of T1 or repeats a member"
            )));
        }
    }
    Ok(())
}

/// R2: every type written in the module is a union the analysis builds.
fn unions(module: &Module) -> Checked {
    for function in &module.functions {
        for param in &function.params {
            check_union(&param.ty, &format!("@{}", function.name))?;
        }
        check_union(&function.result, &format!("@{}", function.name))?;
        for block in &function.blocks {
            for param in &block.params {
                check_union(&param.ty, &format!("@{}/{}", function.name, block.label))?;
            }
            for instr in &block.instrs {
                if let Some(ty) = &instr.ty {
                    check_union(ty, &format!("@{}/{}", function.name, block.label))?;
                }
            }
        }
    }
    Ok(())
}

/// R4: a function-local slot is declared once in its function, in one
/// function alone, and never at the module level.
fn slot_declarations(module: &Module) -> Checked {
    let module_slots: HashSet<&str> = module.slots.iter().map(|slot| slot.name.as_str()).collect();
    let mut local_slots: HashSet<&str> = HashSet::new();
    for function in &module.functions {
        let mut function_slots: HashSet<&str> = HashSet::new();
        for slot in &function.slots {
            let name = slot.name.as_str();
            let seen = !function_slots.insert(name);
            let elsewhere = !local_slots.insert(name);
            let message = if seen {
                Some(format!(
                    "slot {name} is declared twice in {}",
                    function.name
                ))
            } else if elsewhere {
                Some(format!(
                    "slot {name} is declared in another function of the module"
                ))
            } else if module_slots.contains(name) {
                Some(format!(
                    "slot {name} is declared in {} and at the module level",
                    function.name
                ))
            } else {
                None
            };
            if let Some(message) = message {
                return Err(violate("R4", format!("@{name}"), message));
            }
        }
    }
    Ok(())
}

/// V16 (a) to (c): the classes of the module, their bases, their fields and
/// their methods.
fn class_table(module: &Module) -> Checked {
    for (index, class) in module.classes.iter().enumerate() {
        let at = format!("@{}", class.name.as_str());
        if module.classes[..index]
            .iter()
            .any(|other| other.name == class.name)
        {
            return Err(violate(
                "V16",
                at,
                format!("the class {} is declared twice", class.name),
            ));
        }
        if let Some(base) = &class.base {
            if *base == class.name {
                return Err(violate(
                    "V16",
                    at,
                    format!("the class {} is its own base", class.name),
                ));
            }
            if !module.classes[..index]
                .iter()
                .any(|other| other.name == *base)
            {
                return Err(violate(
                    "V16",
                    at,
                    format!(
                        "the base {base} of {} is not declared before it",
                        class.name
                    ),
                ));
            }
        }
        for (n, field) in class.fields.iter().enumerate() {
            if class.fields[..n].contains(field) {
                return Err(violate(
                    "V16",
                    at.clone(),
                    format!("the field {field} is declared twice in {}", class.name),
                ));
            }
        }
        for (n, (method, function)) in class.methods.iter().enumerate() {
            if class.methods[..n].iter().any(|(other, _)| other == method) {
                return Err(violate(
                    "V16",
                    at.clone(),
                    format!("the method {method} is declared twice in {}", class.name),
                ));
            }
            let Some(target) = module.functions.iter().find(|f| f.name == *function) else {
                return Err(violate(
                    "V16",
                    at.clone(),
                    format!(
                        "the method {method} names {function}, which is not a function of the module"
                    ),
                ));
            };
            if function.as_str() == "module" {
                return Err(violate(
                    "V16",
                    at,
                    format!("the method {method} names the module body"),
                ));
            }
            let Some(instance) = target.params.first() else {
                return Err(violate(
                    "V16",
                    at,
                    format!(
                        "the method {method} names {function}, which has no parameter for its instance"
                    ),
                ));
            };
            if instance.ty != Type::Dynamic {
                return Err(violate(
                    "V16",
                    at,
                    format!(
                        "the method {method} names {function}, whose first parameter is not dynamic"
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// V15: every `fn.closure` of one function captures the same number of
/// values, and names a function of the module whose first parameter is its
/// environment; `fn.ref` names no such function; `closure.get` stands in one
/// and reads its environment below the count; a `call` of one takes, as its
/// first argument, a closure of that callee built in the calling function.
fn closure_table(module: &Module) -> Checked {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    // The callee of every closure, by the function that builds it and by the
    // name of its result: the value names restart in each function, so a
    // closure one function builds is not a value of another.
    let mut closures: HashMap<(&str, &str), &str> = HashMap::new();
    for function in &module.functions {
        for instr in function.blocks.iter().flat_map(|block| &block.instrs) {
            let Op::FnClosure { callee, captured } = &instr.op else {
                continue;
            };
            if let Some(&known) = counts.get(callee.as_str())
                && known != captured.len()
            {
                return Err(violate(
                    "V15",
                    format!("@{}", function.name),
                    format!("two fn.closure of {callee} capture different numbers of values"),
                ));
            }
            counts.insert(callee.as_str(), captured.len());
            if let Some(result) = &instr.result {
                closures.insert((function.name.as_str(), result.as_str()), callee.as_str());
            }
        }
    }
    for function in &module.functions {
        let model = FunctionModel::build(function);
        for block in &function.blocks {
            for instr in &block.instrs {
                let position = format!("@{}/{}", function.name, block.label);
                match &instr.op {
                    Op::FnClosure { callee, captured } => {
                        let Some(target) = module.functions.iter().find(|f| f.name == *callee)
                        else {
                            return Err(violate(
                                "V15",
                                position,
                                format!(
                                    "fn.closure names {callee}, which is not a function of the module"
                                ),
                            ));
                        };
                        if callee.as_str() == "module" {
                            return Err(violate(
                                "V15",
                                position,
                                "fn.closure names the module body".to_owned(),
                            ));
                        }
                        if target
                            .params
                            .first()
                            .is_none_or(|env| env.ty != Type::Function)
                        {
                            return Err(violate(
                                "V15",
                                position,
                                format!(
                                    "fn.closure names {callee}, whose first parameter is not an environment"
                                ),
                            ));
                        }
                        for value in captured {
                            if let Some(actual) = model.type_of(value)
                                && !is_box(actual)
                            {
                                return Err(violate(
                                    "V15",
                                    position.clone(),
                                    format!(
                                        "fn.closure captures {value} of type {actual}, which is not a box"
                                    ),
                                ));
                            }
                        }
                    }
                    Op::FnRef { callee } if counts.contains_key(callee.as_str()) => {
                        return Err(violate(
                            "V15",
                            position,
                            format!(
                                "fn.ref names {callee}, a function reached through an environment"
                            ),
                        ));
                    }
                    // A call of a function a `fn.closure` names is called
                    // with the closure that names it alone, built in the
                    // calling function: the closure of another callee is a
                    // foreign environment, and a value no `fn.closure` of the
                    // calling function builds is no environment, whatever a
                    // function of the module builds under that name.
                    Op::Call { callee, args, .. } if counts.contains_key(callee.as_str()) => {
                        let given = args
                            .first()
                            .map(ToString::to_string)
                            .unwrap_or_else(|| "nothing".to_owned());
                        let built = args
                            .first()
                            .and_then(|first| {
                                closures.get(&(function.name.as_str(), first.as_str()))
                            })
                            .copied();
                        let message = match built {
                            Some(environment) if environment == callee.as_str() => None,
                            Some(foreign) => Some(format!(
                                "call of {callee} takes {given}, the closure of @{foreign}"
                            )),
                            None => Some(format!(
                                "call of {callee} takes {given}, which no fn.closure of {} builds",
                                function.name
                            )),
                        };
                        if let Some(message) = message {
                            return Err(violate("V15", position, message));
                        }
                    }
                    Op::ClosureGet { env, index } => {
                        let Some(&count) = counts.get(function.name.as_str()) else {
                            return Err(violate(
                                "V15",
                                position,
                                format!(
                                    "closure.get stands in {}, which no fn.closure names",
                                    function.name
                                ),
                            ));
                        };
                        if function
                            .params
                            .first()
                            .is_none_or(|param| param.name != *env)
                        {
                            return Err(violate(
                                "V15",
                                position,
                                format!(
                                    "closure.get reads {env}, which is not the first parameter of {}",
                                    function.name
                                ),
                            ));
                        }
                        if *index as usize >= count {
                            return Err(violate(
                                "V15",
                                position,
                                format!(
                                    "closure.get reads the captured value {index} of an environment of {count}"
                                ),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

/// V17: a function without blocks is a declaration. It is never the module
/// body, it carries no slot, and its name is a symbol the mangling of the ABI
/// gives ([`is_mangled_symbol`]); a `fn.ref`, a `fn.closure` or a method of a
/// class names none.
fn declarations(module: &Module) -> Checked {
    let is_declaration = |name: &str| {
        module
            .functions
            .iter()
            .any(|function| function.name.as_str() == name && function.blocks.is_empty())
    };
    for function in &module.functions {
        if !function.blocks.is_empty() {
            continue;
        }
        let at = format!("@{}", function.name);
        if function.name.as_str() == "module" {
            return Err(violate(
                "V17",
                at,
                format!("the declaration {} is the module body", function.name),
            ));
        }
        if !function.slots.is_empty() {
            return Err(violate(
                "V17",
                at,
                format!("the declaration {} carries a slot", function.name),
            ));
        }
        if !is_mangled_symbol(function.name.as_str()) {
            return Err(violate(
                "V17",
                at,
                format!(
                    "the name of the declaration {} is not a symbol of the ABI",
                    function.name
                ),
            ));
        }
    }
    for function in &module.functions {
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = format!("@{}/{}/{}", function.name, block.label, index);
                let message = match &instr.op {
                    Op::FnRef { callee } if is_declaration(callee.as_str()) => {
                        Some(format!("fn.ref names the declaration {callee}"))
                    }
                    Op::FnClosure { callee, .. } if is_declaration(callee.as_str()) => {
                        Some(format!("fn.closure names the declaration {callee}"))
                    }
                    _ => None,
                };
                if let Some(message) = message {
                    return Err(violate("V17", position, message));
                }
            }
        }
    }
    for class in &module.classes {
        for (method, callee) in &class.methods {
            if is_declaration(callee.as_str()) {
                return Err(violate(
                    "V17",
                    format!("@{}", class.name.as_str()),
                    format!(
                        "the method {method} of the class {} names the declaration {callee}",
                        class.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Whether `name` is a symbol the mangling of the ABI gives a function:
/// `azro_fn_`, the byte length of the name of the unit, `_`, that name, `_`,
/// the byte length of the name of the function, `_`, that name. Each name is
/// written as the mangling escapes it ([`is_escaped`]) and each length is in
/// decimal, without a leading zero.
fn is_mangled_symbol(name: &str) -> bool {
    let Some(rest) = name.as_bytes().strip_prefix(b"azro_fn_") else {
        return false;
    };
    let Some((rest, unit)) = escaped_part(rest) else {
        return false;
    };
    let Some(rest) = rest.strip_prefix(b"_") else {
        return false;
    };
    let Some((rest, function)) = escaped_part(rest) else {
        return false;
    };
    rest.is_empty() && is_escaped(unit) && is_escaped(function)
}

/// The name at the start of `bytes`, as its length announces it, and what
/// follows: the digits of the length, `_`, that many bytes; `None` when
/// `bytes` does not start that way or when the length runs past its end.
fn escaped_part(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let digits = bytes
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count();
    let length = std::str::from_utf8(&bytes[..digits])
        .ok()?
        .parse::<usize>()
        .ok()?;
    if digits > 1 && bytes[0] == b'0' {
        return None;
    }
    let rest = bytes[digits..].strip_prefix(b"_")?;
    let part = rest.get(..length)?;
    Some((&rest[length..], part))
}

/// Whether `bytes` is a name as the mangling escapes it: an ASCII letter or a
/// digit as it is, and any other byte as `_`, two lowercase hex digits and `_`.
fn is_escaped(bytes: &[u8]) -> bool {
    let lower_hex = |byte: u8| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte);
    let mut rest = bytes;
    while let Some(&first) = rest.first() {
        if first.is_ascii_alphanumeric() {
            rest = &rest[1..];
        } else if let Some(group) = rest.get(..4)
            && group[0] == b'_'
            && group[3] == b'_'
            && lower_hex(group[1])
            && lower_hex(group[2])
        {
            rest = &rest[4..];
        } else {
            return false;
        }
    }
    true
}
