//! The string analysis of a function of the Typed IR: which of its values
//! are string boxes, which may carry a handle, which of its blocks exit
//! the function, and which of its values of type `str` may be a built
//! string.
//!
//! A *string box* is a `dynamic` value whose box is `AZVK_STR_STATIC` or
//! `AZVK_STR` (`docs/architecture/RUNTIME_ABI.md`, 3.3): the box of a `str`
//! value, or the result of a concatenation. The Typed IR has no concatenation
//! row: `+` on two strings is `dyn.binop Add` on two boxes (`TYPED_IR.md`,
//! 4.11), which the lowering builds as the concatenation R18 when this
//! analysis knows both operands to be string boxes.
//!
//! The analysis reads the function alone for the rules 1 to 5 and 7, and
//! needs nothing else: no LLVM and no side table of the translation. Two
//! callers share it. The verifier, whose row of the six comparisons of
//! strings `seq` to `sge` admits a `dynamic` operand only when the analysis
//! proves it a string box (`verify::operand_types`): the one exception of
//! the type model to a typed operation that consumes a `dynamic` value is a
//! proved fact of the function, not an assertion of the producer. And the
//! lowering (`azro_codegen::abi::string_plan`), which follows the same plan.
//!
//! # The rules
//!
//! [`string_plan`] computes the greatest fixpoint of five rules over the
//! blocks of the function:
//!
//! 1. The `box` of a value of type `str` is a string box, static
//!    (`AZVK_STR_STATIC`).
//! 2. The result of a `dyn.binop Add` whose two operands are string boxes is a
//!    concatenation (R18): a string box, managed (`AZVK_STR`), that carries a
//!    handle.
//! 3. A block parameter is a string box when at least one edge enters its
//!    block and *every* edge into its block passes it a string box: a value
//!    the rules prove one, or a value of type `str`, which the lowering boxes
//!    as `AZVK_STR_STATIC` where the edge passes it (4.3). One edge passing a
//!    value that is not a string box makes the parameter unknown: the analysis
//!    then proves nothing about it, whatever the other edges pass. An edge
//!    passes a string box besides when the edge is the then-edge of a `br`
//!    whose condition tests the passed value for a string kind: the operand
//!    of a `kind.test` for `AZVK_STR_STATIC` or `AZVK_STR`, alone or under a
//!    `bor` of two such tests of that operand. This is the dynamic
//!    concatenation (AZ-0343; the plan of the dynamic values): the
//!    translation tests the box the analysis does not prove and reaches the
//!    concatenation through that edge alone, so on the edge the box is a
//!    string box and the result of rule 2 is a concatenation that may carry a
//!    handle (D4); the box itself is proved nothing, since the other edge
//!    passes it to the error arm.
//! 4. Every block whose terminator exits the function (`ret`, `ret_err` or
//!    `raise`) is an exit.
//! 5. The result of a `list.new` or of a `list.get` is a list or the element
//!    of one read through its handle (AZ-0099, slice 4b): it may carry a
//!    handle, and is never a string box. So may the result of a `dict.new`
//!    and of a `dict.get` (slice 4d), of `fn.closure` and of `closure.get`
//!    (AZ-0066, slice 2), and of `class.new`, `instance.new`, `instance.get`
//!    and `instance.call` (AZ-0158): a class object, an instance, a field
//!    that carries a reference and the result of a method.
//!
//! Rule 3 is applied optimistically, since a loop header receives its own
//! parameter back through its back edge: every parameter of a block at least
//! one edge reaches is a string box at first, the rules run to a fixpoint
//! under that assumption, and a parameter an edge then contradicts (an edge
//! passes it a value the fixpoint does not prove a string box) is withdrawn,
//! until no edge contradicts any parameter. A loop header whose body
//! concatenates its own parameter is thus proven (the body's result is a
//! string box whenever the header's is, and the entry edge passes one), while
//! a parameter with a mixed edge is withdrawn in the first round. The
//! parameter of a block no edge reaches is never assumed: no edge contradicts
//! it, and nothing proves it either.
//!
//! # The contract of a built string across a function boundary (AZ-0140)
//!
//! A built string crosses a function boundary as the rule of the handle says:
//! the callee releases nothing for an argument it receives, the caller owns
//! the handle and releases it on each of its exits; a returned box takes the
//! release of its handle over to the caller. Two rules read what crosses:
//!
//! 6. The result of a call of a function whose result is a string box on
//!    every exit that returns one ([`StringPlan::result_is_string`]) is a
//!    string box that may carry a handle. The fact is about the callee, so
//!    the rule needs the module: [`ModuleStrings`] computes it for every
//!    function at once, from the greatest fixpoint (a function is assumed to
//!    return a string box on every exit until one of its exits is proven to
//!    return another value, which a recursive callee needs). A function
//!    without blocks is a declaration (V17): its body is in another unit and
//!    no exit of its own is here, so it returns a string box on no exit,
//!    whatever its declared result, and a call of it proves no string box
//!    (AZ-0309). The analysis of a function alone ([`string_plan`]) knows no
//!    callee and proves no call result.
//! 7. A value of type `str` is a static string box (`AZVK_STR_STATIC`) unless
//!    it may be a built string ([`StringPlan::built`]): a parameter of the
//!    function of type `str`, whose caller may pass a built string to; a
//!    block parameter of type `str` an edge passes one of those; the result
//!    of a call of a function whose result of type `str` may be a built
//!    string ([`StringPlan::result_may_be_built`], also a fact of the
//!    module; a declaration whose result is `str` is such a function, since
//!    its body is in another unit and may build the string); the result of
//!    an `unbox` to `str`. The lowering reads the bytes of a static string
//!    itself and never those of a built one (M7): a comparison with an
//!    operand that may be built goes through R22.
//! 8. The text a `catch` takes (`err.take`, AZ-0338, the decision (B-47))
//!    is a string box that carries a handle, on every edge of the `catch`
//!    block: the box `AZVK_STR` the service R42 builds. It is one as the text
//!    of a value (`value.text`), the name of a kind, the index, the slice,
//!    the repetition and the `upper` of a string are, and as the string of a
//!    code point (`int.chr`) and the hexadecimal of an `int` (`int.hex`) are
//!    (AZ-0350, the decision (B-60)): each is a box `AZVK_STR` a service of
//!    the runtime builds. The concatenation and the interpolation with one
//!    follow, and the release of its handle follows the rule of any built
//!    value of the function.
//! 9. The `load.global` of a string slot of the module is a string box that
//!    may be a built string and carries no handle for the reading function:
//!    the handle of a built string held in a module-level slot belongs to the
//!    module, and a function that reads it releases nothing. A module-level
//!    slot is a string slot when at least one `store.box` of the module names
//!    it and every store into it stores a value the plan of its function
//!    proves a string box. The fact is about the module, like rules 6 and 7:
//!    [`ModuleStrings`] computes it from the greatest fixpoint (every slot a
//!    store names is assumed a string slot, and a slot a store fills with a
//!    value its function does not prove a string box leaves the set, until
//!    the facts are stable). The analysis of a function alone proves no
//!    `load.global`, as it proves no call result. No typing of a slot is
//!    added to the Typed IR and no copy is made at a read: the box stored in
//!    the slot is read as it is.
//!
//! A `dynamic` argument passed to a parameter of type `str` is admitted by
//! the verifier and by the lowering only when the plan of the caller proves
//! it a string box on every edge (rules 1 to 3 and 6), since the callee reads
//! the parameter as a string box: the concatenation of the callee hands it
//! to R18 and its comparison to R22, which refuse a box of another kind.
//!
//! Nothing else is a string box. A parameter of the function of type
//! `dynamic` is one never: nothing in the function proves what a caller
//! passes. The result of a call of a function outside rule 6, an `unbox`, the
//! `load.global` of a slot that is no string slot of the module (rule 9) or the
//! box of a value of another type is one neither. The
//! verifier refuses such a value as a `dynamic` operand of the six
//! comparisons, the lowering builds no concatenation on it, and both refuse
//! it as a `dynamic` argument of a parameter of type `str`.
//!
//! A block parameter that receives a concatenation result, a new list or a
//! read element on one edge *may* carry a handle on that edge:
//! [`StringPlan::managed`] follows any edge, since the function keeps the
//! handle alive whatever edge is taken, while [`StringPlan::strings`] follows
//! every edge, since a service that receives the box must find a string on
//! every path.

use std::collections::{BTreeSet, HashMap};

use crate::{
    BinaryOp, Function, Instruction, Kind, Label, Module, Op, OperatorCode, Terminator, Type,
    ValueId,
};

/// What a function does with strings of the managed heap, as the verifier
/// and the lowering read it from the Typed IR alone.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct StringPlan<'a> {
    /// The values a concatenation defines: each registers a handle, and the
    /// function releases every one of them on each of its exits, except the
    /// one a `ret` returns with its box (the transfer to the caller).
    pub concatenations: BTreeSet<&'a str>,
    /// The values that may carry a handle: a concatenation result, a new list
    /// or a read element (`list.new`, `list.get`), the result of a call whose
    /// callee returns a string box (rule 6), or a block parameter one of them
    /// reaches through an edge. Such a value is registered in a slot of its
    /// function, which releases the handle on each of its exits.
    pub managed: BTreeSet<&'a str>,
    /// The values that are string boxes on every path, static
    /// (`AZVK_STR_STATIC`, the `box` of a `str`) or managed (`AZVK_STR`): the
    /// box of a `str`, the result of a concatenation, the result of a call of
    /// a function that returns a string box on every exit, and a parameter of
    /// a block at least one edge enters where every edge into its block passes
    /// it a string box or a `str` value (which the lowering boxes on that
    /// edge, rule 3); the `load.global` of a string slot of the module is
    /// one too, in the analysis of the module alone (rule 9). A block no edge
    /// reaches proves nothing about its
    /// parameters.
    pub strings: BTreeSet<&'a str>,
    /// The blocks whose terminator exits the function (`ret`, `ret_err` or
    /// `raise`): each releases every handle the function registered.
    pub exits: BTreeSet<&'a str>,
    /// The values of type `str` that may be a built string, a managed box
    /// `AZVK_STR` (rule 7), where a static string box would otherwise be
    /// assumed: a parameter of the function of type `str`, a block parameter
    /// of type `str` an edge passes one to, the result of a call whose callee
    /// may return one, the result of an `unbox` to `str`, and the
    /// `load.global` of a string slot of the module (rule 9). The lowering
    /// compares such an operand through R22 and never reads its box inline.
    pub built: BTreeSet<&'a str>,
    /// Whether the result of the function is a box and every exit that
    /// returns a value returns a string box (rule 6): the result of a call of
    /// the function is then a string box, for its callers. False for a
    /// function that returns nothing, a scalar, or another value on some
    /// exit, and for a declaration, which has no exit of its own.
    pub result_is_string: bool,
    /// Whether the result of the function is `str` and an exit returns a
    /// value that may be a built string (rule 7): the result of a call of the
    /// function may then be a managed box, for its callers. True for a
    /// declaration whose result is `str`, whose body is in another unit.
    pub result_may_be_built: bool,
}

impl StringPlan<'_> {
    /// Whether the analysis proves `value` a string box on every path: the
    /// fact the verifier asks of a `dynamic` operand of the six comparisons of
    /// strings and of a `dynamic` argument of a parameter of type `str`.
    #[must_use]
    pub fn is_string_box(&self, value: &ValueId) -> bool {
        self.strings.contains(value.as_str())
    }
}

/// What the callees of a function are known to return and what the module
/// stores, which the analysis of the function alone cannot know: the facts
/// of the module (rules 6, 7 and 9).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct Callees<'m> {
    /// The functions whose result is a string box on every exit that returns
    /// one.
    string_results: BTreeSet<&'m str>,
    /// The functions whose result of type `str` may be a built string; `None`
    /// when the callees are unknown, and the result of type `str` of any call
    /// may then be one.
    built_results: Option<BTreeSet<&'m str>>,
    /// The module-level slots every `store.box` of the module fills with a
    /// string box (rule 9); `None` when the module is unknown, and no
    /// `load.global` is a string box then.
    string_slots: Option<BTreeSet<&'m str>>,
}

impl Callees<'_> {
    /// Whether `slot` is a string slot of the module (rule 9): false when
    /// the module is unknown, since the analysis of a function alone proves
    /// no `load.global`, as it proves no call result.
    fn is_string_slot(&self, slot: &str) -> bool {
        self.string_slots
            .as_ref()
            .is_some_and(|slots| slots.contains(slot))
    }

    /// Whether a call of `callee` may return a built string where the result
    /// is of type `str`.
    fn returns_built(&self, callee: &str) -> bool {
        match &self.built_results {
            Some(functions) => functions.contains(callee),
            None => true,
        }
    }
}

/// The type a definition writes, as the verifier fixes it: the written
/// `-> T`, else the type of its row for the rows the plan reads.
fn definition_type(instruction: &Instruction) -> Option<Type> {
    instruction.ty.clone().or(match &instruction.op {
        Op::ConstStr(_) => Some(Type::Str),
        Op::DynBinop { .. } | Op::DynUnop { .. } => Some(Type::Dynamic),
        _ => None,
    })
}

/// The `store.box` of `function`: each module-level slot it names and the
/// operand it stores.
fn stores_of(function: &Function) -> Vec<(&str, &ValueId)> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instruction| match &instruction.op {
            Op::StoreBox { slot, operand } => Some((slot.as_str(), operand)),
            _ => None,
        })
        .collect()
}

/// Whether a terminator exits the function.
fn exits(term: &Terminator) -> bool {
    matches!(
        term,
        Terminator::Ret { .. } | Terminator::RetErr | Terminator::Raise { .. }
    )
}

/// The edges a terminator ends its block with: the target of each, the
/// arguments it passes and whether the edge is taken when the condition of
/// the block is true. An exit has none; `raise.type` and `raise.undefined`
/// reach the error block implicitly and pass nothing.
fn edges(term: &Terminator) -> Vec<(&Label, &[ValueId], bool)> {
    match term {
        Terminator::Jump { target, args, .. } => vec![(target, args.as_slice(), false)],
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![
            (&then_edge.target, then_edge.args.as_slice(), true),
            (&else_edge.target, else_edge.args.as_slice(), false),
        ],
        Terminator::Ret { .. }
        | Terminator::RetErr
        | Terminator::Raise { .. }
        | Terminator::RaiseType { .. }
        | Terminator::RaiseUndefined { .. }
        | Terminator::RaiseErr { .. }
        | Terminator::RaiseValue { .. } => Vec::new(),
    }
}

/// Whether `kind` is a kind of a string box, static or managed.
fn is_string_kind(kind: Kind) -> bool {
    matches!(kind, Kind::StrStatic | Kind::Str)
}

/// The value the condition `condition` of a `br` proves a string box on the
/// edge taken when it is true (rule 3, the dynamic concatenation): the operand
/// of a `kind.test` for a string kind, alone or under a `bor` of two such
/// tests of that operand; `None` for a condition that tests another value or
/// another kind. `defs` gives the operation that defines each value.
fn string_guard<'f>(defs: &HashMap<&'f str, &'f Op>, condition: &ValueId) -> Option<&'f ValueId> {
    match defs.get(condition.as_str())? {
        Op::KindTest { operand, kind } if is_string_kind(*kind) => Some(operand),
        Op::Binary {
            op: BinaryOp::BOr,
            lhs,
            rhs,
        } => {
            let left = string_guard(defs, lhs)?;
            let right = string_guard(defs, rhs)?;
            (left == right).then_some(left)
        }
        _ => None,
    }
}

/// The string plan of `function`: the greatest fixpoint of the rules over the
/// blocks of the function, knowing no callee (rule 6 proves no call result,
/// and rule 7 takes the result of type `str` of any call for a possible
/// built string). [`ModuleStrings`] gives the plan under the facts of the
/// module.
#[must_use]
pub fn string_plan(function: &Function) -> StringPlan<'_> {
    string_plan_of(function, &Callees::default())
}

/// The string plan of `function` under what is known of its callees.
fn string_plan_of<'a>(function: &'a Function, callees: &Callees<'a>) -> StringPlan<'a> {
    // The type of every value: a parameter of the function, a parameter of a
    // block, or the result of an instruction.
    let types: HashMap<&str, Type> = function
        .params
        .iter()
        .map(|param| (param.name.as_str(), param.ty.clone()))
        .chain(function.blocks.iter().flat_map(|block| {
            block
                .params
                .iter()
                .map(|param| (param.name.as_str(), param.ty.clone()))
                .chain(block.instrs.iter().filter_map(|instruction| {
                    instruction
                        .result
                        .as_ref()
                        .zip(definition_type(instruction))
                        .map(|(id, ty)| (id.as_str(), ty))
                }))
        }))
        .collect();
    let is_str = |value: &ValueId| types.get(value.as_str()) == Some(&Type::Str);
    // The index of each block by its label: the first of a duplicated label,
    // which V4 reports after the rules that read the types.
    let mut index: HashMap<&str, usize> = HashMap::new();
    for (b, block) in function.blocks.iter().enumerate() {
        index.entry(block.label.as_str()).or_insert(b);
    }
    // The operation that defines each value, for the guard of an edge.
    let defs: HashMap<&str, &Op> = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instruction| {
            instruction
                .result
                .as_ref()
                .map(|id| (id.as_str(), &instruction.op))
        })
        .collect();
    // The arguments of every edge into each block, in textual order, with the
    // value the edge proves a string box when it is taken (rule 3): the guard
    // of the `br` on its then-edge, nothing on any other edge.
    let mut incoming: Vec<Vec<(&[ValueId], Option<&ValueId>)>> =
        vec![Vec::new(); function.blocks.len()];
    for block in &function.blocks {
        let guard = match &block.term {
            Terminator::Br { cond, .. } => string_guard(&defs, cond),
            _ => None,
        };
        for (target, args, when_true) in edges(&block.term) {
            if let Some(&t) = index.get(target.as_str()) {
                incoming[t].push((args, if when_true { guard } else { None }));
            }
        }
    }
    // The parameters the plan may prove string boxes: every parameter of a
    // block an edge reaches, at first (rule 3, applied optimistically). A
    // block no edge reaches proves nothing about its parameters.
    let mut assumed: BTreeSet<&str> = function
        .blocks
        .iter()
        .enumerate()
        .filter(|(t, _)| !incoming[*t].is_empty())
        .flat_map(|(_, block)| block.params.iter().map(|param| param.name.as_str()))
        .collect();
    loop {
        // Rules 1, 2, 4, 5 and 6 under the assumption, to their fixpoint.
        let mut plan = StringPlan {
            strings: assumed.clone(),
            ..StringPlan::default()
        };
        let mut changed = true;
        while changed {
            changed = false;
            for block in &function.blocks {
                for instruction in &block.instrs {
                    let Some(id) = instruction.result.as_ref().map(ValueId::as_str) else {
                        continue;
                    };
                    match &instruction.op {
                        Op::Box { operand } if types.get(operand.as_str()) == Some(&Type::Str) => {
                            changed |= plan.strings.insert(id);
                        }
                        Op::DynBinop {
                            op: OperatorCode::Add,
                            lhs,
                            rhs,
                        } if plan.strings.contains(lhs.as_str())
                            && plan.strings.contains(rhs.as_str()) =>
                        {
                            changed |= plan.strings.insert(id);
                            changed |= plan.managed.insert(id);
                            changed |= plan.concatenations.insert(id);
                        }
                        // Rule 9: the `load.global` of a string slot of the
                        // module is a string box that may be a built string;
                        // the handle of a built string held in a module-level
                        // slot belongs to the module, and the function
                        // releases nothing for the value it reads.
                        Op::LoadGlobal { slot } if callees.is_string_slot(slot.as_str()) => {
                            changed |= plan.strings.insert(id);
                            changed |= plan.built.insert(id);
                        }
                        // Rule 8: the text of a value (AZ-0161), the name
                        // of a kind (AZ-0165), the index, the slice, the
                        // repetition (AZ-0164) and the `upper` of a string
                        // (AZ-0171) are string boxes that carry a handle;
                        // so is the text a `catch` takes (AZ-0338, the
                        // decision (B-47)): the box `AZVK_STR` the service
                        // R42 builds on every edge of the catch block; so are
                        // the string of a code point and the hexadecimal of
                        // an `int` (AZ-0350, the decision (B-60)): the boxes
                        // R64 and R65 build.
                        Op::ErrTake
                        | Op::ValueText { .. }
                        | Op::TypeName { .. }
                        | Op::StrGet { .. }
                        | Op::StrSlice { .. }
                        | Op::StrRepeat { .. }
                        | Op::StrUpper { .. }
                        | Op::IntChr { .. }
                        | Op::IntHex { .. } => {
                            changed |= plan.strings.insert(id);
                            changed |= plan.managed.insert(id);
                        }
                        // Rule 6: the callee returns a string box on every
                        // exit that returns one, and the result is a box.
                        Op::Call { callee, .. }
                            if matches!(instruction.ty, Some(Type::Dynamic | Type::Union(_)))
                                && callees.string_results.contains(callee.as_str()) =>
                        {
                            changed |= plan.strings.insert(id);
                            changed |= plan.managed.insert(id);
                        }
                        // Rule 5: a new list and a read element may carry a
                        // handle, as a new dict and a read value (slice 4d),
                        // the new list of `list.map` and `list.filter`
                        // (AZ-0066), and the environment of a closure and a
                        // captured value read from it (AZ-0066, slice 2): the
                        // handle of the environment is released by the frame
                        // that created the lambda, unless the function value
                        // leaves with a returned box.
                        Op::ListNew { .. }
                        | Op::DictKeys { .. }
                        // The parts of a `split` (AZ-0171) are a new list.
                        | Op::StrSplit { .. }
                        | Op::TupleNew { .. }
                        | Op::ListGet { .. }
                        | Op::ListMap { .. }
                        | Op::ListFilter { .. }
                        | Op::DictNew { .. }
                        | Op::DictGet { .. }
                        | Op::FnClosure { .. }
                        | Op::ClosureGet { .. }
                        // The class forms (AZ-0158): a class object, an
                        // instance, a read field and the result of a method
                        // call may carry a handle (V16 g).
                        | Op::ClassNew { .. }
                        | Op::InstanceNew { .. }
                        | Op::InstanceGet { .. }
                        | Op::InstanceCall { .. } => {
                            changed |= plan.managed.insert(id);
                        }
                        _ => {}
                    }
                }
                if exits(&block.term) {
                    changed |= plan.exits.insert(block.label.as_str());
                }
            }
        }
        // Rule 3: an edge contradicts a parameter when it passes it a value
        // the fixpoint does not prove a string box and the edge does not
        // prove one (the guard of a `br` on its then-edge). An edge that
        // passes no argument for the parameter (V5 reports the edge) passes
        // it none.
        let is_string_box = |plan: &StringPlan<'_>, arg: &ValueId| {
            plan.strings.contains(arg.as_str()) || types.get(arg.as_str()) == Some(&Type::Str)
        };
        let mut contradicted = Vec::new();
        for (t, block) in function.blocks.iter().enumerate() {
            for (position, param) in block.params.iter().enumerate() {
                let param = param.name.as_str();
                if assumed.contains(param)
                    && !incoming[t].iter().all(|(args, guard)| {
                        args.get(position)
                            .is_some_and(|arg| is_string_box(&plan, arg) || *guard == Some(arg))
                    })
                {
                    contradicted.push(param);
                }
            }
        }
        if contradicted.is_empty() {
            // A parameter may carry a handle when any edge into its block
            // passes it a value that may: to a fixpoint, since an edge can
            // pass a parameter to a block before it.
            let mut changed = true;
            while changed {
                changed = false;
                for (t, block) in function.blocks.iter().enumerate() {
                    for (position, param) in block.params.iter().enumerate() {
                        if incoming[t].iter().any(|(args, _)| {
                            args.get(position)
                                .is_some_and(|arg| plan.managed.contains(arg.as_str()))
                        }) {
                            changed |= plan.managed.insert(param.name.as_str());
                        }
                    }
                }
            }
            // Rule 7: the values of type `str` that may be a built string,
            // from the parameters of the function and the results of the
            // calls, through the block parameters an edge passes them to.
            for param in &function.params {
                if param.ty == Type::Str {
                    plan.built.insert(param.name.as_str());
                }
            }
            for instruction in function.blocks.iter().flat_map(|block| &block.instrs) {
                let Some(id) = instruction.result.as_ref().map(ValueId::as_str) else {
                    continue;
                };
                let may_be_built = match &instruction.op {
                    Op::Call { callee, .. } => {
                        instruction.ty == Some(Type::Str) && callees.returns_built(callee.as_str())
                    }
                    Op::Unbox { .. } => instruction.ty == Some(Type::Str),
                    _ => false,
                };
                if may_be_built {
                    plan.built.insert(id);
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (t, block) in function.blocks.iter().enumerate() {
                    for (position, param) in block.params.iter().enumerate() {
                        if param.ty == Type::Str
                            && incoming[t].iter().any(|(args, _)| {
                                args.get(position)
                                    .is_some_and(|arg| plan.built.contains(arg.as_str()))
                            })
                        {
                            changed |= plan.built.insert(param.name.as_str());
                        }
                    }
                }
            }
            // What the exits return (rules 6 and 7), for the callers. A
            // function without blocks is a declaration (V17): its body is in
            // another unit, and no exit of its own returns a value. Nothing
            // proves what its body returns, so its result is a string box on
            // no exit (rule 6); it may be a built string when its declared
            // result is `str`, as a parameter typed `str` may (rule 7).
            let returned: Vec<&ValueId> = function
                .blocks
                .iter()
                .filter_map(|block| match &block.term {
                    Terminator::Ret {
                        value: Some(value), ..
                    } => Some(value),
                    _ => None,
                })
                .collect();
            let declared = function.blocks.is_empty();
            let box_result = !declared && matches!(function.result, Type::Dynamic | Type::Union(_));
            plan.result_is_string = box_result
                && returned
                    .iter()
                    .all(|value| plan.is_string_box(value) || is_str(value));
            plan.result_may_be_built = function.result == Type::Str
                && (declared
                    || returned
                        .iter()
                        .any(|value| plan.built.contains(value.as_str())));
            return plan;
        }
        for param in contradicted {
            assumed.remove(param);
        }
    }
}

/// The string plans of every function of a module, under what its callees
/// return (rules 6 and 7): the analysis the verifier and the lowering run
/// once per module.
///
/// The two facts about the results are computed from their greatest
/// fixpoint: every function whose result is a box is assumed to return a
/// string box on every exit, and every function whose result is `str` to be
/// able to return a built string; a function whose exits contradict the
/// assumption under the plans of the round leaves the set, and the plans are
/// computed again until both sets are stable. A declaration (a function
/// without blocks, V17) has no exit: it leaves the first set in the first
/// round, and stays in the second when its result is `str` (AZ-0309). The
/// assumption is what a callee that returns the result of a recursive call
/// needs, and the stable sets are consistent: each function left returns
/// what the others are assumed to.
///
/// The string slots of the module (rule 9) are computed the same way, from
/// the stores of the Typed IR: every slot a `store.box` names is assumed a
/// string slot, and a slot one of whose stores fills it with a value its
/// function's plan does not prove a string box leaves the set, until the
/// three sets are stable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleStrings<'m> {
    /// The plan of each function, in the order of `Module::functions`.
    plans: Vec<StringPlan<'m>>,
    /// The index of the plan of each function, by its name.
    index: HashMap<&'m str, usize>,
}

impl<'m> ModuleStrings<'m> {
    /// The plans of the functions of `module`.
    #[must_use]
    pub fn new(module: &'m Module) -> Self {
        let string_result = |function: &Function| {
            matches!(function.result, Type::Dynamic | Type::Union(_) | Type::Str)
        };
        let mut string_results: BTreeSet<&'m str> = module
            .functions
            .iter()
            .filter(|function| string_result(function))
            .map(|function| function.name.as_str())
            .collect();
        let mut built_results: BTreeSet<&'m str> = module
            .functions
            .iter()
            .filter(|function| function.result == Type::Str)
            .map(|function| function.name.as_str())
            .collect();
        // Rule 9: every slot a `store.box` of the module names is assumed a
        // string slot.
        let mut string_slots: BTreeSet<&'m str> = module
            .functions
            .iter()
            .flat_map(stores_of)
            .map(|(slot, _)| slot)
            .collect();
        loop {
            let callees = Callees {
                string_results: string_results.clone(),
                built_results: Some(built_results.clone()),
                string_slots: Some(string_slots.clone()),
            };
            let plans: Vec<StringPlan<'m>> = module
                .functions
                .iter()
                .map(|function| string_plan_of(function, &callees))
                .collect();
            let next_string_results: BTreeSet<&'m str> = module
                .functions
                .iter()
                .zip(&plans)
                .filter(|(function, plan)| string_result(function) && plan.result_is_string)
                .map(|(function, _)| function.name.as_str())
                .collect();
            let next_built_results: BTreeSet<&'m str> = module
                .functions
                .iter()
                .zip(&plans)
                .filter(|(function, plan)| function.result == Type::Str && plan.result_may_be_built)
                .map(|(function, _)| function.name.as_str())
                .collect();
            // A slot stays a string slot while every store into it stores a
            // value the plan of its function proves a string box.
            let next_string_slots: BTreeSet<&'m str> = string_slots
                .iter()
                .copied()
                .filter(|slot| {
                    module.functions.iter().zip(&plans).all(|(function, plan)| {
                        stores_of(function)
                            .iter()
                            .all(|(stored, operand)| stored != slot || plan.is_string_box(operand))
                    })
                })
                .collect();
            if next_string_results == string_results
                && next_built_results == built_results
                && next_string_slots == string_slots
            {
                let index = module
                    .functions
                    .iter()
                    .enumerate()
                    .map(|(position, function)| (function.name.as_str(), position))
                    .collect();
                return Self { plans, index };
            }
            string_results = next_string_results;
            built_results = next_built_results;
            string_slots = next_string_slots;
        }
    }

    /// The plan of `function`, a function of the module the analysis ran on.
    #[must_use]
    pub fn plan(&self, function: &Function) -> &StringPlan<'m> {
        &self.plans[self.index[function.name.as_str()]]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Block, Edge, Param, SourceLoc};

    /// A function of the plan: its blocks, each ended by its terminator.
    fn plan_function(blocks: Vec<(&str, Vec<Instruction>, Terminator)>) -> Function {
        let blocks = blocks
            .into_iter()
            .map(|(label, instrs, term)| Block {
                label: Label::new(label.to_owned()),
                params: Vec::new(),
                instrs,
                term,
            })
            .collect();
        Function {
            name: crate::FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }
    }

    fn str(value: &str, text: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: Op::ConstStr(text.to_owned()),
            loc: SourceLoc::new(1, 1),
        }
    }

    fn boxed(value: &str, operand: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(Type::Dynamic),
            op: Op::Box {
                operand: ValueId::new(operand.to_owned()),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    fn add(value: &str, lhs: &str, rhs: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(Type::Dynamic),
            op: Op::DynBinop {
                op: OperatorCode::Add,
                lhs: ValueId::new(lhs.to_owned()),
                rhs: ValueId::new(rhs.to_owned()),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    fn int(value: &str, number: i64) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: Op::ConstInt(number),
            loc: SourceLoc::new(1, 1),
        }
    }

    /// The two reads of a pending error a catch block starts with: the code
    /// `%k = err.code -> int` and the take `%e = err.take -> dynamic`.
    fn taken(value: &str) -> Vec<Instruction> {
        vec![
            Instruction {
                result: Some(ValueId::new("k".to_owned())),
                ty: Some(Type::Int),
                op: Op::ErrCode,
                loc: SourceLoc::new(1, 1),
            },
            Instruction {
                result: Some(ValueId::new(value.to_owned())),
                ty: Some(Type::Dynamic),
                op: Op::ErrTake,
                loc: SourceLoc::new(1, 1),
            },
        ]
    }

    fn value(name: &str) -> ValueId {
        ValueId::new(name.to_owned())
    }

    fn param(name: &str) -> Param {
        Param {
            name: value(name),
            ty: Type::Dynamic,
        }
    }

    fn jump(target: &str, arg: &str) -> Terminator {
        Terminator::Jump {
            target: Label::new(target.to_owned()),
            args: vec![value(arg)],
            loc: SourceLoc::new(1, 1),
        }
    }

    /// `br %cond, then(%then_arg), else(%else_arg)`; an empty argument makes
    /// the edge pass none.
    fn branch(then: &str, then_arg: &str, else_: &str, else_arg: &str) -> Terminator {
        let edge = |target: &str, arg: &str| Edge {
            target: Label::new(target.to_owned()),
            args: if arg.is_empty() {
                Vec::new()
            } else {
                vec![value(arg)]
            },
        };
        Terminator::Br {
            cond: value("cond"),
            then_edge: edge(then, then_arg),
            else_edge: edge(else_, else_arg),
            loc: SourceLoc::new(1, 1),
        }
    }

    fn ret() -> Terminator {
        Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        }
    }

    /// A block with one parameter `%<label>.s: dynamic` that returns.
    fn merge(label: &str) -> Block {
        Block {
            label: Label::new(label.to_owned()),
            params: vec![param(&format!("{label}.s"))],
            instrs: Vec::new(),
            term: ret(),
        }
    }

    /// The boxed literal `"a"`: `%a = const.str "a"`, `%ba = box %a`.
    fn boxed_a() -> Vec<Instruction> {
        vec![str("a", "a"), boxed("ba", "a")]
    }

    /// The box of the integer 1: `%one = const.int 1`, `%bone = box %one`.
    fn boxed_int() -> Vec<Instruction> {
        vec![int("one", 1), boxed("bone", "one")]
    }

    fn strings(function: &Function) -> BTreeSet<&str> {
        string_plan(function).strings
    }

    /// `? "a" + "b"`: two literals boxed, one `dyn.binop Add` that the plan
    /// makes a concatenation; the block that returns is the one exit.
    #[test]
    fn the_plan_names_the_concatenations_and_the_exits() {
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                str("b", "b"),
                boxed("ba", "a"),
                boxed("bb", "b"),
                add("c", "ba", "bb"),
            ],
            Terminator::RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert_eq!(plan.managed, BTreeSet::from(["c"]));
        assert_eq!(plan.strings, BTreeSet::from(["ba", "bb", "c"]));
        assert!(plan.is_string_box(&value("c")));
        // A `str` value is not a box: the lowering boxes it where needed.
        assert!(!plan.is_string_box(&value("a")));
        assert_eq!(plan.exits, BTreeSet::from(["entry"]));
    }

    /// A `dyn.binop Add` on an operand that is not a string box (an integer
    /// box) is not a concatenation: it stays the dynamic operation the
    /// lowering refuses, and no exit releases anything for it.
    #[test]
    fn the_plan_refuses_a_dynamic_addition_that_is_not_a_concatenation() {
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                int("one", 1),
                boxed("ba", "a"),
                boxed("bone", "one"),
                add("c", "ba", "bone"),
            ],
            Terminator::RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from([]));
        assert_eq!(plan.managed, BTreeSet::from([]));
        assert_eq!(plan.strings, BTreeSet::from(["ba"]));
    }

    /// The text a `catch` takes (AZ-0338, the decision (B-47)): the result
    /// of `err.take` is a string box that carries a handle, as the box the
    /// service R42 builds is, on every edge of the catch block. The plan
    /// proves it as it proves the text of a value (rule 8): the
    /// concatenation of a string with it is one (rule 2), and a parameter of
    /// a block an edge passes it to is a string box that may carry the handle
    /// (rule 3). Without the row of the take in rule 8 nothing proves `%e`:
    /// the addition stays a dynamic operation, the parameter of `join` is
    /// unknown and neither is managed.
    #[test]
    fn the_text_a_catch_takes_is_a_string_box_that_carries_a_handle() {
        let mut entry = taken("e");
        entry.extend([str("a", "Error: "), boxed("ba", "a"), add("c", "ba", "e")]);
        let mut function = plan_function(vec![("entry", entry, jump("join", "e"))]);
        function.blocks.push(merge("join"));
        let plan = string_plan(&function);
        assert!(plan.is_string_box(&value("e")), "{plan:?}");
        assert!(plan.managed.contains("e"), "{plan:?}");
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]), "{plan:?}");
        assert!(
            plan.is_string_box(&value("join.s")) && plan.managed.contains("join.s"),
            "{plan:?}"
        );
        // The code of the error is a scalar: no string box, no handle.
        assert!(
            !plan.is_string_box(&value("k")) && !plan.managed.contains("k"),
            "{plan:?}"
        );
    }

    /// A concatenation result that crosses a block edge reaches the block
    /// parameter, which is a string that may carry a handle; a loop header
    /// receives its own parameter back through the back edge, which the
    /// fixpoint resolves; every block that returns is an exit.
    #[test]
    fn the_plan_follows_a_managed_string_across_block_edges() {
        let mut function = plan_function(vec![
            (
                "entry",
                vec![
                    str("a", "a"),
                    str("b", "b"),
                    boxed("ba", "a"),
                    boxed("ba2", "b"),
                    add("c", "ba", "ba"),
                ],
                jump("loop", "c"),
            ),
            (
                "loop",
                vec![add("d", "loop.s", "ba2")],
                branch("loop", "d", "exit", "d"),
            ),
            ("exit", vec![], ret()),
        ]);
        function.blocks[1].params.push(param("loop.s"));
        function.blocks[2].params.push(param("exit.s"));
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c", "d"]));
        assert_eq!(plan.managed, BTreeSet::from(["c", "d", "loop.s", "exit.s"]));
        // The header receives a concatenation result on its entry edge and
        // the result of the body on its back edge: a string box on both.
        assert_eq!(
            plan.strings,
            BTreeSet::from(["ba", "ba2", "c", "d", "loop.s", "exit.s"])
        );
        assert_eq!(plan.exits, BTreeSet::from(["exit"]));
    }

    /// A block parameter is a string box when every edge into its block
    /// passes one: the two edges of a branch, each passing a concatenation
    /// result to its own merge.
    #[test]
    fn a_block_parameter_is_a_string_box_when_every_edge_passes_one() {
        let mut entry = boxed_a();
        entry.push(add("c", "ba", "ba"));
        entry.push(add("d", "ba", "ba"));
        let mut function = plan_function(vec![("entry", entry, branch("then", "c", "else", "d"))]);
        function.blocks.push(merge("then"));
        function.blocks.push(merge("else"));
        assert_eq!(
            strings(&function),
            BTreeSet::from(["ba", "c", "d", "then.s", "else.s"])
        );
    }

    /// One edge passing a value that is not a string box (the box of an
    /// integer) makes the block parameter unknown: the analysis proves nothing
    /// about it, although it may carry a handle on the other edge; a block no
    /// edge reaches proves nothing about its parameters either.
    #[test]
    fn a_mixed_edge_keeps_the_block_parameter_unknown() {
        let mut entry = boxed_a();
        entry.extend(boxed_int());
        entry.push(add("c", "ba", "ba"));
        let mut function = plan_function(vec![(
            "entry",
            entry,
            branch("merge", "c", "merge", "bone"),
        )]);
        function.blocks.push(merge("merge"));
        function.blocks.push(merge("orphan"));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "c"]));
        // The handle of the concatenation reaches the merge on one edge.
        assert!(plan.managed.contains("merge.s"));
        assert!(!plan.managed.contains("orphan.s"));
    }

    /// A `kind.test` of `operand` for `kind`: `%<name> = kind.test`.
    fn kind_test(name: &str, operand: &str, kind: Kind) -> Instruction {
        Instruction {
            result: Some(value(name)),
            ty: Some(Type::Bool),
            op: Op::KindTest {
                operand: value(operand),
                kind,
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// The dynamic concatenation of AZ-0343: `entry` tests the box of an
    /// integer for the two string kinds and branches on the `bor` of the two
    /// tests to `concat`, which receives the box, or to `raise`. Returns the
    /// function, whose `concat` block holds the concatenation of the boxed
    /// literal `"a"` with the parameter `%arm.s`.
    fn dynamic_concatenation(tested: &str) -> Function {
        let mut entry = boxed_a();
        entry.extend(boxed_int());
        entry.push(kind_test("k4", tested, Kind::StrStatic));
        entry.push(kind_test("k17", tested, Kind::Str));
        entry.push(Instruction {
            result: Some(value("either")),
            ty: Some(Type::Bool),
            op: Op::Binary {
                op: BinaryOp::BOr,
                lhs: value("k4"),
                rhs: value("k17"),
            },
            loc: SourceLoc::new(1, 1),
        });
        let edge = |target: &str, arg: &str| Edge {
            target: Label::new(target.to_owned()),
            args: if arg.is_empty() {
                Vec::new()
            } else {
                vec![value(arg)]
            },
        };
        let br = Terminator::Br {
            cond: value("either"),
            then_edge: edge("concat", tested),
            else_edge: edge("raise", ""),
            loc: SourceLoc::new(1, 1),
        };
        let mut function = plan_function(vec![
            ("entry", entry, br),
            ("concat", vec![add("c", "arm.s", "ba")], ret()),
            (
                "raise",
                Vec::new(),
                Terminator::RaiseType {
                    op: OperatorCode::Add,
                    lhs: value("ba"),
                    rhs: Some(value(tested)),
                    loc: SourceLoc::new(1, 1),
                },
            ),
        ]);
        function.blocks[1].params.push(param("arm.s"));
        function
    }

    /// An edge guarded by a kind test for a string kind passes a string box
    /// (rule 3; the dynamic concatenation of AZ-0343): the parameter of the
    /// string arm is a string box, the concatenation that reads it is a
    /// concatenation that may carry a handle (D4), and the tested box itself
    /// is proved nothing, since the other edge passes it to the error arm. A
    /// test for a kind that is not a string proves nothing.
    #[test]
    fn a_parameter_an_edge_tests_for_a_string_kind_is_a_string_box() {
        let function = dynamic_concatenation("bone");
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "arm.s", "c"]));
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert!(plan.managed.contains("c"));
        assert!(plan.exits.contains("concat"));

        let mut other = dynamic_concatenation("bone");
        other.blocks[0].instrs[5] = kind_test("k17", "bone", Kind::Int);
        let plan = string_plan(&other);
        assert_eq!(plan.strings, BTreeSet::from(["ba"]));
        assert!(plan.concatenations.is_empty());
    }

    /// A loop header is what its two edges pass: a string box when its back
    /// edge passes the concatenation of its own parameter (the greatest
    /// fixpoint), unknown when the back edge passes the box of an integer, and
    /// then the parameter of the exit it reaches is unknown too.
    #[test]
    fn a_loop_header_is_what_its_back_edge_passes() {
        let mut entry = boxed_a();
        entry.extend(boxed_int());
        entry.push(add("c", "ba", "ba"));
        let mut function = plan_function(vec![
            ("entry", entry, jump("head", "c")),
            ("head", vec![], branch("body", "", "exit", "head.s")),
            ("body", vec![add("d", "head.s", "ba")], jump("head", "d")),
            ("exit", vec![], ret()),
        ]);
        function.blocks[1].params.push(param("head.s"));
        function.blocks[3].params.push(param("exit.s"));
        // The back edge passes the concatenation of the header's parameter:
        // the header is proven by its own result, and the exit receives it.
        let plan = string_plan(&function);
        assert_eq!(
            plan.strings,
            BTreeSet::from(["ba", "c", "d", "head.s", "exit.s"])
        );
        assert_eq!(plan.concatenations, BTreeSet::from(["c", "d"]));
        assert!(plan.managed.contains("exit.s"));
        // The back edge passes a box of an integer instead: the header, the
        // concatenation that read it and the exit are all unknown, and no
        // handle is registered for `d`; the exit may still carry the handle
        // of the entry edge, which the first iteration passes it.
        function.blocks[2].term = jump("head", "bone");
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "c"]));
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert!(plan.managed.contains("head.s"));
        assert!(plan.managed.contains("exit.s"));
        assert!(!plan.managed.contains("d"));
    }

    /// A `str` value an edge passes to a `dynamic` parameter is a static
    /// string box on that edge: the lowering boxes it where the edge passes
    /// it.
    #[test]
    fn a_str_value_an_edge_passes_is_a_static_string_box() {
        let mut entry = boxed_a();
        entry.push(add("c", "ba", "ba"));
        entry.push(str("t", "t"));
        let mut function =
            plan_function(vec![("entry", entry, branch("merge", "c", "merge", "t"))]);
        function.blocks.push(merge("merge"));
        assert_eq!(strings(&function), BTreeSet::from(["ba", "c", "merge.s"]));
    }

    /// A block of two parameters is proven parameter by parameter, each at
    /// its own position: the edges passing a string box, then a string box,
    /// and a string box, then the box of an integer, prove the first
    /// parameter alone; the mirror edges prove the second alone.
    #[test]
    fn a_block_of_two_parameters_proves_each_at_its_own_position() {
        // `br %cond, merge(<then>), merge(<else>)`: each edge passes two
        // arguments, one per parameter of the merge.
        let branch_of_two = |then: [&str; 2], else_: [&str; 2]| {
            let edge = |args: [&str; 2]| Edge {
                target: Label::new("merge".to_owned()),
                args: args.map(value).into_iter().collect(),
            };
            Terminator::Br {
                cond: value("cond"),
                then_edge: edge(then),
                else_edge: edge(else_),
                loc: SourceLoc::new(1, 1),
            }
        };
        // The entry boxes `"a"` and the integer 1; the merge of two
        // parameters returns.
        let with_merge = |term| {
            let mut entry = boxed_a();
            entry.extend(boxed_int());
            let mut function = plan_function(vec![("entry", entry, term)]);
            function.blocks.push(Block {
                label: Label::new("merge".to_owned()),
                params: vec![param("merge.first"), param("merge.second")],
                instrs: Vec::new(),
                term: ret(),
            });
            function
        };
        // A string box on both edges at position 0, a string box then the
        // box of an integer at position 1: the first parameter alone.
        let function = with_merge(branch_of_two(["ba", "ba"], ["ba", "bone"]));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "merge.first"]));
        // The mirror: the second parameter alone.
        let function = with_merge(branch_of_two(["ba", "ba"], ["bone", "ba"]));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "merge.second"]));
    }

    /// The rules run to their fixpoint whatever the textual order of the
    /// blocks (VERIFY-37, Q5): a concatenation whose definition is written
    /// after the block that reads its result is still a concatenation, and
    /// the concatenation that reads it is one too. One pass in textual order
    /// would visit the reader first and prove nothing about it.
    #[test]
    fn a_definition_written_after_its_use_still_converges() {
        let mut definition = boxed_a();
        definition.push(add("d", "ba", "ba"));
        let function = plan_function(vec![
            ("reader", vec![add("e", "d", "d")], ret()),
            ("definition", definition, Terminator::RetErr),
        ]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["d", "e"]));
        assert_eq!(plan.strings, BTreeSet::from(["ba", "d", "e"]));
        assert_eq!(plan.exits, BTreeSet::from(["reader", "definition"]));
    }

    /// A parameter of the function is never a string box (nothing in the
    /// function proves what a caller passes); the box of a `str` parameter is
    /// a static one, and the box of a `dynamic` parameter is not a string box.
    #[test]
    fn a_parameter_of_the_function_is_not_a_string_box() {
        let mut function = plan_function(vec![(
            "entry",
            vec![boxed("bxx", "x"), boxed("bx", "s"), add("c", "bx", "bx")],
            Terminator::RetErr,
        )]);
        function.params = vec![param("x")];
        function.params.push(Param {
            name: value("s"),
            ty: Type::Str,
        });
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["bx", "c"]));
        assert!(!plan.is_string_box(&value("x")));
        assert!(!plan.is_string_box(&value("bxx")));
    }

    /// `%l = list.new [%element] -> dynamic`.
    fn list_new(list: &str, elements: &[&str]) -> Instruction {
        Instruction {
            result: Some(value(list)),
            ty: Some(Type::Dynamic),
            op: Op::ListNew {
                elements: elements.iter().map(|element| value(element)).collect(),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// `%e = list.get %list, %index -> dynamic`.
    fn list_get(element: &str, list: &str, index: &str) -> Instruction {
        Instruction {
            result: Some(value(element)),
            ty: Some(Type::Dynamic),
            op: Op::ListGet {
                list: value(list),
                index: value(index),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// The list forms (AZ-0099, slice 4b; the rule of the lists): the results
    /// of `list.new` and of `list.get` may carry a handle, so the plan names
    /// them; a block parameter an edge passes one of them to may too, even
    /// when another edge passes it a box that is not a list; and nothing else
    /// does: not the box of an element, not the length, not the parameter
    /// every edge passes the box of the element to. The list forms prove no
    /// string box and name no exit.
    #[test]
    fn the_plan_names_the_results_of_the_list_forms_and_their_block_parameters() {
        // `%one = const.int 1`, `%bone = box %one`, `%l = list.new [%bone]`,
        // `%i = const.int 0`, `%e = list.get %l, %i`, `%n = list.len %l`;
        // `br %cond, merge(%e, %bone), merge(%bone, %e)`.
        let mut entry = boxed_int();
        entry.push(list_new("l", &["bone"]));
        entry.push(int("i", 0));
        entry.push(list_get("e", "l", "i"));
        entry.push(Instruction {
            result: Some(value("n")),
            ty: Some(Type::Int),
            op: Op::ListLen { list: value("l") },
            loc: SourceLoc::new(1, 1),
        });
        let edge = |args: [&str; 2]| Edge {
            target: Label::new("merge".to_owned()),
            args: args.map(value).into_iter().collect(),
        };
        let term = Terminator::Br {
            cond: value("cond"),
            then_edge: edge(["e", "bone"]),
            else_edge: edge(["bone", "e"]),
            loc: SourceLoc::new(1, 1),
        };
        let mut function = plan_function(vec![("entry", entry, term)]);
        function.blocks.push(Block {
            label: Label::new("merge".to_owned()),
            params: vec![param("merge.first"), param("merge.second")],
            instrs: Vec::new(),
            term: ret(),
        });
        let plan = string_plan(&function);
        // Each parameter receives the read on one edge: both may carry its
        // handle, whatever the other edge passes.
        assert_eq!(
            plan.managed,
            BTreeSet::from(["l", "e", "merge.first", "merge.second"])
        );
        // The same function whose edges both pass the box of the element at
        // the second position: the second parameter carries no handle.
        if let Terminator::Br { else_edge, .. } = &mut function.blocks[0].term {
            else_edge.args = vec![value("e"), value("bone")];
        }
        let plan = string_plan(&function);
        assert_eq!(plan.managed, BTreeSet::from(["l", "e", "merge.first"]));
        assert!(plan.concatenations.is_empty());
        assert!(plan.strings.is_empty());
        assert_eq!(plan.exits, BTreeSet::from(["merge"]));
    }

    /// `ret %<value>`.
    fn ret_value(name: &str) -> Terminator {
        Terminator::Ret {
            value: Some(value(name)),
            loc: SourceLoc::new(1, 1),
        }
    }

    /// A function of the module tests: `named` gives its name and its result.
    fn named(mut function: Function, name: &str, result: Type) -> Function {
        function.name = crate::FnName::new(name.to_owned());
        function.result = result;
        function
    }

    /// A module of its functions, in order.
    fn module_of(functions: Vec<Function>) -> Module {
        Module {
            classes: Vec::new(),
            name: "m".to_owned(),
            slots: Vec::new(),
            functions,
        }
    }

    /// `%r = call @<callee>(<args>) -> <ty>`.
    fn call(result: &str, callee: &str, args: &[&str], ty: Type) -> Instruction {
        Instruction {
            result: Some(value(result)),
            ty: Some(ty),
            op: Op::Call {
                callee: crate::FnName::new(callee.to_owned()),
                args: args.iter().map(|arg| value(arg)).collect(),
                catch: None,
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// Rule 6 (AZ-0140, the contract of a built string across a function
    /// boundary): the result of a call of a function that returns a string
    /// box on every exit is a string box that may carry a handle, in the
    /// analysis of the module alone. A function that returns another value on
    /// one exit is no such callee; a callee that returns the result of its own
    /// recursive call on one exit and a concatenation on the other keeps the
    /// fact, which the greatest fixpoint gives.
    #[test]
    fn the_result_of_a_call_of_a_function_returning_a_string_box_is_one() {
        let mut entry = boxed_a();
        entry.push(add("c", "ba", "ba"));
        let builder = named(
            plan_function(vec![("entry", entry, ret_value("c"))]),
            "build",
            Type::Dynamic,
        );
        let other = named(
            plan_function(vec![("entry", boxed_int(), ret_value("bone"))]),
            "number",
            Type::Union(vec![Type::Int, Type::Str]),
        );
        let recursive = {
            let mut entry = boxed_a();
            entry.push(int("one", 1));
            let mut function = plan_function(vec![
                ("entry", entry, branch("then", "", "else", "")),
                ("then", vec![add("c", "ba", "ba")], ret_value("c")),
                ("else", vec![], jump("done", "")),
                ("done", vec![], ret()),
            ]);
            function.blocks[2]
                .instrs
                .push(call("again", "recurse", &[], Type::Dynamic));
            function.blocks[2].term = Terminator::Ret {
                value: Some(value("again")),
                loc: SourceLoc::new(1, 1),
            };
            named(function, "recurse", Type::Dynamic)
        };
        let caller = named(
            plan_function(vec![(
                "entry",
                vec![
                    str("t", "t"),
                    boxed("b", "t"),
                    call("s", "build", &[], Type::Dynamic),
                    call("n", "number", &[], Type::Union(vec![Type::Int, Type::Str])),
                    call("r", "recurse", &[], Type::Dynamic),
                ],
                Terminator::RetErr,
            )]),
            "module",
            Type::None,
        );
        let module = module_of(vec![builder, other, recursive, caller]);
        let plans = ModuleStrings::new(&module);
        for name in ["build", "recurse"] {
            assert!(
                plans
                    .plan(&module.functions[iter_index(&module, name)])
                    .result_is_string,
                "{name}"
            );
        }
        let plan = plans.plan(&module.functions[3]);
        assert_eq!(plan.strings, BTreeSet::from(["b", "s", "r"]), "{plan:?}");
        assert!(plan.managed.contains("s") && plan.managed.contains("r"));
        // The union of a number and a string is not returned as a string box
        // on every exit: its result is no string box.
        assert!(!plan.is_string_box(&value("n")));
        assert!(!plans.plan(&module.functions[1]).result_is_string);
        // The analysis of the caller alone knows no callee.
        let alone = string_plan(&module.functions[3]);
        assert_eq!(alone.strings, BTreeSet::from(["b"]));
        assert!(!alone.result_is_string);
    }

    fn iter_index(module: &Module, name: &str) -> usize {
        module
            .functions
            .iter()
            .position(|f| f.name.as_str() == name)
            .unwrap()
    }

    /// Rule 7: a value of type `str` may be a built string when it is a
    /// parameter of the function, the result of a call of a function that
    /// returns such a parameter, or a block parameter an edge passes one of
    /// those to. A literal, and the result of a call of a function that
    /// returns a literal, are static. The analysis of a function alone knows
    /// no callee and takes the result of type `str` of any call for a
    /// possible built string.
    #[test]
    fn a_str_value_may_be_a_built_string_across_a_boundary() {
        let str_param = |name: &str| Param {
            name: value(name),
            ty: Type::Str,
        };
        let returns_param = {
            let mut function = plan_function(vec![("entry", vec![], ret())]);
            function.params = vec![str_param("s.p")];
            function.blocks[0].term = Terminator::Ret {
                value: Some(value("s.p")),
                loc: SourceLoc::new(1, 1),
            };
            named(function, "echo", Type::Str)
        };
        let returns_literal = named(
            plan_function(vec![("entry", vec![str("x", "x")], ret())]),
            "literal",
            Type::Str,
        );
        let caller = {
            let mut entry = vec![
                str("t", "t"),
                call("e", "echo", &[], Type::Str),
                call("l", "literal", &[], Type::Str),
                boxed("be", "e"),
                add("c", "be", "be"),
            ];
            entry.push(str("u", "u"));
            let mut function =
                plan_function(vec![("entry", entry, branch("merge", "e", "merge", "t"))]);
            function.params = vec![str_param("s.p")];
            function.blocks.push(Block {
                label: Label::new("merge".to_owned()),
                params: vec![str_param("merge.s")],
                instrs: Vec::new(),
                term: ret(),
            });
            named(function, "module", Type::None)
        };
        let module = module_of(vec![returns_param, returns_literal, caller]);
        let plans = ModuleStrings::new(&module);
        assert!(plans.plan(&module.functions[0]).result_may_be_built);
        assert!(!plans.plan(&module.functions[1]).result_may_be_built);
        let plan = plans.plan(&module.functions[2]);
        assert_eq!(
            plan.built,
            BTreeSet::from(["s.p", "e", "merge.s"]),
            "{plan:?}"
        );
        // The literal `t`, the static result `l` and the box of `e` are not
        // of type `str` or are static; the concatenation of `e` is a string
        // box of the function, as before.
        assert!(plan.is_string_box(&value("c")));
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        // Alone: no callee is known, so the result of type `str` of a call
        // may be a built string, and no call result is a string box.
        let alone = string_plan(&module.functions[2]);
        assert_eq!(alone.built, BTreeSet::from(["s.p", "e", "l", "merge.s"]));
        assert!(!alone.result_is_string && !alone.result_may_be_built);
    }

    /// Rule 9 (AZ-0203, the decision (562)): the string slots of the module
    /// are read from its stores, and the `load.global` of one is a string box
    /// that may be a built string and carries no handle for its reader.
    fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: result.map(value),
            ty,
            op,
            loc: SourceLoc::new(1, 1),
        }
    }

    fn int_literal(name: &str) -> Instruction {
        instruction(Some(name), None, Op::ConstInt(7))
    }

    fn box_of(result: &str, operand: &str) -> Instruction {
        instruction(
            Some(result),
            Some(Type::Dynamic),
            Op::Box {
                operand: value(operand),
            },
        )
    }

    fn store_into(slot: &str, operand: &str) -> Instruction {
        instruction(
            None,
            None,
            Op::StoreBox {
                slot: crate::SlotId::new(slot.to_owned()),
                operand: value(operand),
            },
        )
    }

    fn load_of(slot: &str, result: &str) -> Instruction {
        instruction(
            Some(result),
            Some(Type::Dynamic),
            Op::LoadGlobal {
                slot: crate::SlotId::new(slot.to_owned()),
            },
        )
    }

    fn plain(name: &str, instrs: Vec<Instruction>) -> Function {
        named(
            plan_function(vec![(
                "entry",
                instrs,
                Terminator::Ret {
                    value: None,
                    loc: SourceLoc::new(1, 1),
                },
            )]),
            name,
            Type::None,
        )
    }

    /// A module of its functions that declares its module-level slots.
    fn module_of_slots(slots: &[&str], functions: Vec<Function>) -> Module {
        let mut module = module_of(functions);
        module.slots = slots
            .iter()
            .map(|slot| crate::SlotDecl {
                name: crate::SlotId::new((*slot).to_owned()),
                comment: None,
            })
            .collect();
        module
    }

    /// `@module`: the box of a string literal `b` and the box of an integer
    /// `i`, then the stores given.
    fn module_body(stores: Vec<Instruction>) -> Function {
        let mut instrs = vec![
            str("k", "abc"),
            int_literal("n"),
            box_of("b", "k"),
            box_of("i", "n"),
        ];
        instrs.extend(stores);
        plain("module", instrs)
    }

    fn reader_of(slot: &str, result: &str) -> Function {
        plain("read", vec![load_of(slot, result)])
    }

    #[test]
    fn a_string_slot_read_by_a_function_is_a_string_box_of_the_module() {
        let module = module_of_slots(
            &["s"],
            vec![module_body(vec![store_into("s", "b")]), reader_of("s", "g")],
        );
        let plans = ModuleStrings::new(&module);
        let plan = plans.plan(&module.functions[1]);
        assert!(plan.is_string_box(&value("g")), "{plan:?}");
        assert!(plan.built.contains("g"), "{plan:?}");
        assert!(!plan.managed.contains("g"), "{plan:?}");
    }

    #[test]
    fn a_slot_storing_another_value_is_no_string_slot() {
        let module = module_of_slots(
            &["n"],
            vec![module_body(vec![store_into("n", "i")]), reader_of("n", "g")],
        );
        let plans = ModuleStrings::new(&module);
        let plan = plans.plan(&module.functions[1]);
        assert!(
            !plan.is_string_box(&value("g")) && !plan.built.contains("g"),
            "{plan:?}"
        );
    }

    #[test]
    fn a_slot_with_a_mixed_store_is_no_string_slot() {
        let module = module_of_slots(
            &["s"],
            vec![
                module_body(vec![store_into("s", "b"), store_into("s", "i")]),
                reader_of("s", "g"),
            ],
        );
        let plans = ModuleStrings::new(&module);
        let plan = plans.plan(&module.functions[1]);
        assert!(
            !plan.is_string_box(&value("g")) && !plan.built.contains("g"),
            "{plan:?}"
        );
    }

    #[test]
    fn a_string_slot_copied_into_another_slot_makes_it_one() {
        let copy = plain("copy", vec![load_of("s", "g"), store_into("t", "g")]);
        let read = reader_of("t", "h");
        let module = module_of_slots(
            &["s", "t"],
            vec![module_body(vec![store_into("s", "b")]), copy, read],
        );
        let plans = ModuleStrings::new(&module);
        let plan = plans.plan(&module.functions[2]);
        assert!(plan.is_string_box(&value("h")), "{plan:?}");
    }

    #[test]
    fn the_plan_of_a_function_alone_proves_no_load_of_a_slot() {
        let reader = reader_of("s", "g");
        let plan = string_plan(&reader);
        assert!(
            !plan.is_string_box(&value("g")) && plan.strings.is_empty(),
            "{plan:?}"
        );
    }
}
