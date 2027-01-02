//! The structural verifier of the Typed IR (slice 0): invariants V1 to V17 of
//! section 7 of `docs/architecture/TYPED_IR.md`, then the additional rules
//! R1 to R6 of task AZ-0022. [`verify_module`] stops at the first failure,
//! in the order of section 7; each invariant walks the functions, the blocks
//! and the instructions in textual order.

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::{
    BLOCK_ALIGN, BinaryOp, Block, FnName, Function, Instruction, Kind, Label, Module, Op, Param,
    SlotId, SourceLoc, Terminator, Type, UnaryOp, ValueId,
};

const V1: (&str, &str) = ("V1", "definition before use");
const V2: (&str, &str) = ("V2", "operand types");
const V4: (&str, &str) = ("V4", "unique labels");
const V5: (&str, &str) = ("V5", "valid control flow");
const V6: (&str, &str) = ("V6", "error block");
const V7: (&str, &str) = ("V7", "return and entry");
const V9: (&str, &str) = ("V9", "slots");
const V10: (&str, &str) = ("V10", "power with an int result");
/// V11 (AZ-0145, slice 1; the slice V11 of `NOGC_EXPLICIT_PATH.md` for the
/// five forms of the explicit domain): the operand and result types of each
/// form, a constant power-of-two alignment of at least 8, and an element
/// type without a release at any depth.
const V11: (&str, &str) = ("V11", "explicit block forms");
/// V12 (AZ-0145, slice 1): no value of `own<T, A>` or `ref<T>` reaches a
/// box, a slot, a dynamic operation, `print`, a call, a function boundary or
/// a `ret`.
const V12: (&str, &str) = ("V12", "explicit values stay in their function");
const R1: (&str, &str) = ("R1", "written result type");
const R2: (&str, &str) = ("R2", "union members");
const R3: (&str, &str) = ("R3", "source location");
const R4: (&str, &str) = ("R4", "slot declarations");
const R5: (&str, &str) = ("R5", "operand kinds");
const R6: (&str, &str) = ("R6", "block structure");
/// V13 (AZ-0099, slice 4b; the plan of the collections, section 4): the five
/// list forms take a box for the list, for every element and for the stored
/// value, and an index that is an `int` or a box; the lowering checks an
/// index that is not an `int` through R16 before the service. The dict forms
/// (slice 4d) take a box for the dict, for every key and for every value,
/// and a `dict.new` takes as many values as keys.
const V13: (&str, &str) = ("V13", "list forms");
/// V14 (AZ-0099, TYPES-19): the managed kind of a box. A collection form
/// refuses an object that is a box of the other managed kind, as the
/// instruction producing it states it: the list forms take no `dict.new`
/// result and the dict forms take no `list.new` result. A box whose kind the
/// IR does not state (a parameter, a call result, a read) is admitted by every
/// form: its kind is read at run time.
const V14: (&str, &str) = ("V14", "managed kind of a box");
/// V15 (AZ-0066, slice 2): the closure forms agree over the module. A
/// `fn.closure` names a function of the module other than the module body
/// whose first parameter is the environment (`function`) and whose other
/// parameters are the lambda's; every `fn.closure` of one function captures
/// the same number of values, and each captured value is a box. A `closure.get` stands in a function a
/// `fn.closure` names, reads its first parameter and an index below that
/// count. A function a `fn.closure` names is reached through its
/// environment alone: `fn.ref` refuses it. A `call` reaches it with that
/// environment as its first argument, the closure box, as R13 hands it to
/// the dynamic entry (AZ-0157: the guarded call of a lifted `try` body);
/// V2 then checks the argument against the parameter `function`. That first
/// argument is a closure of the callee built by a `fn.closure` of the calling
/// function (AZ-0316): the closures are read by the function that builds
/// them and by the name of their result, since the value names restart in
/// each function; the closure of another callee, and a value no `fn.closure`
/// of the calling function builds, are refused.
const V15: (&str, &str) = ("V15", "closure forms");
/// V16 (AZ-0158): the class forms agree over the module. A class name is
/// unique, its base is another class of the module declared before it and no
/// class is its own ancestor; every method names a function of the module
/// other than the module body whose first parameter is `dynamic`, and a
/// field name is unique in a class. A `class.new` names a class of the
/// module and takes a box or nothing for its base; the four instance forms
/// take a box for the object, for every argument and for the stored value,
/// and a name that is not empty. With V14: `instance.new`, `instance.get`
/// and `instance.set` take no box the IR states to be of another managed
/// kind (a call alone takes any box, AZ-0358), and the collection forms
/// take no stated class or instance box.
const V16: (&str, &str) = ("V16", "class forms");
/// V17 (AZ-0303): a function without blocks is a declaration. It names a
/// function of another unit of the program by its mangled symbol, and the
/// lowering emits it as an external declaration with no body. A declaration
/// has no slot and no block, and is never named `module`, since the module
/// body is a definition; beside a function of the same name it is refused by
/// V4, as two functions of one name are. Its name is of the shape the
/// mangling of the ABI gives (AZ-0310, [`MANGLED_SHAPE`]): a function that
/// lost its blocks is refused, not taken for a declaration. Every other
/// rule reads its empty list of blocks and its parameters and its result as
/// it does for a definition, so a `call` of it is checked against its
/// signature by `call_types`. A declaration is reached by a `call` alone: a
/// `fn.ref`, a `fn.closure` or a method of a class that named one would have
/// the lowering build a dynamic entry, or a body, from blocks the unit does
/// not hold.
const V17: (&str, &str) = ("V17", "declarations");

/// The shape of the name of a declaration: the symbol the mangling of the
/// ABI gives a function (`abi::mangle_function`), as the verifier reads it
/// without the crate of the codegen. `<module>` and `<name>` are the names
/// of the unit and of the function as `abi::escape_name` writes them, an
/// ASCII letter or digit as it is and any other byte as `_`, two lowercase
/// hex digits and `_`; each `<n>` is the byte length of the part that follows
/// it, in decimal and without a leading zero, so that no `_` of an escaped
/// byte is taken for a separator.
const MANGLED_SHAPE: &str = "azro_fn_<n>_<module>_<n>_<name>";

/// A failure of the verifier.
///
/// Its `Display` writes `typed-ir error <id> (<name>) at <position>: <message>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifierError {
    /// `V1` to `V17`, or `R1` to `R6`.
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
/// The invariants V1 to V17 of section 7 of the specification run first, in
/// its order, then the additional rules R1 to R6. The first failure stops
/// the verifier.
pub fn verify_module(module: &Module) -> Result<(), VerifierError> {
    let facts: Vec<FnFacts> = module.functions.iter().map(FnFacts::build).collect();
    for facts in &facts {
        definition_before_use(facts)?;
    }
    // The string analysis of the module (AZ-0140): the plan of each function
    // under what its callees return, computed once for V2.
    let strings = crate::strings::ModuleStrings::new(module);
    for facts in &facts {
        operand_types(module, facts, &strings)?;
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
        return_and_entry(function, facts, &strings)?;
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
    // A function without blocks is a declaration (AZ-0303): the rule runs
    // before R6, whose rule of the entry block reads the blocks of a definition.
    declarations(module)?;
    block_structure(module)?;
    // The explicit domain (AZ-0145, slice 1), after the rules of the slice 0:
    // its rules read the types the rules above proved consistent.
    for facts in &facts {
        explicit_forms(facts)?;
    }
    explicit_values(module, &facts)?;
    // The list forms (AZ-0099, slice 4b), after the rules that typed their
    // operands consistently.
    for facts in &facts {
        list_forms(facts)?;
    }
    // The managed kind of a box (AZ-0099, TYPES-19), after V13 typed the
    // operands of the forms as boxes.
    for facts in &facts {
        managed_kinds(facts)?;
    }
    // The closure forms (AZ-0066, slice 2), over the whole module: the count
    // each lifted function captures and the reads of its environment.
    closure_forms(module, &facts)?;
    // The class forms (AZ-0158), over the whole module: the classes, their
    // methods and the forms that name them.
    class_forms(module, &facts)?;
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

/// A box (section 3): `union(...)`, `dynamic`, or a `function` value, which
/// is the box `AZVK_FUNCTION` of a function of the module (AZ-0066, slice 1;
/// RUNTIME_ABI 3.1 and 4.4): it crosses a boundary, is stored and is passed
/// to a service as the two other boxes are, and is never boxed again.
fn is_box(ty: &Type) -> bool {
    matches!(ty, Type::Union(_) | Type::Dynamic | Type::Function)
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
        // Never members of a union: V12 keeps them out of every box.
        Type::Own { .. } | Type::Ref { .. } => None,
    }
}

/// Whether a type is an element type of an explicit block of the first slice
/// (`int` or `float`): a scalar of 8 bytes whose release is nothing (V11).
fn is_block_element(ty: &Type) -> bool {
    matches!(ty, Type::Int | Type::Float)
}

/// Whether an alignment is one the first slice admits: a power of two of at
/// least the natural alignment of its element types, 8 (V11).
fn is_block_align(align: u32) -> bool {
    align >= BLOCK_ALIGN && align.is_power_of_two()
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
        | Op::LoadLocal { .. }
        | Op::FnRef { .. } => Vec::new(),
        Op::FnClosure { captured, .. } => captured
            .iter()
            .enumerate()
            .map(|(n, value)| Use::numbered(value, "captured value", n + 1))
            .collect(),
        Op::ClosureGet { env, .. } => vec![Use::new(env, "the closure")],
        Op::ErrTake | Op::ErrCode => Vec::new(),
        Op::Box { operand }
        | Op::Unbox { operand }
        | Op::KindTest { operand, .. }
        | Op::StoreBox { operand, .. }
        | Op::Truthy { operand }
        | Op::DynTruthy { operand }
        | Op::Unary { operand, .. }
        | Op::DynUnop { operand, .. }
        | Op::Print { operand }
        | Op::ValueText { operand }
        | Op::TypeName { operand }
        | Op::StrParseInt { operand }
        | Op::StrParseFloat { operand }
        | Op::IntChr { operand }
        | Op::IntHex { operand }
        | Op::MemBlockAlloc { value: operand, .. }
        | Op::MemBlockBorrow { owner: operand }
        | Op::MemBlockRead { pointer: operand }
        | Op::MemBlockRelease { owner: operand } => {
            vec![Use::numbered(operand, "operand", 1)]
        }
        Op::StrGet { string, index } => vec![
            Use::new(string, "the string"),
            Use::numbered(index, "operand", 1),
        ],
        Op::StrSlice {
            string,
            start,
            stop,
            step,
        } => vec![
            Use::new(string, "the string"),
            Use::numbered(start, "operand", 1),
            Use::numbered(stop, "operand", 2),
            Use::numbered(step, "operand", 3),
        ],
        Op::StrLen { string } => vec![Use::new(string, "the string")],
        Op::StrRepeat { string, count } => vec![
            Use::new(string, "the string"),
            Use::numbered(count, "operand", 1),
        ],
        Op::StrUpper { string } => vec![Use::new(string, "the string")],
        Op::StrSplit { string, separator } => vec![
            Use::new(string, "the string"),
            Use::new(separator, "the separator"),
        ],
        Op::StrFind { string, needle } => {
            vec![Use::new(string, "the string"), Use::new(needle, "the part")]
        }
        Op::StrOrd { string } => vec![Use::new(string, "the string")],
        Op::ListNew { elements } | Op::TupleNew { elements } => elements
            .iter()
            .enumerate()
            .map(|(n, value)| Use::numbered(value, "element", n + 1))
            .collect(),
        Op::ListLen { list } => vec![Use::new(list, "the list")],
        Op::ListGet { list, index } => vec![
            Use::new(list, "the list"),
            Use::numbered(index, "operand", 1),
        ],
        Op::ListSet { list, index, value } => vec![
            Use::new(list, "the list"),
            Use::numbered(index, "operand", 1),
            Use::numbered(value, "operand", 2),
        ],
        Op::ListAppend { list, value } => vec![
            Use::new(list, "the list"),
            Use::numbered(value, "operand", 1),
        ],
        Op::DictNew { keys, values } => keys
            .iter()
            .enumerate()
            .map(|(n, value)| Use::numbered(value, "key", n + 1))
            .chain(
                values
                    .iter()
                    .enumerate()
                    .map(|(n, value)| Use::numbered(value, "value", n + 1)),
            )
            .collect(),
        Op::ListMap { list, callback } | Op::ListFilter { list, callback } => vec![
            Use::new(list, "the list"),
            Use::new(callback, "the callback"),
        ],
        Op::DictLen { dict } | Op::DictKeys { dict } => vec![Use::new(dict, "the dict")],
        Op::DictGet { dict, key } | Op::DictHas { dict, key } => {
            vec![Use::new(dict, "the dict"), Use::numbered(key, "key", 1)]
        }
        Op::DictSet { dict, key, value } => vec![
            Use::new(dict, "the dict"),
            Use::numbered(key, "key", 1),
            Use::numbered(value, "operand", 2),
        ],
        Op::ClassNew { base, .. } => base.iter().map(|base| Use::new(base, "the base")).collect(),
        Op::InstanceNew { class, args } => std::iter::once(Use::new(class, "the class"))
            .chain(
                args.iter()
                    .enumerate()
                    .map(|(n, value)| Use::numbered(value, "argument", n + 1)),
            )
            .collect(),
        Op::InstanceGet { instance, .. } => vec![Use::new(instance, "the instance")],
        Op::InstanceSet {
            instance, value, ..
        } => vec![
            Use::new(instance, "the instance"),
            Use::numbered(value, "operand", 2),
        ],
        Op::InstanceCall { instance, args, .. } => {
            std::iter::once(Use::new(instance, "the instance"))
                .chain(
                    args.iter()
                        .enumerate()
                        .map(|(n, value)| Use::numbered(value, "argument", n + 1)),
                )
                .collect()
        }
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
        Terminator::RaiseErr { code, text, .. } => {
            vec![Use::new(code, "the code"), Use::new(text, "the text")]
        }
        Terminator::RaiseValue { value, .. } => vec![Use::new(value, "the raised value")],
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
        Op::MemBlockAlloc { .. } => "mem.block.alloc",
        Op::MemBlockBorrow { .. } => "mem.block.borrow",
        Op::MemBlockRead { .. } => "mem.block.read",
        Op::MemBlockRelease { .. } => "mem.block.release",
        Op::ListNew { .. } => "list.new",
        Op::TupleNew { .. } => "tuple.new",
        Op::ListLen { .. } => "list.len",
        Op::ListGet { .. } => "list.get",
        Op::ListSet { .. } => "list.set",
        Op::ListAppend { .. } => "list.append",
        Op::DictNew { .. } => "dict.new",
        Op::DictLen { .. } => "dict.len",
        Op::DictGet { .. } => "dict.get",
        Op::DictSet { .. } => "dict.set",
        Op::DictHas { .. } => "dict.has",
        Op::FnRef { .. } => "fn.ref",
        Op::FnClosure { .. } => "fn.closure",
        Op::ClosureGet { .. } => "closure.get",
        Op::ErrTake => "err.take",
        Op::ErrCode => "err.code",
        Op::ValueText { .. } => "value.text",
        Op::StrGet { .. } => "str.get",
        Op::StrSlice { .. } => "str.slice",
        Op::StrLen { .. } => "str.len",
        Op::StrRepeat { .. } => "str.repeat",
        Op::StrUpper { .. } => "str.upper",
        Op::StrSplit { .. } => "str.split",
        Op::StrFind { .. } => "str.find",
        Op::StrOrd { .. } => "str.ord",
        Op::IntChr { .. } => "int.chr",
        Op::IntHex { .. } => "int.hex",
        Op::DictKeys { .. } => "dict.keys",
        Op::TypeName { .. } => "type.name",
        Op::StrParseInt { .. } => "str.parse_int",
        Op::StrParseFloat { .. } => "str.parse_float",
        Op::ListMap { .. } => "list.map",
        Op::ListFilter { .. } => "list.filter",
        Op::ClassNew { .. } => "class.new",
        Op::InstanceNew { .. } => "instance.new",
        Op::InstanceGet { .. } => "instance.get",
        Op::InstanceSet { .. } => "instance.set",
        Op::InstanceCall { .. } => "instance.call",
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
        Terminator::RaiseErr { .. } => "raise.err",
        Terminator::RaiseValue { .. } => "raise.value",
    }
}

/// The operand type of a typed unary operation.
fn unary_operand(op: UnaryOp) -> Type {
    match op {
        UnaryOp::B2I => Type::Bool,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::I2F => Type::Int,
        UnaryOp::FNeg | UnaryOp::FSqrt => Type::Float,
    }
}

/// The result type the row of a unary operation fixes.
fn unary_result(op: UnaryOp) -> Type {
    match op {
        UnaryOp::I2F | UnaryOp::FNeg | UnaryOp::FSqrt => Type::Float,
        UnaryOp::INeg | UnaryOp::BNot | UnaryOp::B2I => Type::Int,
    }
}

/// The operand type of a typed binary operation. `None` for `band`, `bor`
/// and `bxor`, which have one row on `int` and one on `bool` (R5), and for
/// the six comparisons of strings, whose operands follow
/// [`string_comparison_operand`].
fn binary_operand(op: BinaryOp) -> Option<Type> {
    use BinaryOp::*;
    Some(match op {
        IAdd | ISub | IMul | IShl | IShr | ITrueDiv | IFloorDiv | IMod | IPow | IEq | INe | ILt
        | ILe | IGt | IGe => Type::Int,
        FAdd | FSub | FMul | FPow | FDiv | FFloorDiv | FMod | FEq | FNe | FLt | FLe | FGt | FGe => {
            Type::Float
        }
        SEq | SNe | SLt | SLe | SGt | SGe => return None,
        BEq | BNe => Type::Bool,
        BAnd | BOr | BXor => return None,
    })
}

/// Whether a type is admitted as an operand of the six comparisons of
/// strings, `seq` to `sge` (AZ-0140), by its type alone: a `str` value (or a
/// union whose every member is `str`), which is a static string, or a
/// `dynamic`, which `operand_types` admits only when the string analysis of
/// the function proves that value a string box on every edge
/// (`strings::string_plan`). The verifier types values and never the kinds
/// of the boxes; the analysis reads the function alone. A `dynamic` it
/// cannot prove (a parameter of the function, the result of a call, a block
/// parameter with a mixed edge) is refused with its reason, so that no box
/// of another kind reaches the service R22 through a row the verifier
/// admitted: the exception of the type model is a proved fact of the
/// function (TYPED_IR.md, V2; RUNTIME_ABI.md, R22).
fn string_comparison_operand(ty: &Type) -> bool {
    matches!(ty, Type::Dynamic) || compatible(ty, &Type::Str)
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
        // A comparison of two boxes gives a `bool`, as `dict.has` does
        // (AZ-0099, slice 4e): the equality, the membership and the identity
        // of two boxes lower through the services R33 to R36, which answer a
        // byte a condition reads directly. A code of arithmetic keeps the
        // box of the row 4.11.
        Op::DynBinop { op, .. } => Some(if op.is_comparison() {
            Type::Bool
        } else {
            Type::Dynamic
        }),
        Op::DynCall { .. } | Op::DynUnop { .. } => Some(Type::Dynamic),
        Op::Box { .. } | Op::Unbox { .. } | Op::Call { .. } => None,
        // The three forms of the explicit domain with a result write it; the
        // release has none (V11).
        Op::MemBlockAlloc { .. } | Op::MemBlockBorrow { .. } | Op::MemBlockRead { .. } => None,
        Op::StoreBox { .. } | Op::Print { .. } | Op::MemBlockRelease { .. } => None,
        // The list forms (V13): a new list and a read element are boxes, the
        // length is an `int`, a store and an append define nothing.
        Op::ListNew { .. } | Op::TupleNew { .. } | Op::ListGet { .. } => Some(Type::Dynamic),
        // A function value is a box of kind `AZVK_FUNCTION` (AZ-0066); the
        // new list of `list.map` and `list.filter` is a box, as `list.new`.
        Op::FnRef { .. } | Op::FnClosure { .. } => Some(Type::Function),
        // A captured value read from an environment is a box whose kind the
        // frontend does not know (AZ-0066, slice 2), or a function box when
        // the frontend typed its capture `function` (AZ-0185): unwritten,
        // the row gives `dynamic`, and R1 takes `function` written.
        Op::ClosureGet { .. } | Op::ErrTake => Some(Type::Dynamic),
        Op::ErrCode => Some(Type::Int),
        // The text of a value is a box of kind `AZVK_STR` (AZ-0161).
        Op::ValueText { .. } => Some(Type::Dynamic),
        // The services of a string (AZ-0164): a scalar value, a slice and a
        // repetition are string boxes; the length is an `int`.
        Op::StrGet { .. } | Op::StrSlice { .. } | Op::StrRepeat { .. } => Some(Type::Dynamic),
        Op::StrLen { .. } => Some(Type::Int),
        // The methods of a string (AZ-0171): `upper` answers a string box
        // and `split` a list box; `find` answers an `int`.
        Op::StrUpper { .. } | Op::StrSplit { .. } => Some(Type::Dynamic),
        Op::StrFind { .. } => Some(Type::Int),
        Op::StrOrd { .. } => Some(Type::Int),
        // The string of a code point and the hexadecimal of an int (AZ-0342)
        // are string boxes.
        Op::IntChr { .. } | Op::IntHex { .. } => Some(Type::Dynamic),
        // The conversions of the built-ins (AZ-0165): the keys of a dict, the
        // name of a kind, an `int` box and a `float` box are boxes.
        Op::DictKeys { .. }
        | Op::TypeName { .. }
        | Op::StrParseInt { .. }
        | Op::StrParseFloat { .. } => Some(Type::Dynamic),
        Op::ListMap { .. } | Op::ListFilter { .. } => Some(Type::Dynamic),
        Op::ListLen { .. } => Some(Type::Int),
        Op::ListSet { .. } | Op::ListAppend { .. } => None,
        // The dict forms (V13, AZ-0099 slice 4d): a new dict and a read value
        // are boxes, the length is an `int`, the membership is a `bool`, and
        // a store defines nothing.
        Op::DictNew { .. } | Op::DictGet { .. } => Some(Type::Dynamic),
        Op::DictLen { .. } => Some(Type::Int),
        Op::DictHas { .. } => Some(Type::Bool),
        Op::DictSet { .. } => None,
        // The class forms (AZ-0158, V16 f): a class object, an instance, a
        // read attribute and the result of a method are boxes; a store
        // defines nothing.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceCall { .. } => Some(Type::Dynamic),
        Op::InstanceSet { .. } => None,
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
/// of T3; a typed operation never consumes a `dynamic` value, with two
/// exceptions, each a proved fact of the module: an operand of the six
/// comparisons of strings `seq` to `sge` may be `dynamic` when the string
/// analysis proves that value a string box on every edge
/// (`strings::ModuleStrings`), and an argument of a parameter of type `str`
/// may be `dynamic` under the same proof (AZ-0140); both are refused
/// otherwise; a slot receives a box.
fn operand_types(
    module: &Module,
    facts: &FnFacts,
    strings: &crate::strings::ModuleStrings<'_>,
) -> Result<(), VerifierError> {
    // The string analysis of the function, under what its callees return.
    let plan = strings.plan(facts.function);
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
                        let holds = matches!(actual, Type::Union(members) if members.contains(member))
                            // AZ-0099, slice 4c: an element read from a list is
                            // `dynamic`; the lowering checks its kind through R16.
                            || (matches!(actual, Type::Dynamic)
                                && matches!(member, Type::Int | Type::Float | Type::Bool));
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
                // The six comparisons of strings: a `str` on either operand,
                // or a `dynamic` the string analysis of the function proves a
                // string box on every edge (AZ-0140; `string_comparison_operand`).
                Op::Binary {
                    op:
                        BinaryOp::SEq
                        | BinaryOp::SNe
                        | BinaryOp::SLt
                        | BinaryOp::SLe
                        | BinaryOp::SGt
                        | BinaryOp::SGe,
                    lhs,
                    rhs,
                } => {
                    for u in [
                        Use::numbered(lhs, "operand", 1),
                        Use::numbered(rhs, "operand", 2),
                    ] {
                        let Some(actual) = facts.type_of(u.value) else {
                            continue;
                        };
                        if !string_comparison_operand(actual) {
                            let message = format!(
                                "{name} needs str or dynamic for {} and got {actual}",
                                u.named()
                            );
                            return Err(failure(V2, position.clone(), message));
                        }
                        if matches!(actual, Type::Dynamic) {
                            if plan.is_string_box(u.value) {
                                continue;
                            }
                            let message = format!(
                                "{name} needs a string box for {}: {} is dynamic, {}; \
                                 a dynamic operand of a comparison of strings must be a \
                                 string box on every edge",
                                u.named(),
                                u.value.as_str(),
                                unproven_string(facts, plan, u.value)
                            );
                            return Err(failure(V2, position.clone(), message));
                        }
                    }
                }
                Op::Binary { op, lhs, rhs } => {
                    if let Some(expected) = binary_operand(*op) {
                        want(Use::numbered(lhs, "operand", 1), &expected)?;
                        want(Use::numbered(rhs, "operand", 2), &expected)?;
                    }
                }
                Op::Call { callee, args, .. } => {
                    let message = call_types(module, facts, callee, args, &instr.ty, plan);
                    if let Err(message) = message {
                        return Err(failure(V2, position, message));
                    }
                }
                Op::FnRef { callee } => {
                    if let Err(message) = fn_ref_types(module, callee) {
                        return Err(failure(V2, position, message));
                    }
                }
                // The environment of a `closure.get` is a `function` value
                // (AZ-0066, slice 2); the count and the function it names are
                // checked by V15 over the whole module.
                Op::ClosureGet { env, .. } => {
                    if let Some(actual) = facts.type_of(env)
                        && *actual != Type::Function
                    {
                        let message = format!(
                            "closure.get takes a function value for the closure and got {actual}"
                        );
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

/// V2 for a `fn.ref` (AZ-0066, slice 1): the callee is a function of the
/// module other than the module body, which has no dynamic entry (it takes
/// no arguments of a call and returns nothing), so the value names a
/// function a call through a value can reach. `Err` carries the message.
fn fn_ref_types(module: &Module, callee: &FnName) -> Result<(), String> {
    match module.functions.iter().find(|f| f.name == *callee) {
        Some(_) if callee.as_str() == "module" => {
            Err("fn.ref names @module, the module body, which has no dynamic entry".to_owned())
        }
        Some(_) => Ok(()),
        None => Err(format!(
            "fn.ref names {callee}, which is not a function of the module"
        )),
    }
}

/// V2 for a `call`: the callee is a function of the module, the arguments
/// match its parameters in number and in type, and the written result type
/// is its result type. A parameter of type `dynamic` receives a box: a bare
/// scalar is refused by name as a type error (VERIFY-49, F2) instead of
/// being boxed on the way to a service that refuses it at run time. A
/// parameter of type `str` receives a `dynamic` argument only when the
/// string analysis of the caller proves that value a string box on every
/// edge (AZ-0140): the callee reads the parameter as a string box, and a box
/// of another kind would reach R18 or R22 through a row the verifier
/// admitted. `Err` carries the message.
fn call_types(
    module: &Module,
    facts: &FnFacts,
    callee: &FnName,
    args: &[ValueId],
    written: &Option<Type>,
    plan: &crate::strings::StringPlan<'_>,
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
        if let Some(actual) = facts.type_of(arg) {
            // The one exception for a parameter of type `str`: a `dynamic`
            // argument proved a string box on every edge of this function.
            let built_string =
                *actual == Type::Dynamic && param.ty == Type::Str && plan.is_string_box(arg);
            // A box given to a scalar parameter (AZ-0066, TYPES-23): the
            // lowering of the call unboxes it through R16 at the call site, as
            // the dynamic entry of the callee binds a scalar parameter, so an
            // argument of another kind stops the program with the type error
            // of R16. A `str` parameter keeps the rule of the string analysis.
            let unboxed = *actual == Type::Dynamic
                && matches!(param.ty, Type::Int | Type::Float | Type::Bool);
            if !compatible(actual, &param.ty) && !built_string && !unboxed {
                if *actual == Type::Dynamic && param.ty == Type::Str {
                    return Err(format!(
                        "call needs str for argument {} and got dynamic: {} is dynamic, {}; a \
                         dynamic argument of a parameter annotated `str` must be a string box on \
                         every edge",
                        n + 1,
                        arg.as_str(),
                        unproven_string(facts, plan, arg)
                    ));
                }
                return Err(format!(
                    "call needs {} for argument {} and got {actual}",
                    param.ty,
                    n + 1
                ));
            }
            // A parameter of type `dynamic` is annotated `list` or `dict`
            // by the source (AZ-0099, slices 4c and 4d); the Typed IR keeps
            // no trace of which, so the text names both (VERIFY-52, P10). A
            // scalar passed there is a type
            // error. An owner or a reference is left to V12, which names the
            // boundary it does not cross. The lowering still boxes a scalar
            // handed to it alone (RTMEM-29), as its safety net.
            if param.ty == Type::Dynamic && !is_box(actual) && !actual.is_explicit() {
                return Err(format!(
                    "call passes {actual} for argument {} of {}, whose parameter is a box of a collection (`list` or `dict` in the \
                     source): expected list or dict, got {actual}",
                    n + 1,
                    target.name
                ));
            }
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
        // The catch target of a call (AZ-0157): a block of the same function
        // other than `entry` and `err`, without parameters.
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Op::Call {
                catch: Some(target),
                ..
            } = &instr.op
            {
                let position = at(&facts.function.name, block.label.as_str(), i);
                let Some(&t) = facts.labels.get(target.as_str()) else {
                    let message = format!(
                        "the catch target {target} of the call is not a block of {}",
                        facts.function.name
                    );
                    return Err(failure(V5, position, message));
                };
                if t == 0 || target.as_str() == "err" {
                    let which = if t == 0 { "entry" } else { "err" };
                    let message = format!(
                        "the catch target {target} of the call is the {which} block of {}",
                        facts.function.name
                    );
                    return Err(failure(V5, position, message));
                }
                let params = facts.function.blocks[t].params.len();
                if params != 0 {
                    let message = format!(
                        "the catch target {target} of the call takes {params} parameter(s) and must take none"
                    );
                    return Err(failure(V5, position, message));
                }
            }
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
        | Op::ErrTake
        // R51 returns a status (AZ-0161); R56 to R59 return one too (AZ-0165).
        | Op::ValueText { .. }
        // R52 to R55 return a status (AZ-0164): the refusal of another kind
        // and the errors of R18 take the error edge; R60 to R62 (AZ-0171)
        // return one too.
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrLen { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::StrSplit { .. }
        | Op::StrFind { .. }
        | Op::StrOrd { .. }
        | Op::IntChr { .. }
        | Op::IntHex { .. }
        | Op::DictKeys { .. }
        | Op::TypeName { .. }
        | Op::StrParseInt { .. }
        | Op::StrParseFloat { .. }
        | Op::Call { catch: None, .. }
        | Op::DynCall { .. }
        | Op::Print { .. }
        | Op::DynBinop { .. }
        | Op::DynUnop { .. } => true,
        // R20 returns a status: a failed allocation takes the error edge.
        Op::MemBlockAlloc { .. } => true,
        // The list services return a status (R23 to R27) and may fail; R45
        // returns one for a tuple (AZ-0159).
        Op::ListNew { .. }
        | Op::TupleNew { .. }
        | Op::ListLen { .. }
        | Op::ListGet { .. }
        | Op::ListSet { .. }
        | Op::ListAppend { .. }
        // The dict services return a status (R28 to R32) and may fail.
        | Op::DictNew { .. }
        | Op::DictLen { .. }
        | Op::DictGet { .. }
        | Op::DictSet { .. }
        | Op::DictHas { .. } => true,
        // R38 returns a status: a callback that is not callable, an error of
        // a call of the callback and a failed allocation take the error edge.
        Op::ListMap { .. } | Op::ListFilter { .. } => true,
        // R39 allocates on the managed heap (R38's errors and the error 15)
        // and R40 reads through a handle: both take the error edge.
        Op::FnClosure { .. } | Op::ClosureGet { .. } => true,
        // R46 to R50 return a status (AZ-0158): a failed creation, the code
        // 19 of a missing attribute and the errors of a constructor or of a
        // method take the error edge.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceSet { .. }
        | Op::InstanceCall { .. } => true,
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
        Terminator::Raise { .. }
            | Terminator::RaiseType { .. }
            | Terminator::RaiseUndefined { .. }
            | Terminator::RaiseErr { .. }
            | Terminator::RaiseValue { .. }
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

/// V6, the target of a guarded call (AZ-0157): the block a `call` names as
/// its catch target starts with `err.take`, optionally preceded by `err.code`
/// — the error stays pending there until one of the two reads it. A target
/// that is no block of the function is reported by V5.
fn catch_targets_start_with_a_take(function: &Function) -> Result<(), VerifierError> {
    for block in &function.blocks {
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Op::Call {
                catch: Some(target),
                ..
            } = &instr.op
                && let Some(dest) = function.blocks.iter().find(|b| b.label == *target)
            {
                let op_at = |n: usize| dest.instrs.get(n).map(|instr| &instr.op);
                let starts = matches!(op_at(0), Some(Op::ErrTake))
                    || (matches!(op_at(0), Some(Op::ErrCode))
                        && matches!(op_at(1), Some(Op::ErrTake)));
                if !starts {
                    let position = at(&function.name, block.label.as_str(), i);
                    let message = format!(
                        "the catch target {target} of the call in {} must start with err.take, optionally preceded by err.code",
                        function.name
                    );
                    return Err(failure(V6, position, message));
                }
            }
        }
    }
    Ok(())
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
        return catch_targets_start_with_a_take(function);
    };
    if error_block_is_bare(err) {
        return catch_targets_start_with_a_take(function);
    }
    catch_targets_start_with_a_take(function)?;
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
/// declares none of its own. The one exception (AZ-0199, the decision (554);
/// AZ-0140 on the return edge): an actual `dynamic` where the result is `str`
/// is admitted when the string analysis of the function proves the returned
/// value a string box.
fn return_and_entry(
    function: &Function,
    facts: &FnFacts,
    strings: &crate::strings::ModuleStrings<'_>,
) -> Result<(), VerifierError> {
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
    // The string analysis of the function, under what its callees return.
    let plan = strings.plan(function);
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
                // The one exception of a `ret` (AZ-0199, the decision (554);
                // AZ-0140 on the return edge): an actual `dynamic` where the
                // result is `str`, when the string analysis of the function
                // proves the returned value a string box.
                .filter(|actual| {
                    !(matches!(actual, Type::Dynamic)
                        && matches!(result, Type::Str)
                        && plan.is_string_box(value))
                        && !compatible(actual, result)
                })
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
                // The release of the explicit domain defines no value, as
                // `store.box` and `print`.
                let no_result = matches!(
                    instr.op,
                    Op::StoreBox { .. }
                        | Op::Print { .. }
                        | Op::MemBlockRelease { .. }
                        | Op::ListSet { .. }
                        | Op::ListAppend { .. }
                        | Op::DictSet { .. }
                        | Op::InstanceSet { .. }
                );
                if instr.result.is_none() && !no_result {
                    let message = format!("{name} defines no value and its row has one");
                    return Err(failure(R1, position, message));
                }
                let message = match &instr.op {
                    Op::StoreBox { .. }
                    | Op::Print { .. }
                    | Op::MemBlockRelease { .. }
                    | Op::ListSet { .. }
                    | Op::ListAppend { .. }
                    | Op::DictSet { .. }
                    | Op::InstanceSet { .. } => match (&instr.ty, &instr.result) {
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
                    Op::MemBlockAlloc { .. }
                    | Op::MemBlockBorrow { .. }
                    | Op::MemBlockRead { .. } => instr.ty.is_none().then(|| {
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
                    // A captured value read from an environment is a box
                    // whose kind the frontend does not know, or a function box
                    // when the frontend typed its capture `function`
                    // (AZ-0185, the decision (540)): its row takes the two
                    // types and no other.
                    Op::ClosureGet { .. } => match &instr.ty {
                        None | Some(Type::Dynamic | Type::Function) => None,
                        Some(written) => Some(format!(
                            "{name} writes the result type {written} and its row gives dynamic or function"
                        )),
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
            Type::Own { .. } | Type::Ref { .. } => Some(format!(
                "{ty} has {} as member {}; an owner or a reference of the explicit domain is never boxed (V12)",
                member,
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
                | Terminator::RaiseUndefined { loc, .. }
                | Terminator::RaiseErr { loc, .. }
                | Terminator::RaiseValue { loc, .. } => check_location(loc, position)?,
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

/// Why the string analysis does not prove `value`, a `dynamic` operand of
/// the six comparisons of strings, a string box: the definition of the value
/// and, for a block parameter, an edge that reaches it with a value that is
/// not one.
fn unproven_string(
    facts: &FnFacts,
    plan: &crate::strings::StringPlan<'_>,
    value: &ValueId,
) -> String {
    let function = facts.function;
    let Some(def) = facts.defs.get(value.as_str()) else {
        return format!("defined by nothing in {}", function.name);
    };
    match def.site {
        Site::Param(0) => format!("defined by a parameter of @{}", function.name.as_str()),
        Site::Param(b) => {
            let label = function.blocks[b].label.as_str();
            let Some(position) = function.blocks[b]
                .params
                .iter()
                .position(|param| param.name == *value)
            else {
                return format!("defined by the parameter of block {label}");
            };
            // The first edge into the block that passes the parameter a value
            // the analysis does not prove a string box (a `str` value is one
            // on its edge: the lowering boxes it there).
            for p in &facts.preds[b] {
                let from = &function.blocks[*p];
                let reaches = |target: &str| target == label;
                let edges: [Option<&[ValueId]>; 2] = match &from.term {
                    Terminator::Jump { target, args, .. } => {
                        [reaches(target.as_str()).then_some(args.as_slice()), None]
                    }
                    Terminator::Br {
                        then_edge,
                        else_edge,
                        ..
                    } => [
                        reaches(then_edge.target.as_str()).then_some(then_edge.args.as_slice()),
                        reaches(else_edge.target.as_str()).then_some(else_edge.args.as_slice()),
                    ],
                    _ => [None, None],
                };
                for args in edges.into_iter().flatten() {
                    if let Some(arg) = args.get(position)
                        && !plan.is_string_box(arg)
                        && facts.type_of(arg) != Some(&Type::Str)
                    {
                        return format!(
                            "defined by the parameter of block {label}, which an edge from block \
                             {} reaches with a value that is not a string box",
                            from.label.as_str()
                        );
                    }
                }
            }
            format!("defined by the parameter of block {label}, which no edge reaches")
        }
        Site::Instr(b, i) => {
            let instruction = &function.blocks[b].instrs[i];
            format!(
                "defined by `{}` at {}",
                op_name(&instruction.op),
                def.position
            )
        }
    }
}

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
                // A value of a union is a box every kind of whose members
                // R15 tests: admitted as a `dynamic` box is.
                Op::DynTruthy { operand: value } => takes(operand(value, 1), A_BOX, |ty| {
                    matches!(ty, Type::Dynamic)
                        || matches!(ty, Type::Union(members)
                            if members.iter().all(|member| is_scalar(member) || *member == Type::Function))
                })?,
                Op::KindTest { operand: value, .. }
                | Op::Print { operand: value }
                | Op::ValueText { operand: value }
                | Op::DictKeys { dict: value }
                | Op::TypeName { operand: value }
                | Op::StrParseInt { operand: value }
                | Op::StrParseFloat { operand: value }
                // The string of a code point and the hexadecimal of an int
                // (AZ-0342) take a box the service refuses by kind at run time.
                | Op::IntChr { operand: value }
                | Op::IntHex { operand: value }
                | Op::DynUnop { operand: value, .. } => takes(operand(value, 1), A_BOX, is_box)?,
                // The services of a string (AZ-0164) take a box for the
                // string; a stated kind of another managed kind is V14.
                Op::StrGet { string, .. }
                | Op::StrSlice { string, .. }
                | Op::StrLen { string }
                | Op::StrRepeat { string, .. }
                | Op::StrUpper { string } => {
                    takes(Use::new(string, "the string"), A_BOX, is_box)?;
                }
                // The methods of a string (AZ-0171) take a box for the
                // string and for the separator or the part.
                Op::StrSplit { string, separator } => {
                    takes(Use::new(string, "the string"), A_BOX, is_box)?;
                    takes(Use::new(separator, "the separator"), A_BOX, is_box)?;
                }
                Op::StrOrd { string } => {
                    takes(Use::new(string, "the string"), A_BOX, is_box)?;
                }
                Op::StrFind { string, needle } => {
                    takes(Use::new(string, "the string"), A_BOX, is_box)?;
                    takes(Use::new(needle, "the part"), A_BOX, is_box)?;
                }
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
            // `raise.err %c, %e`: the code is an `int`, the text a box.
            Terminator::RaiseErr { code, text, .. } => {
                if let Some(actual) = facts.type_of(code)
                    && !matches!(actual, Type::Int)
                {
                    let message = format!("raise.err takes int for the code and got {actual}");
                    return Err(failure(R5, position, message));
                }
                boxed(text, "the text")?;
            }
            // `raise.value %v`: the raised value is a box.
            Terminator::RaiseValue { value, .. } => boxed(value, "the value")?,
            _ => {}
        }
    }
    Ok(())
}

/// V17: see the constant. A declaration (a function without blocks) is not
/// the module body, carries no slot and is named by a mangled symbol of the
/// ABI; the forms that would give it a dynamic entry, or a closure body, in
/// this unit name none.
fn declarations(module: &Module) -> Result<(), VerifierError> {
    for function in &module.functions {
        if !function.blocks.is_empty() {
            continue;
        }
        let position = at_function(&function.name);
        if function.name.as_str() == "module" {
            let message = format!(
                "the declaration {}: the module body is a definition",
                function.name
            );
            return Err(failure(V17, position, message));
        }
        if !function.slots.is_empty() {
            let message = format!("the declaration {} carries a slot", function.name);
            return Err(failure(V17, position, message));
        }
        if !is_mangled_symbol(function.name.as_str()) {
            let message = format!(
                "the declaration {}: its name is not of the shape of the mangling of the ABI, {MANGLED_SHAPE}, where each <n> is the byte length in decimal of the escaped name that follows it",
                function.name
            );
            return Err(failure(V17, position, message));
        }
    }
    let is_declaration = |callee: &FnName| {
        module
            .functions
            .iter()
            .find(|function| function.name == *callee)
            .is_some_and(|function| function.blocks.is_empty())
    };
    for function in &module.functions {
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&function.name, block.label.as_str(), index);
                let message = match &instr.op {
                    Op::FnRef { callee } if is_declaration(callee) => Some(format!(
                        "fn.ref names the declaration {callee}: a function of another unit has no dynamic entry in this unit"
                    )),
                    Op::FnClosure { callee, .. } if is_declaration(callee) => Some(format!(
                        "fn.closure names the declaration {callee}: a function of another unit has no body in this unit"
                    )),
                    _ => None,
                };
                if let Some(message) = message {
                    return Err(failure(V17, position, message));
                }
            }
        }
    }
    for class in &module.classes {
        for (method, callee) in &class.methods {
            if is_declaration(callee) {
                let message = format!(
                    "the method {method} of the class {} names the declaration {callee}: a function of another unit has no dynamic entry in this unit",
                    class.name
                );
                return Err(failure(V17, format!("@{}", class.name.as_str()), message));
            }
        }
    }
    Ok(())
}

/// Whether `name` is of the shape [`MANGLED_SHAPE`]: the shape alone, as the
/// verifier does not know which unit defines the symbol, nor whether one
/// does.
fn is_mangled_symbol(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("azro_fn_") else {
        return false;
    };
    let Some((module, rest)) = escaped_part(rest) else {
        return false;
    };
    let Some(rest) = rest.strip_prefix('_') else {
        return false;
    };
    let Some((function, rest)) = escaped_part(rest) else {
        return false;
    };
    rest.is_empty() && is_escaped_name(module) && is_escaped_name(function)
}

/// The part that follows its length at the start of `rest` (a decimal `<n>`,
/// `_`, then the `<n>` bytes), and what follows it: `None` when `rest` does
/// not start with a length, when the length runs past the end of `rest` or
/// cuts a character of it.
fn escaped_part(rest: &str) -> Option<(&str, &str)> {
    let end = rest.find('_')?;
    let digits = &rest[..end];
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    let length: usize = digits.parse().ok()?;
    let after = &rest[end + 1..];
    if !after.is_char_boundary(length) {
        return None;
    }
    Some(after.split_at(length))
}

/// Whether `part` is a name as `abi::escape_name` writes one: ASCII letters
/// and digits, and any other byte as `_`, two lowercase hex digits and `_`.
fn is_escaped_name(part: &str) -> bool {
    let bytes = part.as_bytes();
    let mut index = 0;
    while let Some(&byte) = bytes.get(index) {
        if byte.is_ascii_alphanumeric() {
            index += 1;
            continue;
        }
        let Some(group) = bytes.get(index + 1..index + 4) else {
            return false;
        };
        let hex = |digit: &u8| matches!(digit, b'0'..=b'9' | b'a'..=b'f');
        if byte != b'_' || group[2] != b'_' || !hex(&group[0]) || !hex(&group[1]) {
            return false;
        }
        index += 4;
    }
    true
}

/// R6: the first block is named `entry`; a label is a non-empty name; a
/// block named `err` has no parameters, no instruction and the terminator
/// `ret_err`; a function that has a block named `err` has a raising
/// instruction or a `raise` terminator; the module body `@module` has the
/// result type `none` (section 5, line 237). A function without blocks is a
/// declaration (V17), which these rules do not concern: they read blocks.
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
            continue;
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

/// V11 (AZ-0145, slice 1): the structural rule of each form of the explicit
/// domain. `mem.block.alloc %v, align A -> own<T, A>` takes a `T` and writes
/// `own<T, A>` with the alignment of the instruction, a power of two of at
/// least 8; `mem.block.borrow %o -> ref<T>` takes an `own<T, A>`; `mem.block.read
/// %p -> T` takes an `own<T, A>` or a `ref<T>`; `mem.block.release %o` takes an
/// `own<T, A>`. `T` is `int` or `float`: an element type with a release at any
/// depth (`rooted<T>`, another `own`, `in_arena<T>`), and every other type, is
/// refused here. A written type the row does not give is refused (R1 reports
/// a missing one first).
fn explicit_forms(facts: &FnFacts) -> Result<(), VerifierError> {
    for block in &facts.function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            let position = at(&facts.function.name, block.label.as_str(), index);
            let name = op_name(&instr.op);
            let written = instr.ty.as_ref();
            let operand = |value: &ValueId| facts.type_of(value).cloned();
            match &instr.op {
                Op::MemBlockAlloc { value, align } => {
                    let Some(Type::Own {
                        element,
                        align: written_align,
                    }) = written
                    else {
                        let got = written.map_or("no result type".to_owned(), ToString::to_string);
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} writes {got}; its row gives own<T, A>"),
                        ));
                    };
                    if !is_block_align(*align) {
                        return Err(failure(
                            V11,
                            position,
                            format!(
                                "{name} with the alignment {align}: not a power of two of at least {BLOCK_ALIGN}"
                            ),
                        ));
                    }
                    if written_align != align {
                        return Err(failure(
                            V11,
                            position,
                            format!(
                                "{name} writes the alignment {written_align} and the instruction aligns to {align}"
                            ),
                        ));
                    }
                    if !is_block_element(element) {
                        return Err(failure(
                            V11,
                            position,
                            format!(
                                "{name} of {element}: the element type has a release at any depth or is not a scalar of 8 bytes; the first slice admits int and float"
                            ),
                        ));
                    }
                    if let Some(actual) = operand(value)
                        && actual != **element
                    {
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} needs {element} for operand 1 and got {actual}"),
                        ));
                    }
                }
                Op::MemBlockBorrow { owner } => {
                    let Some(Type::Ref { element }) = written else {
                        let got = written.map_or("no result type".to_owned(), ToString::to_string);
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} writes {got}; its row gives ref<T>"),
                        ));
                    };
                    if !is_block_element(element) {
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} of {element}: the first slice admits int and float"),
                        ));
                    }
                    match operand(owner) {
                        Some(Type::Own {
                            element: actual, ..
                        }) if &actual == element => {}
                        Some(actual) => {
                            return Err(failure(
                                V11,
                                position,
                                format!(
                                    "{name} needs own<{element}, A> for operand 1 and got {actual}"
                                ),
                            ));
                        }
                        None => {}
                    }
                }
                Op::MemBlockRead { pointer } => {
                    let Some(element) = written else {
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} writes no result type; its row requires one after ->"),
                        ));
                    };
                    if !is_block_element(element) {
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} of {element}: the first slice admits int and float"),
                        ));
                    }
                    match operand(pointer) {
                        Some(Type::Own {
                            element: actual, ..
                        }) if *actual == *element => {}
                        Some(Type::Ref { element: actual }) if *actual == *element => {}
                        Some(actual) => {
                            return Err(failure(
                                V11,
                                position,
                                format!(
                                    "{name} needs own<{element}, A> or ref<{element}> for operand 1 and got {actual}"
                                ),
                            ));
                        }
                        None => {}
                    }
                }
                Op::MemBlockRelease { owner } => {
                    if let Some(actual) = operand(owner)
                        && !matches!(actual, Type::Own { .. })
                    {
                        return Err(failure(
                            V11,
                            position,
                            format!("{name} needs an own<T, A> for operand 1 and got {actual}"),
                        ));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// V12 (AZ-0145, slice 1): a value of `own<T, A>` or `ref<T>` stays in its
/// function and never becomes a box. It reaches no `box`, `store.box`,
/// `kind.test`, `truthy`, `unbox`, no typed or dynamic operation, no `print`,
/// no argument of a `call`, no function parameter or result and no `ret`;
/// across an edge it goes to a block parameter of the same type. The four
/// forms of the explicit domain are the only instructions that read it.
fn explicit_values(module: &Module, facts: &[FnFacts]) -> Result<(), VerifierError> {
    for (function, facts) in module.functions.iter().zip(facts) {
        let entry_label = function
            .blocks
            .first()
            .map_or("entry", |block| block.label.as_str());
        for param in &function.params {
            if param.ty.is_explicit() {
                return Err(failure(
                    V12,
                    at_block(&function.name, entry_label),
                    format!(
                        "the parameter {} of {} has the type {}: an owner or a reference of the explicit domain does not cross a function boundary",
                        param.name, function.name, param.ty
                    ),
                ));
            }
        }
        if function.result.is_explicit() {
            return Err(failure(
                V12,
                at_function(&function.name),
                format!(
                    "{} returns {}: an owner or a reference of the explicit domain does not cross a function boundary",
                    function.name, function.result
                ),
            ));
        }
        let params_of = |label: &str| -> &[Param] {
            function
                .blocks
                .iter()
                .find(|block| block.label.as_str() == label)
                .map_or(&[], |block| block.params.as_slice())
        };
        for block in &function.blocks {
            let label = block.label.as_str();
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&function.name, label, index);
                let name = op_name(&instr.op);
                if matches!(
                    instr.op,
                    Op::MemBlockAlloc { .. }
                        | Op::MemBlockBorrow { .. }
                        | Op::MemBlockRead { .. }
                        | Op::MemBlockRelease { .. }
                ) {
                    continue;
                }
                for u in op_uses(&instr.op) {
                    if let Some(actual) = facts.type_of(u.value)
                        && actual.is_explicit()
                    {
                        return Err(failure(
                            V12,
                            position,
                            format!(
                                "{name} takes no owner or reference of the explicit domain for {} and got {actual}",
                                u.named()
                            ),
                        ));
                    }
                }
            }
            let index = block.instrs.len();
            let position = at(&function.name, label, index);
            // V12 for the arguments of an edge: a value of the explicit domain
            // goes to a block parameter of the same type, never to a parameter
            // typed `dynamic` or a union, which the compatibility of T3 alone
            // would admit.
            let edge = |args: &[ValueId],
                        params: &[Param],
                        what: &str|
             -> Result<(), VerifierError> {
                for (arg, param) in args.iter().zip(params) {
                    if let Some(actual) = facts.type_of(arg)
                        && actual.is_explicit()
                        && &param.ty != actual
                    {
                        return Err(failure(
                            V12,
                            position.clone(),
                            format!(
                                "{what} passes {actual} to the parameter {} of the target block, which takes {}",
                                param.name, param.ty
                            ),
                        ));
                    }
                }
                Ok(())
            };
            match &block.term {
                Terminator::Ret {
                    value: Some(value), ..
                } => {
                    if let Some(actual) = facts.type_of(value)
                        && actual.is_explicit()
                    {
                        return Err(failure(
                            V12,
                            position,
                            format!(
                                "ret returns {actual}: an owner or a reference of the explicit domain does not leave its function"
                            ),
                        ));
                    }
                }
                Terminator::Jump { target, args, .. } => {
                    edge(args, params_of(target.as_str()), "jump")?;
                }
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => {
                    edge(&then_edge.args, params_of(then_edge.target.as_str()), "br")?;
                    edge(&else_edge.args, params_of(else_edge.target.as_str()), "br")?;
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// V13 (AZ-0099, slice 4b): the five list forms take a box for the list,
/// for every element of a `list.new` and for the value of a `list.set` or a
/// `list.append`; the index of a `list.get` or a `list.set` is an `int` or a
/// box, which the lowering checks through R16 unless it is an `int`. The
/// five dict forms (slice 4d) take a box for the dict, for every key and for
/// every value, and a `dict.new` takes as many values as keys. An owner or a
/// reference of the explicit domain never reaches them (V12 covers that
/// through the uses).
fn list_forms(facts: &FnFacts) -> Result<(), VerifierError> {
    let takes_box =
        |facts: &FnFacts, u: Use<'_>, name: &str, position: &str| -> Result<(), VerifierError> {
            match facts.type_of(u.value) {
                Some(actual) if !is_box(actual) => Err(failure(
                    V13,
                    position.to_owned(),
                    format!("{name} takes a box for {} and got {actual}", u.named()),
                )),
                _ => Ok(()),
            }
        };
    for block in &facts.function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            let position = at(&facts.function.name, block.label.as_str(), index);
            let name = op_name(&instr.op);
            match &instr.op {
                Op::ListNew { elements } | Op::TupleNew { elements } => {
                    for (n, element) in elements.iter().enumerate() {
                        takes_box(
                            facts,
                            Use::numbered(element, "element", n + 1),
                            &name,
                            &position,
                        )?;
                    }
                }
                Op::ListLen { list } => {
                    takes_box(facts, Use::new(list, "the list"), &name, &position)?;
                }
                Op::ListGet { list, index } => {
                    takes_box(facts, Use::new(list, "the list"), &name, &position)?;
                    takes_index(facts, index, &name, &position)?;
                }
                Op::ListSet { list, index, value } => {
                    takes_box(facts, Use::new(list, "the list"), &name, &position)?;
                    takes_index(facts, index, &name, &position)?;
                    takes_box(facts, Use::numbered(value, "operand", 2), &name, &position)?;
                }
                Op::ListAppend { list, value } => {
                    takes_box(facts, Use::new(list, "the list"), &name, &position)?;
                    takes_box(facts, Use::numbered(value, "operand", 1), &name, &position)?;
                }
                // The services of a string (AZ-0164): a box for the string, an
                // `int` or a box for the index, the bounds, the step and the
                // count, each checked through R16 by the lowering unless it is
                // an `int`.
                Op::StrGet { string, index } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                    takes_index(facts, index, &name, &position)?;
                }
                Op::StrLen { string } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                }
                Op::StrRepeat { string, count } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                    takes_index(facts, count, &name, &position)?;
                }
                Op::StrUpper { string } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                }
                Op::StrSplit { string, separator } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                    takes_box(
                        facts,
                        Use::new(separator, "the separator"),
                        &name,
                        &position,
                    )?;
                }
                Op::StrOrd { string } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                }
                // The string of a code point and the hexadecimal of an int
                // (AZ-0342) take a box of any kind the IR states.
                Op::IntChr { operand } | Op::IntHex { operand } => {
                    takes_box(facts, Use::new(operand, "the operand"), &name, &position)?;
                }
                Op::StrFind { string, needle } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                    takes_box(facts, Use::new(needle, "the part"), &name, &position)?;
                }
                Op::StrSlice {
                    string,
                    start,
                    stop,
                    step,
                } => {
                    takes_box(facts, Use::new(string, "the string"), &name, &position)?;
                    for bound in [start, stop, step] {
                        takes_index(facts, bound, &name, &position)?;
                    }
                }
                // AZ-0066: the callback of `list.map` and `list.filter` is a
                // box (a `function` value is one); a scalar is refused here,
                // before the service could refuse it at run time.
                Op::ListMap { list, callback } | Op::ListFilter { list, callback } => {
                    takes_box(facts, Use::new(list, "the list"), &name, &position)?;
                    takes_box(facts, Use::new(callback, "the callback"), &name, &position)?;
                }
                Op::DictNew { keys, values } => {
                    if keys.len() != values.len() {
                        return Err(failure(
                            V13,
                            position,
                            format!(
                                "{name} takes as many values as keys and got {} key(s) and {} value(s)",
                                keys.len(),
                                values.len()
                            ),
                        ));
                    }
                    for (n, key) in keys.iter().enumerate() {
                        takes_box(facts, Use::numbered(key, "key", n + 1), &name, &position)?;
                    }
                    for (n, value) in values.iter().enumerate() {
                        takes_box(
                            facts,
                            Use::numbered(value, "value", n + 1),
                            &name,
                            &position,
                        )?;
                    }
                }
                Op::DictLen { dict } => {
                    takes_box(facts, Use::new(dict, "the dict"), &name, &position)?;
                }
                Op::DictGet { dict, key } | Op::DictHas { dict, key } => {
                    takes_box(facts, Use::new(dict, "the dict"), &name, &position)?;
                    takes_box(facts, Use::numbered(key, "key", 1), &name, &position)?;
                }
                Op::DictSet { dict, key, value } => {
                    takes_box(facts, Use::new(dict, "the dict"), &name, &position)?;
                    takes_box(facts, Use::numbered(key, "key", 1), &name, &position)?;
                    takes_box(facts, Use::numbered(value, "operand", 2), &name, &position)?;
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// V13 for the index of a `list.get` or a `list.set`: an `int`, which the
/// lowering takes as it is, or a box, which the lowering checks through R16
/// before the service. A `bool` is neither: the lowering would refuse it as
/// an internal error, so the verifier refuses it here (C2 of VERIFY-41); the
/// translation boxes any index that is not an `int` or a box.
fn takes_index(
    facts: &FnFacts,
    index: &ValueId,
    name: &str,
    position: &str,
) -> Result<(), VerifierError> {
    match facts.type_of(index) {
        Some(Type::Int) => Ok(()),
        Some(actual) if is_box(actual) => Ok(()),
        Some(actual) => Err(failure(
            V13,
            position.to_owned(),
            format!("{name} takes int or a box for operand 1 and got {actual}"),
        )),
        None => Ok(()),
    }
}

/// V14: the object of a collection form or of an instance form is a box
/// whose kind the instruction that defines it may state
/// (`kinds::produced_kind`). A list form refuses a `dict.new` result and a
/// dict form refuses a `list.new` result; no collection form takes a stated
/// class or instance box (AZ-0158); `instance.new`, `instance.get` and
/// `instance.set` take no box of another stated managed kind (V16 e) and a
/// call alone takes any box (AZ-0358). A value defined by any other
/// instruction, or a parameter, states no kind and is admitted.
fn managed_kinds(facts: &FnFacts) -> Result<(), VerifierError> {
    for block in &facts.function.blocks {
        for (index, instr) in block.instrs.iter().enumerate() {
            let position = at(&facts.function.name, block.label.as_str(), index);
            let name = op_name(&instr.op);
            // Each operand with the kinds it admits and its role in a refusal.
            let operands: Vec<(&ValueId, &[Kind], &str)> = match &instr.op {
                Op::ListNew { .. } | Op::TupleNew { .. } | Op::DictNew { .. } => continue,
                // A tuple box is read as a list is (AZ-0159): `list.len` and
                // `list.get` admit it; the forms that change a list refuse it.
                Op::ListLen { list } | Op::ListGet { list, .. } => {
                    vec![(list, &[Kind::List, Kind::Tuple][..], "the list")]
                }
                // The services of a string (AZ-0164) take no list, dict,
                // class or instance box the IR states; an operand of unstated
                // kind is admitted, as the list forms admit it. The methods
                // of a string (AZ-0171) take a string box for the separator
                // and for the part too.
                Op::StrGet { string, .. }
                | Op::StrSlice { string, .. }
                | Op::StrLen { string }
                | Op::StrRepeat { string, .. }
                | Op::StrUpper { string } => vec![(string, &[Kind::Str][..], "the string")],
                Op::StrSplit { string, separator } => vec![
                    (string, &[Kind::Str][..], "the string"),
                    (separator, &[Kind::Str][..], "the separator"),
                ],
                Op::StrOrd { string } => vec![(string, &[Kind::Str][..], "the string")],
                Op::StrFind { string, needle } => vec![
                    (string, &[Kind::Str][..], "the string"),
                    (needle, &[Kind::Str][..], "the part"),
                ],
                Op::ListAppend { list, .. }
                | Op::ListMap { list, .. }
                | Op::ListFilter { list, .. } => vec![(list, &[Kind::List][..], "the list")],
                Op::ListSet { list, .. } => vec![(list, &[Kind::List][..], "the list")],
                Op::DictLen { dict } | Op::DictGet { dict, .. } | Op::DictHas { dict, .. } => {
                    vec![(dict, &[Kind::Dict][..], "the dict")]
                }
                Op::DictSet { dict, .. } => vec![(dict, &[Kind::Dict][..], "the dict")],
                // The class forms (V16 e, AZ-0158): the object must be a class
                // for a creation and an instance for a get and a set; a box of
                // another stated managed kind is refused. A call alone takes
                // any box (AZ-0358): its result is dynamic and R50 raises the
                // error 19 at run time for a kind that holds no such method.
                Op::InstanceNew { class, .. } => vec![(class, &[Kind::Class][..], "the class")],
                Op::InstanceGet { instance, .. } | Op::InstanceSet { instance, .. } => {
                    vec![(instance, &[Kind::Instance][..], "the instance")]
                }
                _ => continue,
            };
            for (object, wants, role) in operands {
                let Some(definition) = facts.defs.get(object.as_str()) else {
                    continue;
                };
                let Site::Instr(b, i) = definition.site else {
                    continue;
                };
                let Some(produced) = facts.function.blocks[b].instrs.get(i) else {
                    continue;
                };
                let Some(kind) = crate::kinds::produced_kind(&produced.op) else {
                    continue;
                };
                // A stated kind is admitted by a form of that kind alone (a list
                // form admits a tuple box where the tuple slice says so): a
                // collection form takes no class or instance box, and an
                // instance form other than a call takes no box of another
                // stated managed kind.
                if !wants.contains(&kind) {
                    let article = |of: Kind| if of == Kind::Instance { "an" } else { "a" };
                    return Err(failure(
                        V14,
                        position.clone(),
                        format!(
                            "{name} takes {} {} for {role} and got {} {} box: {object} is defined by {}",
                            article(wants[0]),
                            crate::kinds::kind_name(wants[0]),
                            article(kind),
                            crate::kinds::kind_name(kind),
                            op_name(&produced.op)
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// V16: see the constant. `Err` carries the message of the first refusal.
fn class_forms(module: &Module, facts: &[FnFacts]) -> Result<(), VerifierError> {
    // (a) The classes of the module: a unique name, a base that is another
    // class declared before it, and no class its own ancestor. A base
    // declared after the class it bases would read a shape not yet known.
    for (index, class) in module.classes.iter().enumerate() {
        if module.classes[..index]
            .iter()
            .any(|other| other.name == class.name)
        {
            return Err(failure(
                V16,
                format!("@{}", class.name.as_str()),
                format!("the class {} is declared twice in the module", class.name),
            ));
        }
        match &class.base {
            None => {}
            Some(base) if *base == class.name => {
                return Err(failure(
                    V16,
                    format!("@{}", class.name.as_str()),
                    format!("the class {} names itself as its base", class.name),
                ));
            }
            Some(base) => {
                let declared_before = module.classes[..index]
                    .iter()
                    .any(|other| other.name == *base);
                if !declared_before {
                    return Err(failure(
                        V16,
                        format!("@{}", class.name.as_str()),
                        format!(
                            "the base {} of the class {} is not a class of the module declared before it",
                            base, class.name
                        ),
                    ));
                }
            }
        }
        // (b) The fields: a unique name in the class.
        for (n, field) in class.fields.iter().enumerate() {
            if class.fields[..n].iter().any(|other| other == field) {
                return Err(failure(
                    V16,
                    format!("@{}", class.name.as_str()),
                    format!(
                        "the field {field} of the class {} is declared twice",
                        class.name
                    ),
                ));
            }
        }
        // (b) The methods: a function of the module other than the module
        // body, whose first parameter is `dynamic` (the instance), and a
        // method name unique in the class.
        for (n, (method, function)) in class.methods.iter().enumerate() {
            if class.methods[..n].iter().any(|(other, _)| other == method) {
                return Err(failure(
                    V16,
                    format!("@{}", class.name.as_str()),
                    format!(
                        "the method {method} of the class {} is declared twice",
                        class.name
                    ),
                ));
            }
            let target = module.functions.iter().find(|f| f.name == *function);
            let message = match target {
                None => Some(format!(
                    "the method {method} of the class {} names {function}, which is not a function of the module",
                    class.name
                )),
                Some(_) if function.as_str() == "module" => Some(format!(
                    "the method {method} of the class {} names @module, the module body",
                    class.name
                )),
                Some(target) => match target.params.first() {
                    None => Some(format!(
                        "the method {method} of the class {} names {function}, which has no parameter for its instance",
                        class.name
                    )),
                    Some(instance) if instance.ty != Type::Dynamic => Some(format!(
                        "the method {method} of the class {} names {function}, whose first parameter {} is {} and not the instance of type dynamic",
                        class.name, instance.name, instance.ty
                    )),
                    Some(_) => None,
                },
            };
            if let Some(message) = message {
                return Err(failure(V16, format!("@{}", class.name.as_str()), message));
            }
        }
    }
    for (function, facts) in module.functions.iter().zip(facts) {
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&function.name, block.label.as_str(), index);
                let name = op_name(&instr.op);
                // (d) Every operand of an instance form is a box; a base is
                // a box or nothing.
                let takes_box = |u: Use<'_>, what: &str| -> Result<(), VerifierError> {
                    match facts.type_of(u.value) {
                        Some(actual) if !is_box(actual) => Err(failure(
                            V16,
                            position.clone(),
                            format!("{what} takes a box for {} and got {actual}", u.named()),
                        )),
                        _ => Ok(()),
                    }
                };
                match &instr.op {
                    // (c) A `class.new` names a class of the module.
                    Op::ClassNew { class, base } => {
                        if module.class(class).is_none() {
                            return Err(failure(
                                V16,
                                position,
                                format!(
                                    "class.new names {class}, which is not a class of the module"
                                ),
                            ));
                        }
                        if let Some(base) = base {
                            takes_box(Use::new(base, "the base"), &name)?;
                        }
                    }
                    Op::InstanceNew { class, args } => {
                        takes_box(Use::new(class, "the class"), &name)?;
                        for (n, arg) in args.iter().enumerate() {
                            takes_box(Use::numbered(arg, "argument", n + 1), &name)?;
                        }
                    }
                    Op::InstanceGet {
                        instance,
                        name: attribute,
                    } => {
                        takes_box(Use::new(instance, "the instance"), &name)?;
                        if attribute.is_empty() {
                            return Err(failure(
                                V16,
                                position,
                                format!("{name} takes a name that is not empty"),
                            ));
                        }
                    }
                    Op::InstanceSet {
                        instance,
                        name: attribute,
                        value,
                    } => {
                        takes_box(Use::new(instance, "the instance"), &name)?;
                        takes_box(Use::numbered(value, "operand", 2), &name)?;
                        if attribute.is_empty() {
                            return Err(failure(
                                V16,
                                position,
                                format!("{name} takes a name that is not empty"),
                            ));
                        }
                    }
                    Op::InstanceCall {
                        instance,
                        name: method,
                        args,
                    } => {
                        takes_box(Use::new(instance, "the instance"), &name)?;
                        for (n, arg) in args.iter().enumerate() {
                            takes_box(Use::numbered(arg, "argument", n + 1), &name)?;
                        }
                        if method.is_empty() {
                            return Err(failure(
                                V16,
                                position,
                                format!("{name} takes a name that is not empty"),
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

/// V15: see the constant. `Err` carries the message of the first refusal.
fn closure_forms(module: &Module, facts: &[FnFacts]) -> Result<(), VerifierError> {
    // The count of captured values each lifted function receives, over the
    // whole module first: a `fn.ref` or a `call` that precedes a `fn.closure`
    // in textual order is refused like one that follows it.
    let mut counts: HashMap<&str, usize> = HashMap::new();
    // The closure of each lifted function: the results of the `fn.closure`
    // that names it, which alone are the environments of its calls. A closure
    // is known by the function that builds it and by the name of its result:
    // the value names restart in each function, so a closure one function
    // builds must not stand for the value of that name in another.
    let mut closures: HashMap<(&FnName, &ValueId), &str> = HashMap::new();
    for (function, instr) in module.functions.iter().flat_map(|function| {
        function
            .blocks
            .iter()
            .flat_map(move |block| block.instrs.iter().map(move |instr| (function, instr)))
    }) {
        if let Op::FnClosure { callee, captured } = &instr.op {
            let count = captured.len();
            if let Some(&known) = counts.get(callee.as_str())
                && known != count
            {
                return Err(failure(
                    V15,
                    at_function(&function.name),
                    format!(
                        "fn.closure captures {count} value(s) and another fn.closure of {callee} captures {known}"
                    ),
                ));
            }
            counts.insert(callee.as_str(), count);
            if let Some(result) = &instr.result {
                closures.insert((&function.name, result), callee.as_str());
            }
        }
    }
    for (function, facts) in module.functions.iter().zip(facts) {
        for block in &function.blocks {
            for (index, instr) in block.instrs.iter().enumerate() {
                let position = at(&function.name, block.label.as_str(), index);
                let name = op_name(&instr.op);
                match &instr.op {
                    Op::FnClosure { callee, captured } => {
                        let message = match module.functions.iter().find(|f| f.name == *callee) {
                            None => Some(format!(
                                "fn.closure names {callee}, which is not a function of the module"
                            )),
                            Some(_) if callee.as_str() == "module" => Some(
                                "fn.closure names @module, the module body, which takes no environment"
                                    .to_owned(),
                            ),
                            Some(target) => {
                                match target.params.first() {
                                    None => Some(format!(
                                        "fn.closure names {callee}, which has no parameter for its environment"
                                    )),
                                    Some(env) if env.ty != Type::Function => Some(format!(
                                        "fn.closure names {callee}, whose first parameter {} is {} and not the environment of type function",
                                        env.name, env.ty
                                    )),
                                    Some(_) => None,
                                }
                            }
                        };
                        if let Some(message) = message {
                            return Err(failure(V15, position, message));
                        }
                        // Every captured value is a box (V13): a scalar is
                        // refused here, before the service could read it.
                        for (n, value) in captured.iter().enumerate() {
                            if let Some(actual) = facts.type_of(value)
                                && !is_box(actual)
                            {
                                return Err(failure(
                                    V15,
                                    position.clone(),
                                    format!(
                                        "{name} takes a box for captured value {} and got {actual}",
                                        n + 1
                                    ),
                                ));
                            }
                        }
                    }
                    // A function a `fn.closure` names is reached through its
                    // environment alone: a function value of it without the
                    // environment is refused. A `call` is admitted: it hands
                    // the environment as its first argument (the guarded call
                    // of a lifted `try` body, AZ-0157), which V2 checks
                    // against the parameter `function` of the callee.
                    Op::FnRef { callee } if counts.contains_key(callee.as_str()) => {
                        return Err(failure(
                            V15,
                            position,
                            format!(
                                "{name} names {callee}, a function reached through the environment of a closure alone"
                            ),
                        ));
                    }
                    // A call of a function a `fn.closure` names takes, as its
                    // environment, a closure of that callee built in the
                    // calling function (AZ-0157): the closure of another lifted
                    // function, which V2 admits by its type `function` and R40
                    // reads within its count, is refused by the callee and the
                    // foreign environment; so is a first argument no
                    // `fn.closure` of the calling function builds, whatever a
                    // function of the module builds under that name.
                    Op::Call { callee, args, .. } if counts.contains_key(callee.as_str()) => {
                        let given = args
                            .first()
                            .map(ToString::to_string)
                            .unwrap_or_else(|| "nothing".to_owned());
                        match args
                            .first()
                            .and_then(|first| closures.get(&(&function.name, first)))
                            .copied()
                        {
                            Some(environment) if environment == callee.as_str() => {}
                            Some(foreign) => {
                                return Err(failure(
                                    V15,
                                    position,
                                    format!(
                                        "{name} of {callee} takes {given}, the closure of @{foreign}: a \
                                         function a fn.closure names is called with the closure that \
                                         names it alone"
                                    ),
                                ));
                            }
                            None => {
                                return Err(failure(
                                    V15,
                                    position,
                                    format!(
                                        "{name} of {callee} takes {given}, which no fn.closure of {} \
                                         builds: a function a fn.closure names is called with the \
                                         closure that names it alone",
                                        function.name
                                    ),
                                ));
                            }
                        }
                    }
                    Op::ClosureGet { env, index } => {
                        let count = match counts.get(function.name.as_str()) {
                            Some(count) => *count,
                            None => {
                                return Err(failure(
                                    V15,
                                    position,
                                    format!(
                                        "closure.get stands in {}, which no fn.closure of the module names",
                                        function.name
                                    ),
                                ));
                            }
                        };
                        if function
                            .params
                            .first()
                            .is_none_or(|param| param.name != *env)
                        {
                            return Err(failure(
                                V15,
                                position,
                                format!(
                                    "closure.get reads {env}, which is not the environment of {} (its first parameter)",
                                    function.name
                                ),
                            ));
                        }
                        if *index as usize >= count {
                            return Err(failure(
                                V15,
                                position,
                                format!(
                                    "closure.get reads the captured value {index} of {} and its environment holds {count}",
                                    function.name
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

#[cfg(test)]
mod tests {
    use super::{R1, verify_module};
    use crate::{
        Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc, Terminator,
        Type, ValueId,
    };

    fn v(name: &str) -> ValueId {
        ValueId::from(name)
    }

    fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: result.map(v),
            ty,
            op,
            loc: SourceLoc::new(1, 1),
        }
    }

    fn loc() -> SourceLoc {
        SourceLoc::new(1, 1)
    }

    fn entry(term: Terminator) -> Block {
        Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: Vec::new(),
            term,
        }
    }

    fn err() -> Block {
        Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        }
    }

    /// The module of a lifted function reading its first capture with the
    /// result type `written`, of the function the capture holds, and of the
    /// module body that creates the closure of a value of that function.
    fn module(written: Option<Type>) -> Module {
        let held = Function {
            name: FnName::from("<held>"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![entry(Terminator::Ret {
                value: None,
                loc: loc(),
            })],
        };
        let mut lifted = entry(Terminator::Ret {
            value: Some(v("n")),
            loc: loc(),
        });
        lifted.instrs = vec![ins(
            Some("n"),
            written,
            Op::ClosureGet {
                env: v("env"),
                index: 0,
            },
        )];
        let lifted = Function {
            name: FnName::from("<lambda L:C>"),
            params: vec![Param {
                name: v("env"),
                ty: Type::Function,
            }],
            result: Type::Dynamic,
            loc: None,
            slots: Vec::new(),
            blocks: vec![lifted, err()],
        };
        let mut body = entry(Terminator::Ret {
            value: None,
            loc: loc(),
        });
        body.instrs = vec![
            ins(
                Some("f"),
                Some(Type::Function),
                Op::FnRef {
                    callee: FnName::from("<held>"),
                },
            ),
            ins(
                Some("c"),
                Some(Type::Function),
                Op::FnClosure {
                    callee: FnName::from("<lambda L:C>"),
                    captured: vec![v("f")],
                },
            ),
        ];
        let body = Function {
            name: FnName::from("module"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![body, err()],
        };
        Module {
            classes: Vec::new(),
            name: "closure_get".to_owned(),
            slots: Vec::new(),
            functions: vec![held, lifted, body],
        }
    }

    /// R1 on `closure.get`: the row takes `dynamic`, which it gives when the
    /// type is not written, and `function`, the box of a capture the frontend
    /// typed as a function value (AZ-0185, the decision (540)); no other
    /// type.
    #[test]
    fn a_captured_value_is_read_as_dynamic_or_as_function() {
        for written in [None, Some(Type::Dynamic), Some(Type::Function)] {
            verify_module(&module(written.clone())).unwrap_or_else(|error| {
                panic!("the read written {written:?} is refused: {error:?}")
            });
        }
        let error =
            verify_module(&module(Some(Type::Int))).expect_err("the verifier refuses the module");
        assert_eq!(error.id, R1.0);
        assert_eq!(
            error.message,
            "closure.get writes the result type int and its row gives dynamic or function"
        );
        assert_eq!(error.position, "@<lambda L:C>/entry/0");
    }
}
