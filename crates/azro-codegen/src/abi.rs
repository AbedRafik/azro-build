//! The facts of the Runtime ABI v1 (`docs/architecture/RUNTIME_ABI.md`) the
//! backend lowers against: symbol names, box kinds, error codes, the field
//! indices of the thread state and the mangling of generated functions.
//!
//! No Inkwell type appears here: the numbers and names are the ABI's, and the
//! `llvm23-1` feature decides whether anything is emitted for them.
//!
//! The managed string (AZ-0099, slice 3) adds two services, R18 and R19, and
//! [`string_plan`]: the analysis, free of LLVM, that decides which
//! `dyn.binop Add` of a function the lowering builds as a concatenation and
//! which exits release the handles. The lowering follows the plan, so the
//! tests without LLVM bind it through the plan.

use std::collections::BTreeSet;

use azro_ir::{ErrorCode, Kind};

/// The one export of the generated object (4.2, 6.5).
pub const PROGRAM_ENTRY: &str = "azro_program_main";
/// The version marker of Section 7, referenced by the link step.
pub const ABI_VERSION_SYMBOL: &str = "azro_abi_version_1";
/// `(major << 16) | minor`, the value of `azro_abi_version_1` (7).
pub const ABI_VERSION_1: i32 = 65536;

/// R3, `print` of one value; also the print of a managed string, whose box
/// of kind `AZVK_STR` the service reads through its handle (rule M7).
pub const R3_PRINT_VALUE: &str = "azro_io_print_value";
/// R5, integer floor division.
pub const R5_FLOOR_DIV_I64: &str = "azro_num_floor_div_i64";
/// R6, integer remainder.
pub const R6_REM_I64: &str = "azro_num_rem_i64";
/// R7, raise an error the lowering detects itself.
pub const R7_RAISE: &str = "azro_err_raise";
/// R17, the lexicographic comparison of two static strings by their borrowed
/// pair of address and byte length: `-1`, 0 or 1 in an `i64`. The design of
/// the ABI lists its prototype in 6.2 and describes it in 6.3.
pub const R17_STR_CMP_STATIC: &str = "azro_str_cmp_static";
/// R18, the concatenation of two string values: `azro_status_t
/// azro_str_concat(azro_thread_t* ctx, const azro_value_t* a, const
/// azro_value_t* b, azro_value_t* out)`. Each operand is a box of kind
/// `AZVK_STR_STATIC` (its borrowed pair) or of kind `AZVK_STR` (a handle);
/// the service builds the result on the managed heap, roots it in a new
/// handle of the thread and writes its box `AZVK_STR` to `out` on `AZ_OK`.
/// It may collect, and raises the error 15 when the heap is exhausted, the
/// error 13 over the limit of 10,000,000 characters, and the error 14 on a
/// target without a managed heap.
pub const R18_STR_CONCAT: &str = "azro_str_concat";
/// R19, the release of a handle: `azro_status_t
/// azro_rt_release_handle(azro_thread_t* ctx, uint64_t handle)`. The slot the
/// handle names leaves the root structure; generated code calls it on every
/// exit of a function that built a string (rule M5). The handle that names no
/// slot ([`NO_HANDLE`]) releases nothing and returns `AZ_OK`.
pub const R19_RELEASE_HANDLE: &str = "azro_rt_release_handle";
/// The LLVM declaration of R18, as the lowering emits it (6.2).
pub const R18_DECLARE: &str = "declare i32 @azro_str_concat(ptr, ptr, ptr, ptr)";
/// The LLVM declaration of R19, as the lowering emits it (6.2).
pub const R19_DECLARE: &str = "declare i32 @azro_rt_release_handle(ptr, i64)";
/// R22, the comparison of two string boxes (AZ-0140): `int64_t
/// azro_str_cmp(azro_thread_t* ctx, const azro_value_t* a, const
/// azro_value_t* b)`. Each operand is a box of kind `AZVK_STR_STATIC` (its
/// borrowed pair) or of kind `AZVK_STR` (a handle), passed by address as R18
/// receives its operands; the service returns the order of the bytes of the
/// two strings, `-1`, 0 or 1, with the contract of R17: no status, no
/// allocation and no collection, a managed string read through its handle
/// at the call. The lowering calls it where at least one operand is a built
/// string, and compares no byte and no length itself (M7).
pub const R22_STR_CMP: &str = "azro_str_cmp";
/// The LLVM declaration of R22, as the lowering emits it (6.2).
pub const R22_DECLARE: &str = "declare i64 @azro_str_cmp(ptr, ptr, ptr)";
/// R16, the annotation check: `azro_status_t azro_err_type_check(azro_thread_t*
/// ctx, const azro_value_t* v, uint32_t kinds)`. Bit `k` of `kinds` is set for
/// each kind of box the annotation accepts; a box of another kind records the
/// code 8 with `expected <types>, got <type>` (6.3). The lowering of the list
/// (AZ-0099, slice 4b) calls it before R25 or R26 for an index whose type it
/// cannot prove an `int`, so the recorded text comes from the one service
/// that composes it.
pub const R16_ERR_TYPE_CHECK: &str = "azro_err_type_check";
/// The LLVM declaration of R16, as the lowering emits it (6.2).
pub const R16_DECLARE: &str = "declare i32 @azro_err_type_check(ptr, ptr, i32)";
/// The kinds R16 accepts for the index of a list: `AZVK_INT` alone (bit `k`
/// is set for the kind `k`, and `AZVK_INT` is 1).
pub const KINDS_INT: u32 = 1 << 1;
/// R23, the creation of a list: `azro_status_t azro_list_new(azro_thread_t*
/// ctx, uint64_t count, const azro_value_t* elements, azro_value_t* out)`.
/// Builds a list of the `count` element boxes on the managed heap, roots its
/// container in a new handle and writes the box `AZVK_LIST` to `out` on
/// `AZ_OK`. It may collect; it raises the error 13 over 1,000,000 elements,
/// the error 15 on an exhausted heap, the error 7 for an element it cannot
/// store and the error 14 on a target without a managed heap.
pub const R23_LIST_NEW: &str = "azro_list_new";
/// The LLVM declaration of R23, as the lowering emits it (6.2).
pub const R23_DECLARE: &str = "declare i32 @azro_list_new(ptr, i64, ptr, ptr)";
/// R24, the length of a list: `azro_status_t azro_list_len(azro_thread_t*
/// ctx, const azro_value_t* list, uint64_t* out)`. Allocates nothing and
/// never collects; the error 7 for a box that is no live list.
pub const R24_LIST_LEN: &str = "azro_list_len";
/// The LLVM declaration of R24, as the lowering emits it (6.2).
pub const R24_DECLARE: &str = "declare i32 @azro_list_len(ptr, ptr, ptr)";
/// R25, the read of an element: `azro_status_t azro_list_get(azro_thread_t*
/// ctx, const azro_value_t* list, int64_t index, azro_value_t* out)`. A
/// negative index counts from the end; out of range is the error 17 with the
/// text of the retired interpreter. An element that carries a handle comes
/// back under a new handle of the calling frame, released through R19.
pub const R25_LIST_GET: &str = "azro_list_get";
/// The LLVM declaration of R25, as the lowering emits it (6.2).
pub const R25_DECLARE: &str = "declare i32 @azro_list_get(ptr, ptr, i64, ptr)";
/// R26, the write of an element: `azro_status_t azro_list_set(azro_thread_t*
/// ctx, const azro_value_t* list, int64_t index, const azro_value_t* value)`.
/// Out of range is the error 17 and changes nothing.
pub const R26_LIST_SET: &str = "azro_list_set";
/// The LLVM declaration of R26, as the lowering emits it (6.2).
pub const R26_DECLARE: &str = "declare i32 @azro_list_set(ptr, ptr, i64, ptr)";
/// R27, the append of an element: `azro_status_t azro_list_append(azro_thread_t*
/// ctx, const azro_value_t* list, const azro_value_t* value)`. It may
/// allocate and collect when the list grows; the errors 13 and 15 leave the
/// list unchanged.
pub const R27_LIST_APPEND: &str = "azro_list_append";
/// The LLVM declaration of R27, as the lowering emits it (6.2).
pub const R27_DECLARE: &str = "declare i32 @azro_list_append(ptr, ptr, ptr)";
/// R20, the allocation of an explicit block (AZ-0145, slice 1):
/// `azro_status_t azro_mem_block_alloc(azro_thread_t* ctx, void** out,
/// int64_t size, int64_t align, int32_t allocator)`. It allocates `size`
/// bytes at a multiple of `align` through the host allocator (`0`, the only
/// one of the first slice), writes the address to `out` on `AZ_OK` only and
/// does not initialize the memory. It allocates host memory and creates no
/// managed object (M3). Its failures: the error 13 over `isize::MAX`, the
/// error 15 on an exhausted host memory, the error 14 for an argument it
/// does not admit, the error 7 for a panic caught in it.
pub const R20_MEM_BLOCK_ALLOC: &str = "azro_mem_block_alloc";
/// R21, the release of an explicit block (AZ-0145, slice 1): `void
/// azro_mem_block_release(azro_thread_t* ctx, void* address, int64_t size,
/// int64_t align, int32_t allocator)`. It returns the memory of one live
/// block to its allocator and frees nothing else; the layout is the one R20
/// allocated with, recomputed from the type. It returns no status: generated
/// code tests nothing after its call, as after R17.
pub const R21_MEM_BLOCK_RELEASE: &str = "azro_mem_block_release";
/// The LLVM declaration of R20, as the lowering emits it (6.2).
pub const R20_DECLARE: &str = "declare i32 @azro_mem_block_alloc(ptr, ptr, i64, i64, i32)";
/// The LLVM declaration of R21, as the lowering emits it (6.2).
pub const R21_DECLARE: &str = "declare void @azro_mem_block_release(ptr, ptr, i64, i64, i32)";
/// The host allocator, the only one the first slice of the explicit domain
/// admits: the allocator number `0` of R20 and R21.
pub const HOST_ALLOCATOR: i32 = 0;
/// The size in bytes of one element of an explicit block of the first slice:
/// `int` and `float` are 8 bytes.
pub const ELEMENT_SIZE: i64 = 8;
/// The handle that names no slot: the `payload` of a box of kind `AZVK_STR`
/// before the concatenation that fills it ran, and the value every handle
/// slot of a frame starts from, so that an exit releases nothing for a
/// concatenation a branch skipped.
pub const NO_HANDLE: u64 = 0;
/// The LLVM intrinsic of the floor of a `double`, for `fmod` and
/// `ffloor_div`: the modulo and the floor division of the interpreter floor
/// the quotient (`a - b * floor(a / b)`, `floor(a / b)`).
pub const LLVM_FLOOR_F64: &str = "llvm.floor.f64";
/// The LLVM intrinsic of the power of two `double`s, for `fpow`: the `powf`
/// of the interpreter. An intrinsic needs no service of the runtime.
pub const LLVM_POW_F64: &str = "llvm.pow.f64";

/// `AZ_OK` (6.1).
pub const AZ_OK: i32 = 0;
/// `AZVK_INVALID`: the all-zero box returned on an error return (4.1).
pub const AZVK_INVALID: u64 = 0;
/// Field indices of `%azro.thread` (5.2): `pending_error` at offset 0,
/// `call_depth` at 8, `max_call_depth` at 16.
pub const THREAD_PENDING_ERROR: u32 = 0;
pub const THREAD_CALL_DEPTH: u32 = 2;
pub const THREAD_MAX_CALL_DEPTH: u32 = 3;

/// The subset this backend lowers, as a sentence for diagnostics.
pub const SLICE_SUBSET: &str = "int and bool constants and bindings, a float constant as a double \
     (boxed and printed, also passed to and returned by a function, and bound as a value), \
     boxing into a box, \
     a str constant as its box, printed inside one expression or crossing a block edge or a \
     function boundary (a block parameter, a parameter, an argument or a returned value), \
     the null value as its box, print, wrapping int + - * & | ^ ~, the shifts << and >> of a \
     constant count in 0..=63, int // and % with their errors, the true division / (int / int \
     as a float, float / and float % with an int operand converted to a float) with its \
     division by zero and modulo by zero errors, \
     the float arithmetic + - * // ** with an int operand converted to a float (// floors its \
     quotient; ** on two ints is an int for a constant exponent of at least 0 and a float for a \
     negative one), the unary - of a float, the comparisons < <= > >= == != of floats with their \
     IEEE semantics (nan differs from everything, itself included), the conversion float(x) of \
     an int or of a string literal, \
     the augmented assignments += -= *= /= %= on numbers, \
     int, bool and str comparisons (two str values by the lexicographic order of their \
     UTF-8 bytes, a prefix less than its extension, through the comparison of two static strings, \
     and a built string with a static or a built one through the comparison of two string boxes), \
     the concatenation of two strings with + and += (each operand a static string or a managed \
     one; the result is a managed string behind a handle, it prints through print, is released \
     on every exit of the function and does not cross a function boundary), \
     the list literal, the index of a list (a negative index counts from the \
     end), the assignment to an index, `append` and `len` of a list (the list \
     lives on the managed heap behind a handle, prints as the retired \
     interpreter printed it and does not cross a function boundary), \
     the explicit memory domain inside a `mem explicit` function (own v = alloc int(v) or \
     alloc float(v) through R20, the shared borrow &v and the read *v or *r, release(v) through \
     R21, the owners released exactly once at the sites of the ownership analysis, under a drop \
     flag where a branch initialized them; a value of the domain does not cross a function \
     boundary, is never boxed and a loop is refused inside such a function), \
     truthiness of int and bool, not of a bool, calls and returns of static \
     int/float/bool/str/none functions, if, unless and the conditional expression, while, \
     until and repeat with break and continue (the branches and the loops lower as the \
     existing br and jump shapes), jump, br and the error return";

/// The prefix of the name of the private constant holding the bytes of a
/// string literal: `@azro.str.<n>`, numbered from 1 in the module, one per
/// distinct literal.
pub const STR_CONSTANT_PREFIX: &str = "azro.str.";
/// `AZVK_STR_STATIC` (3.3): the address of the first byte is in `payload`
/// and the byte length in bits 8 to 63 of `meta`, above the kind byte.
pub const STR_STATIC_LEN_SHIFT: u64 = 8;

/// The number of a kind of 3.3, in the ABI's numbering.
#[must_use]
pub const fn kind_code(kind: Kind) -> u64 {
    match kind {
        Kind::Invalid => 0,
        Kind::Int => 1,
        Kind::Float => 2,
        Kind::Bool => 3,
        Kind::StrStatic => 4,
        Kind::None => 5,
        Kind::List => 6,
        Kind::Dict => 7,
        Kind::Tuple => 8,
        Kind::Function => 9,
        Kind::NativeFunction => 10,
        Kind::Class => 11,
        Kind::Instance => 12,
        Kind::Ref => 16,
        Kind::Str => 17,
    }
}

/// The number of an error code of 6.1, in the ABI's numbering.
#[must_use]
pub const fn error_code(code: ErrorCode) -> i32 {
    match code {
        ErrorCode::DivByZero => 1,
        ErrorCode::IntDivOverflow => 2,
        ErrorCode::ModByZero => 3,
        ErrorCode::IntModOverflow => 4,
        ErrorCode::StackOverflow => 5,
        ErrorCode::Output => 6,
        ErrorCode::Internal => 7,
        ErrorCode::Type => 8,
        ErrorCode::Value => 9,
        ErrorCode::UndefinedName => 10,
        ErrorCode::NotCallable => 11,
        ErrorCode::WrongArgCount => 12,
        ErrorCode::SizeLimit => 13,
        ErrorCode::Unsupported => 14,
        // AZ-0145 (D-W7 a): the out-of-memory code of the managed heap is
        // the one of an exhausted host memory of the explicit domain (R20).
        ErrorCode::OutOfMemory => 15,
    }
}

/// The bytes of a name that are not ASCII letters or digits, each written as
/// `_` and two hex digits and `_`: `_` is `_5f_`, so no separator built from
/// `_` can be confused with a byte of a name.
#[must_use]
pub fn escape_name(name: &str) -> String {
    let mut escaped = String::with_capacity(name.len());
    for byte in name.bytes() {
        if byte.is_ascii_alphanumeric() {
            escaped.push(char::from(byte));
        } else {
            use std::fmt::Write as _;
            let _ = write!(escaped, "_{byte:02x}_");
        }
    }
    escaped
}

/// `azro_fn_<mangled module and function>` (7): the module name and the
/// function name, both escaped by [`escape_name`], each preceded by its
/// length in bytes, so that no separator built from `_` can be confused with
/// a byte of a name and the mangling is injective.
#[must_use]
pub fn mangle_function(module: &str, function: &str) -> String {
    let module = escape_name(module);
    let function = escape_name(function);
    format!(
        "azro_fn_{}_{}_{}_{}",
        module.len(),
        module,
        function.len(),
        function
    )
}

/// What a function does with strings of the managed heap, as the lowering
/// reads it from the Typed IR alone (the Typed IR has no concatenation row:
/// `+` on two strings is `dyn.binop Add` on two boxes, 4.11, and the lowering
/// builds it as the concatenation R18 when it knows both operands are
/// strings).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct StringPlan<'a> {
    /// The values a concatenation defines: each registers a handle, and the
    /// function releases every one of them on each of its exits.
    pub concatenations: BTreeSet<&'a str>,
    /// The values that may carry a handle: a concatenation result, or a block
    /// parameter one of them reaches through an edge. Such a value stays in
    /// its function: the lowering refuses it as an argument or a returned
    /// value, since the function releases the handle on its exit.
    pub managed: BTreeSet<&'a str>,
    /// The values that are boxes of a string, static (`AZVK_STR_STATIC`,
    /// the `box` of a `str`) or managed: the operands R18 admits.
    pub strings: BTreeSet<&'a str>,
    /// The blocks whose terminator exits the function (`ret`, `ret_err` or
    /// `raise`): each releases every handle the function registered.
    pub exits: BTreeSet<&'a str>,
}

/// The type a definition writes, as the verifier fixes it: the written
/// `-> T`, else the type of its row for the rows the plan reads.
fn definition_type(instruction: &azro_ir::Instruction) -> Option<azro_ir::Type> {
    instruction.ty.clone().or(match &instruction.op {
        azro_ir::Op::ConstStr(_) => Some(azro_ir::Type::Str),
        azro_ir::Op::DynBinop { .. } | azro_ir::Op::DynUnop { .. } => Some(azro_ir::Type::Dynamic),
        _ => None,
    })
}

/// The string plan of `function`: the fixpoint over its blocks of three rules.
/// A `box` of a `str` is a string box; a `dyn.binop Add` whose two operands
/// are string boxes is a concatenation, and its result is a string box that
/// may carry a handle; a block parameter is what the edges into its block
/// pass it. Every block whose terminator exits the function is an exit. The
/// plan is computed to a fixpoint because a loop header receives its own
/// parameter back through its back edge.
#[must_use]
pub fn string_plan(function: &azro_ir::Function) -> StringPlan<'_> {
    let by_label: std::collections::HashMap<&str, &azro_ir::Block> = function
        .blocks
        .iter()
        .map(|block| (block.label.as_str(), block))
        .collect();
    let types: std::collections::HashMap<&str, azro_ir::Type> = function
        .blocks
        .iter()
        .flat_map(|block| {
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
        })
        .collect();
    let mut plan = StringPlan::default();
    let mut changed = true;
    while changed {
        changed = false;
        for block in &function.blocks {
            for instruction in &block.instrs {
                let Some(id) = instruction.result.as_ref().map(azro_ir::ValueId::as_str) else {
                    continue;
                };
                match &instruction.op {
                    azro_ir::Op::Box { operand }
                        if types.get(operand.as_str()) == Some(&azro_ir::Type::Str) =>
                    {
                        changed |= plan.strings.insert(id);
                    }
                    azro_ir::Op::DynBinop {
                        op: azro_ir::OperatorCode::Add,
                        lhs,
                        rhs,
                    } if plan.strings.contains(lhs.as_str())
                        && plan.strings.contains(rhs.as_str()) =>
                    {
                        changed |= plan.strings.insert(id);
                        changed |= plan.managed.insert(id);
                        changed |= plan.concatenations.insert(id);
                    }
                    // The list forms (AZ-0099, slice 4b): a new list and a read
                    // element are boxes that may carry a handle.
                    azro_ir::Op::ListNew { .. } | azro_ir::Op::ListGet { .. } => {
                        changed |= plan.managed.insert(id);
                    }
                    _ => {}
                }
            }
            let edges: Vec<(&azro_ir::Label, &[azro_ir::ValueId])> = match &block.term {
                azro_ir::Terminator::Jump { target, args, .. } => vec![(target, args.as_slice())],
                azro_ir::Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => vec![
                    (&then_edge.target, then_edge.args.as_slice()),
                    (&else_edge.target, else_edge.args.as_slice()),
                ],
                azro_ir::Terminator::Ret { .. }
                | azro_ir::Terminator::RetErr
                | azro_ir::Terminator::Raise { .. } => {
                    changed |= plan.exits.insert(block.label.as_str());
                    Vec::new()
                }
                azro_ir::Terminator::RaiseType { .. }
                | azro_ir::Terminator::RaiseUndefined { .. } => Vec::new(),
            };
            for (target, args) in edges {
                let Some(target) = by_label.get(target.as_str()) else {
                    continue;
                };
                for (param, arg) in target.params.iter().zip(args) {
                    let (param, arg) = (param.name.as_str(), arg.as_str());
                    if plan.strings.contains(arg) {
                        changed |= plan.strings.insert(param);
                    }
                    if plan.managed.contains(arg) {
                        changed |= plan.managed.insert(param);
                    }
                }
            }
        }
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;
    use azro_ir::{Instruction, Terminator, ValueId};

    #[test]
    fn kinds_and_codes_follow_the_tables() {
        assert_eq!(kind_code(Kind::Invalid), 0);
        assert_eq!(kind_code(Kind::Int), 1);
        // `AZVK_FLOAT` (3.3): the kind the lowering writes above the bit
        // pattern of the double, which `azro_runtime::kind::FLOAT` names 2.
        assert_eq!(kind_code(Kind::Float), 2);
        assert_eq!(kind_code(Kind::Bool), 3);
        assert_eq!(kind_code(Kind::NativeFunction), 10);
        assert_eq!(kind_code(Kind::Str), 17);
        assert_eq!(error_code(ErrorCode::StackOverflow), 5);
        assert_eq!(error_code(ErrorCode::Unsupported), 14);
    }

    #[test]
    fn mangling_is_injective_and_ascii() {
        assert_eq!(escape_name("a_"), "a_5f_");
        assert_eq!(escape_name("main"), "main");
        assert_eq!(escape_name("a.b"), "a_2e_b");
        assert!(escape_name("é").starts_with("_c3_"));
        assert_eq!(mangle_function("arith", "add"), "azro_fn_5_arith_3_add");
        assert_ne!(mangle_function("a", "b_c"), mangle_function("a_b", "c"));
        assert_ne!(mangle_function("a_5f", "b"), mangle_function("a", "5f_b"));
    }

    /// The sentence names every row the backend lowers: the ones of the first
    /// slices, the ones the native entry added (a `str` that crosses an
    /// edge or a boundary, the null value, `not`, the shifts, the three loop
    /// forms), the floats of slice R1d and the comparison of two `str` values
    /// of slice R1e, so that a diagnostic which quotes it does not understate
    /// what compiles.
    #[test]
    fn the_subset_names_the_rows_the_backend_lowers() {
        for row in [
            "int // and % with their errors",
            "a float constant as a double",
            "crossing a block edge or a function boundary",
            "the null value as its box",
            "constant count in 0..=63",
            "not of a bool",
            "int/float/bool/str/none functions",
            "unless",
            "until and repeat with break and continue",
            "the true division / (int / int as a float",
            "the augmented assignments += -= *= /= %= on numbers",
            "the float arithmetic + - * // ** with an int operand converted to a float",
            "the unary - of a float",
            "the comparisons < <= > >= == != of floats",
            "nan differs from everything, itself included",
            "the conversion float(x) of an int or of a string literal",
            "int, bool and str comparisons (two str values by the lexicographic order of their UTF-8 bytes",
            "the concatenation of two strings with + and += (each operand a static string or a managed one",
            "is released on every exit of the function and does not cross a function boundary",
            "the list literal, the index of a list (a negative index counts from the end)",
            "the explicit memory domain inside a `mem explicit` function (own v = alloc int(v) or",
            "a value of the domain does not cross a function boundary, is never boxed and a loop is refused inside such a function",
        ] {
            assert!(
                SLICE_SUBSET.contains(row),
                "the subset does not name {row:?}"
            );
        }
    }

    /// The names of the runtime services the lowering calls are the C names
    /// of the module of the runtime: a renamed service fails to link.
    #[test]
    fn the_services_are_named_as_the_runtime_exports_them() {
        assert_eq!(R3_PRINT_VALUE, "azro_io_print_value");
        assert_eq!(R5_FLOOR_DIV_I64, "azro_num_floor_div_i64");
        assert_eq!(R6_REM_I64, "azro_num_rem_i64");
        assert_eq!(R7_RAISE, "azro_err_raise");
        assert_eq!(R17_STR_CMP_STATIC, "azro_str_cmp_static");
        assert_eq!(R18_STR_CONCAT, "azro_str_concat");
        assert_eq!(R19_RELEASE_HANDLE, "azro_rt_release_handle");
        assert_eq!(
            R18_DECLARE,
            "declare i32 @azro_str_concat(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R19_DECLARE, "declare i32 @azro_rt_release_handle(ptr, i64)");
        // The comparison of two string boxes (AZ-0140): R22, the next free number.
        assert_eq!(R22_STR_CMP, "azro_str_cmp");
        assert_eq!(R22_DECLARE, "declare i64 @azro_str_cmp(ptr, ptr, ptr)");
        // The list (AZ-0099, slice 4b): R16, called before a read by an index
        // the lowering cannot prove an int, and R23 to R27.
        assert_eq!(R16_ERR_TYPE_CHECK, "azro_err_type_check");
        assert_eq!(
            R16_DECLARE,
            "declare i32 @azro_err_type_check(ptr, ptr, i32)"
        );
        assert_eq!(KINDS_INT, 2);
        assert_eq!(R23_LIST_NEW, "azro_list_new");
        assert_eq!(
            R23_DECLARE,
            "declare i32 @azro_list_new(ptr, i64, ptr, ptr)"
        );
        assert_eq!(R24_LIST_LEN, "azro_list_len");
        assert_eq!(R24_DECLARE, "declare i32 @azro_list_len(ptr, ptr, ptr)");
        assert_eq!(R25_LIST_GET, "azro_list_get");
        assert_eq!(
            R25_DECLARE,
            "declare i32 @azro_list_get(ptr, ptr, i64, ptr)"
        );
        assert_eq!(R26_LIST_SET, "azro_list_set");
        assert_eq!(
            R26_DECLARE,
            "declare i32 @azro_list_set(ptr, ptr, i64, ptr)"
        );
        assert_eq!(R27_LIST_APPEND, "azro_list_append");
        assert_eq!(R27_DECLARE, "declare i32 @azro_list_append(ptr, ptr, ptr)");
        // The explicit domain (AZ-0145): R20 and R21, the next two free numbers.
        assert_eq!(R20_MEM_BLOCK_ALLOC, "azro_mem_block_alloc");
        assert_eq!(R21_MEM_BLOCK_RELEASE, "azro_mem_block_release");
        assert_eq!(
            R20_DECLARE,
            "declare i32 @azro_mem_block_alloc(ptr, ptr, i64, i64, i32)"
        );
        assert_eq!(
            R21_DECLARE,
            "declare void @azro_mem_block_release(ptr, ptr, i64, i64, i32)"
        );
        assert_eq!(HOST_ALLOCATOR, 0);
        assert_eq!(error_code(ErrorCode::OutOfMemory), 15);
        assert_eq!(NO_HANDLE, 0);
        assert_eq!(kind_code(Kind::Str), 17);
    }

    /// A function of the plan: its blocks, each ended by its terminator.
    fn plan_function(blocks: Vec<(&str, Vec<Instruction>, Terminator)>) -> azro_ir::Function {
        let blocks = blocks
            .into_iter()
            .map(|(label, instrs, term)| azro_ir::Block {
                label: azro_ir::Label::new(label.to_owned()),
                params: Vec::new(),
                instrs,
                term,
            })
            .collect();
        azro_ir::Function {
            name: azro_ir::FnName::new("f".to_owned()),
            params: Vec::new(),
            result: azro_ir::Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }
    }

    fn str(value: &str, text: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: azro_ir::Op::ConstStr(text.to_owned()),
            loc: azro_ir::SourceLoc::new(1, 1),
        }
    }

    fn boxed(value: &str, operand: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(azro_ir::Type::Dynamic),
            op: azro_ir::Op::Box {
                operand: ValueId::new(operand.to_owned()),
            },
            loc: azro_ir::SourceLoc::new(1, 1),
        }
    }

    fn add(value: &str, lhs: &str, rhs: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(azro_ir::Type::Dynamic),
            op: azro_ir::Op::DynBinop {
                op: azro_ir::OperatorCode::Add,
                lhs: ValueId::new(lhs.to_owned()),
                rhs: ValueId::new(rhs.to_owned()),
            },
            loc: azro_ir::SourceLoc::new(1, 1),
        }
    }

    fn int(value: &str, number: i64) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: azro_ir::Op::ConstInt(number),
            loc: azro_ir::SourceLoc::new(1, 1),
        }
    }

    /// `? "a" + "b"`: two literals boxed, one `dyn.binop Add` that the plan
    /// makes a concatenation; the block that returns is the one exit.
    #[test]
    fn the_plan_names_the_concatenations_and_the_exits() {
        use azro_ir::Terminator::RetErr;
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                str("b", "b"),
                boxed("ba", "a"),
                boxed("bb", "b"),
                add("c", "ba", "bb"),
            ],
            RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert_eq!(plan.managed, BTreeSet::from(["c"]));
        assert_eq!(plan.strings, BTreeSet::from(["ba", "bb", "c"]));
        assert_eq!(plan.exits, BTreeSet::from(["entry"]));
    }

    /// A `dyn.binop Add` on an operand that is not a string box (an integer
    /// box) is not a concatenation: it stays the dynamic operation the
    /// lowering refuses, and no exit releases anything for it.
    #[test]
    fn the_plan_refuses_a_dynamic_addition_that_is_not_a_concatenation() {
        use azro_ir::Terminator::RetErr;
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                int("one", 1),
                boxed("ba", "a"),
                boxed("bone", "one"),
                add("c", "ba", "bone"),
            ],
            RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from([]));
        assert_eq!(plan.managed, BTreeSet::from([]));
        assert_eq!(plan.strings, BTreeSet::from(["ba"]));
    }

    /// A concatenation result that crosses a block edge reaches the block
    /// parameter, which is a string that may carry a handle; a loop header
    /// receives its own parameter back through the back edge, which the
    /// fixpoint resolves; every block that returns is an exit.
    #[test]
    fn the_plan_follows_a_managed_string_across_block_edges() {
        use azro_ir::{Edge, SourceLoc, Terminator};
        let mut function = plan_function(vec![
            (
                "entry",
                vec![str("a", "a"), boxed("ba", "a"), add("c", "ba", "ba")],
                Terminator::Jump {
                    target: azro_ir::Label::new("loop".to_owned()),
                    args: vec![ValueId::new("c".to_owned())],
                    loc: SourceLoc::new(1, 1),
                },
            ),
            (
                "loop",
                vec![add("d", "loop_s", "ba2")],
                Terminator::Br {
                    cond: ValueId::new("cond".to_owned()),
                    then_edge: Edge {
                        target: azro_ir::Label::new("loop".to_owned()),
                        args: vec![ValueId::new("d".to_owned())],
                    },
                    else_edge: Edge {
                        target: azro_ir::Label::new("exit".to_owned()),
                        args: vec![ValueId::new("d".to_owned())],
                    },
                    loc: SourceLoc::new(1, 1),
                },
            ),
            (
                "exit",
                vec![],
                Terminator::Ret {
                    value: None,
                    loc: SourceLoc::new(1, 1),
                },
            ),
        ]);
        // `ba2` is the boxed literal the loop concatenates again.
        function.blocks[0].instrs.push(str("b", "b"));
        function.blocks[0].instrs.push(boxed("ba2", "b"));
        function.blocks[1].params.push(azro_ir::Param {
            name: ValueId::new("loop_s".to_owned()),
            ty: azro_ir::Type::Dynamic,
        });
        function.blocks[2].params.push(azro_ir::Param {
            name: ValueId::new("exit_s".to_owned()),
            ty: azro_ir::Type::Dynamic,
        });
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c", "d"]));
        assert_eq!(plan.managed, BTreeSet::from(["c", "d", "loop_s", "exit_s"]));
        assert_eq!(plan.exits, BTreeSet::from(["exit"]));
    }
}
