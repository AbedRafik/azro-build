//! The lowering of the slice-0 subset from Azro Typed IR to LLVM IR through
//! Inkwell (AZ-0023), behind the `llvm23-1` feature.
//!
//! What lowers is [`crate::abi::SLICE_SUBSET`]; every other instruction,
//! type, parameter or slot is refused with a [`LoweringError::Unsupported`]
//! that names its position, so nothing is silently miscompiled.
//!
//! The mapping follows `docs/architecture/TYPED_IR.md` section 4 and
//! `docs/architecture/RUNTIME_ABI.md` 4.1, 5.2, 5.4 and 6.2:
//!
//! | Typed IR | LLVM |
//! |---|---|
//! | `int`, `bool` inside a function | `i64`, `i1` |
//! | `float` inside a function and at a function boundary | `double` |
//! | a box (`dynamic`, `union`) | `%azro.value = { i64, i64 }`, by value |
//! | `bool` at a function boundary | one byte: `zext i1 to i8` out, `icmp ne i8 %p, 0` in |
//! | `@f(%a: int, %b: bool) -> R` | `<R> azro_fn_<module>_<f>(ptr %ctx, i64, i8)`, internal linkage (R-V1) |
//! | `@f` a definition the unit exports (AZ-0305, R-V2) | the same definition with external linkage, the symbol another unit calls; its dynamic entry `azro_dy_...` has external linkage too |
//! | `@f` without a block (AZ-0303) | `declare <R> @<its name>(ptr, i64, i8)`: a declaration names a function of another unit by its symbol, so its name is taken as it is, with external linkage and no body |
//! | `@module` (result `none`) | `void azro_program_main(ptr %ctx)`, the entry of the program, which the entry unit alone defines; no depth bracket |
//! | `@module` of a unit that is not the entry (AZ-0305, R-V5) | `void azro_fn_<module>_<module>(ptr %ctx)`, under the mangling of `module` in the unit, with external linkage; no depth bracket |
//! | the module, whatever its unit | `@azro_abi_version_1 = external constant i32`, a private constant holding its address, kept by `llvm.compiler.used` in the `llvm.metadata` section (ABI 7): the guard of the major version at the link |
//! | every other function entry | the call-depth bracket of 5.2 on `ctx`, exited on both returns |
//! | `iadd isub imul`, `band bor bxor` | `add sub mul`, `and or xor` on `i64`, no `nsw`, no `nuw` |
//! | `ineg`, `bnot` | `sub i64 0, %a`, `xor i64 %a, -1` |
//! | `fneg`, `fadd fsub fmul` | `fneg`, `fadd fsub fmul` on `double`, no fast-math flag |
//! | `fsqrt` | the intrinsic `llvm.sqrt.f64` on a `double` (the `math.sqrt` of the language, AZ-0121) |
//! | `fpow` | the intrinsic `llvm.pow.f64` on two `double`s |
//! | `ipow -> int` | the wrapping power by squaring: a loop of `mul` and `select` on `i64` |
//! | `ifloor_div`, `imod` | R5 and R6; the status is tested before the result is read |
//! | `ieq .. ige`, `beq bne`, `truthy` | `icmp` |
//! | `feq fne flt fle fgt fge` | `fcmp oeq une olt ole ogt oge` on `double` |
//! | `seq sne slt sle sgt sge` | two static strings inline (3.4): the byte lengths, `memcmp` on the shorter length, then `icmp` with 0 on the order |
//! | `seq sne slt sle sgt sge`, a built operand | R22 on the addresses of the two boxes, stored in frame slots (AZ-0140), then `icmp` with 0 |
//! | `dyn.binop Add` on two string boxes | R18; the status is tested, and the handle of the result goes to a slot every exit releases through R19, except the exit that returns the box with its handle to the caller |
//! | `dyn.binop In`, `NotIn` on two boxes | R33 when the second is a list box and R36 when it is a string box (AZ-0099, slice 4e); the status is tested, the byte read as a `bool`, a `not in` negated by `xor` |
//! | `dyn.binop Is`, `IsNot`, `Eq`, `Ne` on two boxes | R34 and R35; the status is tested, the byte read as a `bool`, `IsNot` and `Ne` negated by `xor` |
//! | `call @f` | `call azro_fn_...`, then `load i32 pending_error` and `icmp ne 0` |
//! | `print %v` | the box stored to an entry-block slot, then R3, the status tested |
//! | `raise C` | R7, then the error return: in the block of error handling of a `mem explicit` function, whose ladder ran; refused elsewhere in one |
//! | `jump b(..)`, `br` | `br`, and one `phi` per block parameter of the target |
//! | `ret`, `ret_err`, an implicit error edge | the exit of the bracket, `ret` of the value or of its zero; an implicit error edge enters the `err` block first |
//!
//! A `str` constant (AZ-0065) is a static datum (ABI 3.2): its bytes in
//! UTF-8, without a terminator, live in a private constant of the module and
//! the value is the borrowed pair (address, byte length); `box` makes it the
//! box `AZVK_STR_STATIC` of 3.3, which R3 prints with a line. No handle, no
//! root and no barrier: generated code reads the bytes of the constant only
//! (M7), and nothing is allocated. Where a `str` crosses a block edge or a
//! function boundary (a parameter, a result, a block parameter, an argument
//! or a returned value) it takes that box (ABI 3.1, 3.3); the pair stays
//! inside the expression that holds it. The null value is the box
//! `AZVK_NONE`, which R3 prints as `null`: the constant, and the result of a
//! call of a function that returns nothing. `ishl` and `ishr` lower when the
//! count is a constant in `0..=63` (the interpreter's shift: wrapping to the
//! left, arithmetic to the right); another count raises a value error whose
//! detail R12 composes, which the runtime of this slice does not implement,
//! and is refused.
//!
//! A float constant (AZ-0065) is an LLVM `double` constant (ABI 3.1: `float`
//! is `f64`, copied by value, also as a parameter, a result and a block
//! argument). `box` makes it the box `AZVK_FLOAT` of 3.3, whose payload is the
//! bit pattern of the double (`bitcast`), and R3 prints it with the text of
//! the interpreter: `2.5`, and one fraction digit for a whole float (`4.0`).
//! The float text is produced by the runtime only.
//!
//! The true division (slice R1c): `itrue_div` on two `i64` tests the divisor
//! (`icmp eq` with 0), and a zero divisor takes an edge of its own where the
//! lowering raises `AZ_ERR_DIV_BY_ZERO` through R7 and enters the block of
//! error handling, whose ladder releases the owners held across the division
//! and whose error return follows (AZ-0145, rule 8); otherwise both operands
//! are converted with `sitofp` (the `as f64` of the interpreter) and divided
//! with `fdiv`. `i2f` is that `sitofp`. `fdiv`
//! on two doubles tests the divisor with `fcmp oeq` with zero (which a
//! negative zero satisfies and a NaN does not, as `== 0.0` in the interpreter)
//! and raises the same code. `fmod` raises `AZ_ERR_MOD_BY_ZERO` the same way,
//! then computes `a - b * floor(a / b)` with the intrinsic `llvm.floor.f64`,
//! the modulo of the interpreter (never the IEEE `frem`, whose remainder is
//! truncated). The truthiness of a float is outside the slice.
//!
//! The floats of slice R1d: `fneg` is `fneg`; `fadd`, `fsub` and `fmul` are
//! the `double` operations, no fast-math flag; `fpow` calls the intrinsic
//! `llvm.pow.f64` (the `powf` of the interpreter, no service of the runtime);
//! `fsqrt`, the `math.sqrt` of the language through an import (AZ-0121),
//! calls the intrinsic `llvm.sqrt.f64` the same way;
//! `ffloor_div` tests its divisor like `fdiv` (`b == 0.0` raises `division
//! by zero`), divides and floors with `llvm.floor.f64`. The comparisons
//! `feq fne flt fle fgt fge` are `fcmp oeq une olt ole ogt oge`: the ordered
//! predicates, false on a NaN, and `une` for `!=`, true on a NaN, as the
//! interpreter's `==` and `!=` on doubles are. `ipow` to an `int` (V10: the
//! exponent is a constant of at least 0) is the wrapping power of the
//! interpreter by squaring, a loop whose every product wraps; `ipow` to a
//! `union(int, float)` needs a box and stays outside the slice.
//!
//! The comparison of two strings (slice R1e): `seq`, `sne`, `slt`, `sle`,
//! `sgt` and `sge` answer with the lexicographic order of the bytes of the
//! two strings, `-1`, 0 or 1, as R17 defines it (the order of the code points
//! of two valid UTF-8 strings; a prefix is less than its extension), and the
//! operation is that order compared with 0: `icmp eq`, `ne`, `slt`, `sle`,
//! `sgt` or `sge`. The rows raise nothing: no error edge, no test after
//! anything and no allocation.
//!
//! Two static strings compare inline, with no service (ABI 3.4; decision
//! (142) of the Director, from the note of PERF-05): each operand is its
//! borrowed pair (address, byte length) (ABI 3.2), a literal holding it and a
//! `str` that crossed a block edge or a function boundary being read from its
//! box `AZVK_STR_STATIC` (ABI 3.3), the length above the kind byte in `meta`
//! and the address in `payload`. `<`, `<=`, `>` and `>=` compare the byte
//! lengths, run `memcmp` on the shorter length, and take the sign of its
//! result where the bytes differ and otherwise the order of the lengths: the
//! order R17 returns, `-1`, 0 or 1, on which one `icmp` applies the
//! predicate against 0. `==` and `!=` compare the lengths first and read the
//! bytes, with `memcmp` on the common length, only when the lengths are
//! equal: two byte sequences of different lengths are never equal. `memcmp`
//! is the function of the C library, which LLVM recognises: a comparison of
//! two literals folds under the pipeline and a constant length is expanded
//! inline. The rows are not folded here: a comparison of two literals runs
//! like any other before the pipeline, which keeps the lowering one to one.
//! R17 remains the reference semantics of the order and the service of an
//! operand the lowering cannot prove static; the lowering of this slice
//! meets none, a `str` operand being one of the two static forms unless it
//! may be a built string (a parameter annotated `str` and what derives from
//! it, AZ-0140), which compares through R22 as a built string does; so the
//! lowering no longer calls R17.
//!
//! A comparison where one operand is a built string (AZ-0140) takes the
//! other path: generated code compares no byte and no length of a managed
//! string itself (M7). Both operands go to the service R22, `azro_str_cmp`,
//! as the boxes R18 admits (a literal boxed to `AZVK_STR_STATIC`, a built
//! string the box `AZVK_STR` it is), stored in slots of the frame and passed
//! by address; the service reads a managed string through its handle at the
//! call and answers with the order of R17, which one `icmp` compares with 0.
//! No pre-check precedes the call (decision (143)). The service follows the
//! type of each operand, which the verifier of the Typed IR admits as `str`
//! or `dynamic` (AZ-0140): a `dynamic` operand is a box the string analysis
//! proves a string box on every edge, and a `str` operand is a static string
//! or, when it may be a built string, the box the caller passed.
//!
//! The concatenation of two strings (AZ-0099, slice 3): the Typed IR has no
//! row of its own, so `+` on two strings is `dyn.binop Add` on two boxes
//! (4.11). The lowering builds that operation as the concatenation R18,
//! `azro_str_concat`, when [`abi::string_plan`] knows both operands to be
//! string boxes: a `box` of a `str` (the box `AZVK_STR_STATIC`), the result
//! of a concatenation (the box `AZVK_STR`), or a block parameter one of them
//! reaches. R18 builds the result on the managed heap, roots it in a handle
//! of the thread and returns its box; the handle also goes to a slot of the
//! frame, started from no handle, that every exit of the function releases
//! through R19, `azro_rt_release_handle` (rule M5: the normal return, an
//! early `return` and the error edge release the same handles). The result
//! prints through R3, which reads a box `AZVK_STR` through its handle (M7),
//! and concatenates again. Every other `dyn.binop` stays refused, as before.
//!
//! A built string crosses a function boundary as the rule of the handle says
//! (AZ-0140, the contract of a built string across a function boundary): an
//! argument keeps the handle of its caller, which releases it on each of its
//! exits, and the callee releases nothing for it (the parameter is in no slot
//! of its frame); a returned box takes the release of its handle over to the
//! caller, which stores it in the slot of the call unless a slot of its frame
//! or a box it received already holds that handle, as a returned list does
//! (D-C10). The error exits of the callee release everything (A10). The
//! string analysis of the module ([`azro_ir::strings::ModuleStrings`]) tells
//! the result of which calls is a string box (rule 6): a call of a function
//! that returns one on every exit gives a string box the caller concatenates
//! and compares, and a call of a function whose result of type `str` may be
//! a built string gives a box the caller takes the handle of (rule 7). A
//! parameter annotated `str` receives a `dynamic` argument only when the plan
//! of the caller proves it a string box on every edge; the verifier refuses
//! it first with the reason, and the lowering refuses it again should it
//! reach it. The box of such a parameter may be managed: generated code
//! compares it through R22 and never reads its bytes inline (M7), where a
//! `str` the plan does not mark as possibly built is a static string box and
//! compares inline (3.4).
//!
//! The explicit memory domain (AZ-0145, slice 1): inside a `mem explicit`
//! function, `mem.block.alloc` calls R20, `azro_mem_block_alloc`, with the
//! constant layout of the element type (`int` and `float`: 8 bytes, aligned
//! 8) and the host allocator, tests the status, stores the value into the
//! block and the address into the frame slot of its owner local (A2: one
//! `alloca` per owner local, which every allocation into it fills);
//! `mem.block.borrow` loads that slot, and the reference is the address;
//! `mem.block.read` loads the element through an owner's slot or a
//! reference; `mem.block.release` calls R21, `azro_mem_block_release`, with
//! the same layout. The releases the ownership analysis places are not
//! instructions of the IR: the pipeline publishes its side tables beside the
//! module ([`azro_verify_pipeline::ExplicitFunction`]),
//! [`release_plan::plan`] resolves their positions to points of the IR, and
//! the lowering emits them through [`block::lower_releases`]: the sites and
//! the flag stores before the instruction of their point, the assignment
//! releases before the first instruction of theirs, the cleanup of a return
//! before it, and the ladder of the block of error handling (AZ-0145, slice
//! 2; F6 of the findings of TYPES-14) first in the `err` block: the cleanup
//! of the exit `ErrorBlock`, one table for every call that may fail, where
//! every error edge of a call arrives with the state entering the call, an
//! action under the drop flag of its path unless every edge releases it
//! unconditionally. The failure of an allocation (R20) and of the print
//! service (R3) enters that block too: the analysis models their error edges
//! (AZ-0145), and on the edge of an allocation the ladder finds the drop
//! flag of its owner clear, since the assignment released the old value
//! before the service was called. The conditions the lowering tests itself
//! (a divisor of zero, `branch_on_condition`) enter that block too: the
//! translation records their error edges (AZ-0145, section 3.6, rule 8), so
//! the ladder releases there the owners held across the division. The
//! terminators `ret_err` and `raise` make the error return in that block
//! alone; elsewhere in a `mem explicit` function the lowering refuses them,
//! since the tables hold no error edge for them (the translation emits
//! neither). A
//! function that holds a `mem.*` instruction with no
//! plan is refused: the translation and the lowering never disagree
//! silently. A function the tables publish as explicit and that holds a
//! managed instruction (a concatenation, `dyn.binop`, or one of the five
//! list forms) is refused before its plan, at the point of the instruction
//! (the guard `managed_instruction`): the translation refuses each by name
//! (E-MEM-MANAGED) and the lowering refuses it too, so that an emitter
//! admitted without that check cannot open the path silently. The same
//! guard refuses a call of a function that touches a managed object through
//! its own callees (`azro_ir::managed::managed_functions`, which the
//! translation shares): the callee may return a scalar
//! and still create the object on the call path of its caller.
//! A `ref<T>` block parameter is a `phi` of `ptr`. The drop flags
//! of the owner parameters are set to `1` in the prologue, after the zero
//! store of every flag and before its terminator, and the block a caller
//! passes to an owner parameter is stored into the slot of its owner local
//! before the first instruction of `body` (AZ-0147).

pub mod block;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use azro_ir::{
    BinaryOp, Block, ClassName, ErrorCode, FnName, Function, Instruction, Kind, Label,
    Module as IrModule, Op, OperatorCode, Terminator, Type, UnaryOp, ValueId,
};
use azro_ownership::ReleaseMode as Mode;
use azro_verify_pipeline::{ExplicitFunction, IrPoint};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::{Builder, BuilderError};
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::types::{
    BasicMetadataTypeEnum, BasicTypeEnum, FloatType, FunctionType, IntType, StructType, VoidType,
};
use inkwell::values::{
    AggregateValueEnum, ArrayValue, BasicValue, BasicValueEnum, CallSiteValue, FloatValue,
    FunctionValue, GlobalValue, InstructionValue, IntValue, PhiValue, PointerValue, StructValue,
    ValueKind,
};
use inkwell::{FloatPredicate, IntPredicate};

use crate::LoweringError;
use crate::abi;
use crate::release_plan::{self, PlanError, ReleaseEntry, ReleasePlan};

use block::{Leaf, ReleaseContext, lower_releases};

fn unsupported(
    position: impl Into<String>,
    instruction: impl Into<String>,
    reason: &'static str,
) -> LoweringError {
    LoweringError::Unsupported {
        position: position.into(),
        instruction: instruction.into(),
        reason,
    }
}

/// Why a value of the explicit domain does not cross a function boundary
/// (AZ-0145, section 3.6, rule 3).
const EXPLICIT_BOUNDARY: &str = "an owner or a reference of the explicit memory domain does not cross a function boundary: it is released by its function, and no form passes it";

/// The name of the function of the Typed IR that holds the statements of the
/// top level of a file: the module body, `@module`.
const MODULE_BODY: &str = "module";

/// The registration of a value in the global root table (AZ-0149):
/// `azro_status_t azro_rt_global_register(azro_thread_t* ctx, uint64_t handle, uint64_t* out)`.
const GLOBAL_REGISTER: &str = "azro_rt_global_register";
/// The store of a value into the slot of the global root table a binding owns
/// already (AZ-0160): `azro_status_t azro_rt_global_store(azro_thread_t* ctx,
/// uint64_t handle, uint64_t source)`; a source of zero empties the slot.
const GLOBAL_STORE: &str = "azro_rt_global_store";
/// R41: `azro_status_t azro_err_undefined_name(azro_thread_t* ctx, const uint8_t* name, uint64_t name_len)`.
const UNDEFINED_NAME: &str = "azro_err_undefined_name";
/// R42: `azro_status_t azro_err_take(azro_thread_t* ctx, azro_value_t* out)`.
const ERR_TAKE: &str = "azro_err_take";
/// R43: `azro_status_t azro_err_restore(azro_thread_t* ctx, int32_t code, const azro_value_t* text)`.
const ERR_RESTORE: &str = "azro_err_restore";
/// R44: `azro_status_t azro_err_raise_value(azro_thread_t* ctx, const azro_value_t* v)`.
const ERR_RAISE_VALUE: &str = "azro_err_raise_value";
/// The prefix of the private constant of the name of a module-level binding,
/// the text R41 names (AZ-0149): `azro.name.<n>`, numbered from 1.
const GLOBAL_NAME_PREFIX: &str = "azro.name.";

/// Why a module-level slot is read or written outside the forms of AZ-0149.
const MODULE_SLOT_OUTSIDE: &str = "a module-level slot is read by load.global or written by store.box outside the forms of AZ-0149: the module body alone stores into one, and a function reads one; a function that stores into a module-level binding is outside the slice";

/// Why a `dynamic` argument is refused where a parameter is annotated `str`
/// (AZ-0140): the callee reads the parameter as a string box.
const UNPROVED_STRING_ARGUMENT: &str = "a dynamic argument of a parameter annotated `str` must be a string box on \
                                        every edge of the caller: the callee reads the parameter as a string box \
                                        (the concatenation R18 and the comparison R22 refuse a box of another \
                                        kind), and the string analysis of the caller does not prove this one";

/// Why a shift of another count than a constant in `0..=63` is refused.
const SHIFT_COUNT: &str = "a shift whose count is not a constant in 0..=63: its error edge goes through R12, which the runtime does not implement";

/// `memcmp` of the C library, `int memcmp(const void*, const void*, size_t)`:
/// the comparison of the bytes of two static strings that generated code
/// performs without a service (ABI 3.4). LLVM knows the function: it infers
/// what it reads, expands a constant length inline and folds two constants.
const MEMCMP: &str = "memcmp";
/// The name of R13, the dynamic call (RUNTIME_ABI 6.2; AZ-0066, slice 1).
const R13_DY_CALL: &str = "azro_dy_call";
/// The name of R38, the callback per element of a list (AZ-0066, slice 1).
const R38_LIST_MAP: &str = "azro_list_map";
/// R39 (AZ-0066, slice 2): `azro_closure_new`.
const R39_CLOSURE_NEW: &str = "azro_closure_new";
/// R40 (AZ-0066, slice 2): `azro_closure_get`.
const R40_CLOSURE_GET: &str = "azro_closure_get";
/// R46 to R50 (AZ-0158): the services of the class.
const R46_CLASS_NEW: &str = "azro_class_new";
const R47_INSTANCE_NEW: &str = "azro_instance_new";
const R48_INSTANCE_GET: &str = "azro_instance_get";
const R49_INSTANCE_SET: &str = "azro_instance_set";
const R50_INSTANCE_CALL: &str = "azro_instance_call";
/// The prefix of the private constant of the static class descriptor of a
/// class of the module (AZ-0158): `azro.class_desc.<class>`.
const CLASS_DESCRIPTOR_PREFIX: &str = "azro.class_desc.";
/// The prefix of the private constant of the bytes of an attribute name the
/// forms of the class read, store or call (AZ-0158): `azro.attr.<n>`.
const ATTRIBUTE_CONSTANT_PREFIX: &str = "azro.attr.";
/// Bit 8 of `meta` of a function box that is a closure (ABI 3.3, AZ-0066
/// slice 2): the payload is then a rooted handle to the environment.
const FUNCTION_CLOSURE_FLAG: u64 = 1 << 8;
/// The prefix of the dynamic entry of a function of the module (4.1):
/// `azro_dy_<mangled module and function>`.
const DYNAMIC_ENTRY_PREFIX: &str = "azro_dy_";
/// The prefix of the private constant of the descriptor of a function of
/// the module (4.4).
const DESCRIPTOR_PREFIX: &str = "azro.fn_desc.";
/// The name of the private constant of a module that holds the address of the
/// version marker of the ABI ([`abi::ABI_VERSION_SYMBOL`]): the reference
/// every generated object keeps (ABI 7).
const ABI_VERSION_REFERENCE: &str = "azro.abi.version";
/// The global of LLVM that lists the globals the pipeline of optimisation
/// keeps, whatever their uses.
const COMPILER_USED: &str = "llvm.compiler.used";
/// The section of LLVM that the code generator emits nothing of: the section
/// of [`COMPILER_USED`].
const METADATA_SECTION: &str = "llvm.metadata";

/// The name the descriptor of `name` carries: the source name of a nested
/// function, lifted under `<fn inner L:C>`, and the name of every other
/// function unchanged.
fn source_name(name: &str) -> &str {
    match name.strip_prefix("<fn ") {
        Some(nested) => nested.rsplit_once(' ').map_or(name, |(source, _)| source),
        None => name,
    }
}

#[cfg(test)]
mod source_name_tests {
    use super::source_name;

    /// A function of the file and a lambda keep their names; a nested
    /// function takes the source name its module name carries.
    #[test]
    fn the_name_of_a_nested_function_is_its_source_name() {
        assert_eq!(source_name("f"), "f");
        assert_eq!(source_name("<lambda 3:5>"), "<lambda 3:5>");
        assert_eq!(source_name("<fn inner 3:5>"), "inner");
        assert_eq!(source_name("<fn "), "<fn ");
    }
}

/// The one-line textual form of an instruction, without its location, for
/// diagnostics.
fn instruction_text(instruction: &Instruction) -> String {
    let line = azro_ir::printer::print_instruction(instruction);
    line.trim()
        .rsplit_once(" @")
        .map_or_else(|| line.trim().to_owned(), |(text, _)| text.to_owned())
}

/// The textual name of a terminator, for diagnostics.
fn terminator_text(terminator: &Terminator) -> String {
    let line = azro_ir::printer::print_terminator(terminator);
    line.trim()
        .rsplit_once(" @")
        .map_or_else(|| line.trim().to_owned(), |(text, _)| text.to_owned())
}

/// A lowered value: an `i64` int, an `i1` bool, a `double` float, a box or a
/// `str`.
#[derive(Debug, Clone, Copy)]
enum Val<'ctx> {
    Int(IntValue<'ctx>),
    Bool(IntValue<'ctx>),
    /// A `float`: an LLVM `double`, the scalar form of ABI 3.1 inside a
    /// function and at every boundary.
    Float(FloatValue<'ctx>),
    Box(StructValue<'ctx>),
    /// The borrowed pair of a `str` constant (ABI 3.2): the address of the
    /// first byte in a private constant of the module, and its byte length.
    Str {
        data: PointerValue<'ctx>,
        len: IntValue<'ctx>,
    },
    /// An owner of the explicit domain, `own<T, A>` (AZ-0145, A2): the frame
    /// slot of its owner local, an `alloca` of `ptr` that holds the address
    /// of its block. Every value bound to the local lowers to that slot.
    Slot(PointerValue<'ctx>),
    /// A reference of the explicit domain, `ref<T>`: the address of the
    /// block it refers into, as R20 returned it.
    Ptr(PointerValue<'ctx>),
}

impl<'ctx> Val<'ctx> {
    /// The IR type of the lowered value when its definition says nothing.
    fn own_type(self) -> Type {
        match self {
            Self::Int(_) => Type::Int,
            Self::Bool(_) => Type::Bool,
            Self::Float(_) => Type::Float,
            Self::Box(_) => Type::Dynamic,
            Self::Str { .. } => Type::Str,
            Self::Slot(_) | Self::Ptr(_) => {
                unreachable!("a value of the explicit domain writes its type (V11)")
            }
        }
    }

    /// The value as LLVM carries it; a `str` crosses as its box, which
    /// [`FunctionLowerer::edge_value`] and [`FunctionLowerer::boundary_value`]
    /// build where it crosses (ABI 3.3).
    fn basic(self) -> BasicValueEnum<'ctx> {
        match self {
            Self::Int(value) | Self::Bool(value) => BasicValueEnum::IntValue(value),
            Self::Float(value) => BasicValueEnum::FloatValue(value),
            Self::Box(value) => BasicValueEnum::StructValue(value),
            // A slot or an address crosses an edge as the pointer it is.
            Self::Slot(slot) | Self::Ptr(slot) => BasicValueEnum::PointerValue(slot),
            Self::Str { .. } => unreachable!("a str crosses as its box"),
        }
    }
}

/// The ABI's LLVM types and the service declarations of one module. The
/// Inkwell types stay in this crate.
struct Abi<'ctx> {
    i1: IntType<'ctx>,
    i8: IntType<'ctx>,
    i32: IntType<'ctx>,
    i64: IntType<'ctx>,
    f64: FloatType<'ctx>,
    void: VoidType<'ctx>,
    value: StructType<'ctx>,
    thread: StructType<'ctx>,
    print_value: FunctionValue<'ctx>,
    floor_div: FunctionValue<'ctx>,
    rem: FunctionValue<'ctx>,
    raise: FunctionValue<'ctx>,
    /// The comparison of two string boxes by address, a static or a managed
    /// one each, returning the order as an `i64` (AZ-0140): R22.
    str_cmp_boxes: FunctionValue<'ctx>,
    /// `memcmp` of the C library, on the shorter length of two static
    /// strings: an `i32` whose sign is the order of the first two bytes that
    /// differ (ABI 3.4).
    memcmp: FunctionValue<'ctx>,
    /// R18, the concatenation of two string boxes: the box `AZVK_STR` of the
    /// rooted result goes to a caller's slot.
    concat: FunctionValue<'ctx>,
    /// R19, the release of a handle.
    release: FunctionValue<'ctx>,
    /// AZ-0149: `azro_status_t azro_rt_global_register(azro_thread_t* ctx,
    /// uint64_t handle, uint64_t* out)`, declared for a module that has a
    /// module-level slot alone.
    global_register: Option<FunctionValue<'ctx>>,
    /// AZ-0160: `azro_status_t azro_rt_global_store(azro_thread_t* ctx,
    /// uint64_t handle, uint64_t source)`, declared beside the registration.
    global_store: Option<FunctionValue<'ctx>>,
    /// R41: `azro_status_t azro_err_undefined_name(azro_thread_t* ctx, const
    /// uint8_t* name, uint64_t name_len)`, declared for a module that has a
    /// module-level slot alone: the read of a binding the module body has
    /// not stored yet raises the error 10 with its name (AZ-0149).
    undefined_name: Option<FunctionValue<'ctx>>,
    /// R42 to R44 (AZ-0157): the take of a pending error, its restore and
    /// the raise of a value; declared for every module.
    err_take: Option<FunctionValue<'ctx>>,
    /// R51, the text of a value as a managed string (AZ-0161).
    value_text: Option<FunctionValue<'ctx>>,
    /// R52 to R55, the services of a string (AZ-0164).
    str_get: FunctionValue<'ctx>,
    str_slice: FunctionValue<'ctx>,
    str_len: FunctionValue<'ctx>,
    str_repeat: FunctionValue<'ctx>,
    /// R60 to R62, the methods of a string (AZ-0171).
    str_upper: FunctionValue<'ctx>,
    str_split: FunctionValue<'ctx>,
    str_find: FunctionValue<'ctx>,
    str_ord: FunctionValue<'ctx>,
    /// R64 and R65 (AZ-0342): the string of a code point and the hexadecimal
    /// of an `int`.
    int_chr: Option<FunctionValue<'ctx>>,
    int_hex: Option<FunctionValue<'ctx>>,
    /// R56 to R59 (AZ-0165): the keys of a dict, the name of a kind, the
    /// conversions to an `int` and to a `float`.
    dict_keys: Option<FunctionValue<'ctx>>,
    type_name: Option<FunctionValue<'ctx>>,
    str_parse_int: Option<FunctionValue<'ctx>>,
    str_parse_float: Option<FunctionValue<'ctx>>,
    err_restore: Option<FunctionValue<'ctx>>,
    err_raise_value: Option<FunctionValue<'ctx>>,
    /// R10, the type error of two operand boxes (AZ-0343): declared for every
    /// module, since a `raise.type` is lowered through it.
    err_type: Option<FunctionValue<'ctx>>,
    /// R12, the dynamic binary operation (AZ-0354): declared for every module.
    dy_binop: FunctionValue<'ctx>,
    /// R11 and R15 (AZ-0360), the dynamic unary operation and the truthiness
    /// of a box: declared for a module that holds the row alone.
    dy_unop: Option<FunctionValue<'ctx>>,
    dy_truthy: Option<FunctionValue<'ctx>>,
    /// R16, the annotation check (AZ-0099, slice 4b).
    type_check: FunctionValue<'ctx>,
    /// R23 to R27, the services of the list (AZ-0099, slice 4b).
    list_new: FunctionValue<'ctx>,
    /// R45, the creation of a tuple (AZ-0159).
    tuple_new: FunctionValue<'ctx>,
    list_len: FunctionValue<'ctx>,
    list_get: FunctionValue<'ctx>,
    list_set: FunctionValue<'ctx>,
    list_append: FunctionValue<'ctx>,
    /// R28 to R32, the services of the dict (AZ-0099, slice 4d).
    dict_new: FunctionValue<'ctx>,
    dict_len: FunctionValue<'ctx>,
    dict_get: FunctionValue<'ctx>,
    dict_set: FunctionValue<'ctx>,
    dict_has: FunctionValue<'ctx>,
    /// R13, the dynamic call of a function value (AZ-0066, slice 1).
    dy_call: FunctionValue<'ctx>,
    /// R38, the callback per element of a list: `map` and `filter` (AZ-0066).
    list_map: FunctionValue<'ctx>,
    /// R39 `azro_closure_new` and R40 `azro_closure_get` (AZ-0066, slice 2).
    closure_new: FunctionValue<'ctx>,
    closure_get: FunctionValue<'ctx>,
    /// The `azro_param_t` of 4.4: a declared parameter of a descriptor.
    param: StructType<'ctx>,
    /// The `azro_fn_desc_t` of 4.4: a static function descriptor.
    fn_desc: StructType<'ctx>,
    /// R46 to R50, the services of the class (AZ-0158).
    class_new: FunctionValue<'ctx>,
    instance_new: FunctionValue<'ctx>,
    instance_get: FunctionValue<'ctx>,
    instance_set: FunctionValue<'ctx>,
    instance_call: FunctionValue<'ctx>,
    /// The `azro_class_field_t`, `azro_class_method_t` and
    /// `azro_class_desc_t` of the class (AZ-0158): a static class descriptor
    /// and its two tables, as the runtime reads them.
    class_field: StructType<'ctx>,
    class_method: StructType<'ctx>,
    class_desc: StructType<'ctx>,
    /// R37, the refusal of a subscript on a value of a kind the language
    /// does not index (AZ-0099, TYPES-19).
    not_indexable: FunctionValue<'ctx>,
    /// R33 to R36, the comparison of two boxes (AZ-0099, slice 4e): the
    /// membership in a list, the identity, the equality and the membership
    /// in a string.
    is_same: FunctionValue<'ctx>,
    value_eq: FunctionValue<'ctx>,
    str_contains: FunctionValue<'ctx>,
    /// R20, the allocation of an explicit block: the address goes to a
    /// caller's slot on `AZ_OK`.
    mem_alloc: FunctionValue<'ctx>,
    /// R21, the release of an explicit block; it returns nothing.
    mem_release: FunctionValue<'ctx>,
    /// The intrinsic `llvm.floor.f64`, for `fmod` and `ffloor_div`.
    floor: FunctionValue<'ctx>,
    /// The intrinsic `llvm.pow.f64`, for `fpow`.
    pow: FunctionValue<'ctx>,
    /// The intrinsic `llvm.sqrt.f64`, for `fsqrt`.
    sqrt: FunctionValue<'ctx>,
    /// The type of a pointer, for the slots of the owners and the addresses.
    ptr: inkwell::types::PointerType<'ctx>,
}

impl<'ctx> Abi<'ctx> {
    /// A named struct of the ABI listings, with its body.
    fn struct_type(
        context: &'ctx Context,
        name: &str,
        fields: &[BasicTypeEnum<'ctx>],
    ) -> StructType<'ctx> {
        let ty = context.opaque_struct_type(name);
        assert!(ty.set_body(fields, false), "a named struct is set once");
        ty
    }

    /// A function type from basic types: the form of the ABI's declarations
    /// (6.2); `None` is `void`.
    fn fn_type(
        void: &VoidType<'ctx>,
        params: &[BasicTypeEnum<'ctx>],
        result: Option<BasicTypeEnum<'ctx>>,
    ) -> FunctionType<'ctx> {
        let params: Vec<BasicMetadataTypeEnum<'ctx>> =
            params.iter().map(|ty| (*ty).into()).collect();
        match result {
            Some(BasicTypeEnum::IntType(int)) => int.fn_type(&params, false),
            // A float result or parameter is a `double` (ABI 4.1).
            Some(BasicTypeEnum::FloatType(float)) => float.fn_type(&params, false),
            Some(BasicTypeEnum::StructType(struct_)) => struct_.fn_type(&params, false),
            Some(BasicTypeEnum::PointerType(pointer)) => pointer.fn_type(&params, false),
            Some(BasicTypeEnum::ArrayType(array)) => array.fn_type(&params, false),
            Some(BasicTypeEnum::VectorType(vector)) => vector.fn_type(&params, false),
            Some(BasicTypeEnum::ScalableVectorType(vector)) => vector.fn_type(&params, false),
            None => void.fn_type(&params, false),
        }
    }

    /// Declares in `module` the services this slice calls, with exactly the
    /// types of the ABI's listing.
    fn declare(context: &'ctx Context, module: &Module<'ctx>) -> Self {
        let i1 = context.bool_type();
        let i8 = context.i8_type();
        let i32 = context.i32_type();
        let i64 = context.i64_type();
        let f64 = context.f64_type();
        let void = context.void_type();
        let ptr = context.ptr_type(inkwell::AddressSpace::default());
        let value = Self::struct_type(context, "azro.value", &[i64.into(), i64.into()]);
        let thread = Self::struct_type(
            context,
            "azro.thread",
            &[i32.into(), i32.into(), i64.into(), i64.into()],
        );
        // The descriptor of a function value and its parameters (4.4): the
        // layout the runtime reads (`AzroFnDesc`, `AzroParam`).
        let reserved = i8.array_type(7);
        let param = Self::struct_type(
            context,
            "azro.param",
            &[ptr.into(), i64.into(), i8.into(), reserved.into()],
        );
        let fn_desc = Self::struct_type(
            context,
            "azro.fn_desc",
            &[
                ptr.into(),
                i64.into(),
                i64.into(),
                ptr.into(),
                ptr.into(),
                ptr.into(),
            ],
        );
        // The static class descriptor of a class of the module and its tables
        // (AZ-0158): the layout the runtime reads (`AzroClassDesc`,
        // `AzroClassField`, `AzroClassMethod`).
        let class_field = Self::struct_type(context, "azro.class_field", &[ptr.into(), i64.into()]);
        let class_method = Self::struct_type(
            context,
            "azro.class_method",
            &[ptr.into(), i64.into(), ptr.into()],
        );
        let class_desc = Self::struct_type(
            context,
            "azro.class_desc",
            &[
                ptr.into(),
                i64.into(),
                i64.into(),
                ptr.into(),
                i64.into(),
                ptr.into(),
            ],
        );
        let print_value = module.add_function(
            abi::R3_PRINT_VALUE,
            Self::fn_type(&void, &[ptr.into(), ptr.into()], Some(i32.into())),
            None,
        );
        let floor_div = module.add_function(
            abi::R5_FLOOR_DIV_I64,
            Self::fn_type(
                &void,
                &[ptr.into(), i64.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let rem = module.add_function(
            abi::R6_REM_I64,
            Self::fn_type(
                &void,
                &[ptr.into(), i64.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let raise = module.add_function(
            abi::R7_RAISE,
            Self::fn_type(&void, &[ptr.into(), i32.into()], Some(i32.into())),
            None,
        );
        // `int memcmp(const void* a, const void* b, size_t n)`: the bytes of
        // two static strings, compared inline (ABI 3.4).
        let memcmp = module.add_function(
            MEMCMP,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R18: `azro_status_t azro_str_concat(azro_thread_t* ctx, const azro_value_t* a,
        // const azro_value_t* b, azro_value_t* out)`.
        let concat = module.add_function(
            abi::R18_STR_CONCAT,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R19: `azro_status_t azro_rt_release_handle(azro_thread_t* ctx, uint64_t handle)`.
        let release = module.add_function(
            abi::R19_RELEASE_HANDLE,
            Self::fn_type(&void, &[ptr.into(), i64.into()], Some(i32.into())),
            None,
        );
        // R22: `int64_t azro_str_cmp(azro_thread_t* ctx, const azro_value_t* a,
        // const azro_value_t* b)` (AZ-0140).
        let str_cmp_boxes = module.add_function(
            abi::R22_STR_CMP,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i64.into()),
            ),
            None,
        );
        // R52 to R55: the services of a string (AZ-0164).
        let str_get = module.add_function(
            abi::R52_STR_GET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let str_slice = module.add_function(
            abi::R53_STR_SLICE,
            Self::fn_type(
                &void,
                &[
                    ptr.into(),
                    ptr.into(),
                    i64.into(),
                    i64.into(),
                    i64.into(),
                    ptr.into(),
                ],
                Some(i32.into()),
            ),
            None,
        );
        let str_len = module.add_function(
            abi::R54_STR_LEN,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let str_repeat = module.add_function(
            abi::R55_STR_REPEAT,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R60 to R62: the methods of a string (AZ-0171).
        let str_upper = module.add_function(
            abi::R60_STR_UPPER,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let str_split = module.add_function(
            abi::R61_STR_SPLIT,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let str_find = module.add_function(
            abi::R62_STR_FIND,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let str_ord = module.add_function(
            abi::R63_STR_ORD,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R16: `azro_status_t azro_err_type_check(azro_thread_t* ctx, const azro_value_t* v, uint32_t kinds)`.
        let type_check = module.add_function(
            abi::R16_ERR_TYPE_CHECK,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i32.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R23: `azro_status_t azro_list_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* elements, azro_value_t* out)`.
        let list_new = module.add_function(
            abi::R23_LIST_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), i64.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R45: `azro_status_t azro_tuple_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* elements, azro_value_t* out)`.
        let tuple_new = module.add_function(
            abi::R45_TUPLE_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), i64.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R24: `azro_status_t azro_list_len(azro_thread_t* ctx, const azro_value_t* list, uint64_t* out)`.
        let list_len = module.add_function(
            abi::R24_LIST_LEN,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R25: `azro_status_t azro_list_get(azro_thread_t* ctx, const azro_value_t* list, int64_t index, azro_value_t* out)`.
        let list_get = module.add_function(
            abi::R25_LIST_GET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R26: `azro_status_t azro_list_set(azro_thread_t* ctx, const azro_value_t* list, int64_t index, const azro_value_t* value)`.
        let list_set = module.add_function(
            abi::R26_LIST_SET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R27: `azro_status_t azro_list_append(azro_thread_t* ctx, const azro_value_t* list, const azro_value_t* value)`.
        let list_append = module.add_function(
            abi::R27_LIST_APPEND,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R28: `azro_status_t azro_dict_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* keys, const azro_value_t* values, azro_value_t* out)`.
        let dict_new = module.add_function(
            abi::R28_DICT_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), i64.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R29: `azro_status_t azro_dict_len(azro_thread_t* ctx, const azro_value_t* dict, uint64_t* out)`.
        let dict_len = module.add_function(
            abi::R29_DICT_LEN,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R30: `azro_status_t azro_dict_get(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, azro_value_t* out)`.
        let dict_get = module.add_function(
            abi::R30_DICT_GET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R31: `azro_status_t azro_dict_set(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, const azro_value_t* value)`.
        let dict_set = module.add_function(
            abi::R31_DICT_SET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R32: `azro_status_t azro_dict_has(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, uint8_t* out)`.
        let dict_has = module.add_function(
            abi::R32_DICT_HAS,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R13: `azro_status_t azro_dy_call(azro_thread_t* ctx, const azro_value_t* callee, uint64_t argc, const azro_value_t* argv, uint64_t kwargc, const azro_kwarg_t* kwargv, azro_value_t* out)` (AZ-0066).
        let dy_call = module.add_function(
            R13_DY_CALL,
            Self::fn_type(
                &void,
                &[
                    ptr.into(),
                    ptr.into(),
                    i64.into(),
                    ptr.into(),
                    i64.into(),
                    ptr.into(),
                    ptr.into(),
                ],
                Some(i32.into()),
            ),
            None,
        );
        // R12: `azro_status_t azro_dy_binop(azro_thread_t* ctx, int32_t op, const azro_value_t* l, const azro_value_t* r, azro_value_t* out)` (AZ-0354).
        let dy_binop = module.add_function(
            abi::R12_DY_BINOP,
            Self::fn_type(
                &void,
                &[ptr.into(), i32.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R38: `azro_status_t azro_list_map(azro_thread_t* ctx, const azro_value_t* list, const azro_value_t* callback, uint8_t filter, azro_value_t* out)` (AZ-0066).
        let list_map = module.add_function(
            R38_LIST_MAP,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), i8.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R39: `azro_status_t azro_closure_new(azro_thread_t* ctx, const azro_fn_desc_t* descriptor, uint64_t count, const azro_value_t* values, azro_value_t* out)` and
        // R40: `azro_status_t azro_closure_get(azro_thread_t* ctx, const azro_value_t* closure, uint64_t index, azro_value_t* out)` (AZ-0066, slice 2).
        let closure_new = module.add_function(
            R39_CLOSURE_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let closure_get = module.add_function(
            R40_CLOSURE_GET,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R46: `azro_status_t azro_class_new(azro_thread_t* ctx, const azro_class_desc_t* desc, const azro_value_t* base, azro_value_t* out)`,
        // R47: `azro_status_t azro_instance_new(azro_thread_t* ctx, const azro_value_t* class, uint64_t argc, const azro_value_t* argv, azro_value_t* out)`,
        // R48: `azro_status_t azro_instance_get(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, azro_value_t* out)`,
        // R49: `azro_status_t azro_instance_set(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, const azro_value_t* value)` and
        // R50: `azro_status_t azro_instance_call(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, uint64_t argc, const azro_value_t* argv, azro_value_t* out)` (AZ-0158).
        let class_new = module.add_function(
            R46_CLASS_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let instance_new = module.add_function(
            R47_INSTANCE_NEW,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            ),
            None,
        );
        let named = || {
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), i64.into(), ptr.into()],
                Some(i32.into()),
            )
        };
        let instance_get = module.add_function(R48_INSTANCE_GET, named(), None);
        let instance_set = module.add_function(R49_INSTANCE_SET, named(), None);
        let instance_call = module.add_function(
            R50_INSTANCE_CALL,
            Self::fn_type(
                &void,
                &[
                    ptr.into(),
                    ptr.into(),
                    ptr.into(),
                    i64.into(),
                    i64.into(),
                    ptr.into(),
                    ptr.into(),
                ],
                Some(i32.into()),
            ),
            None,
        );
        let not_indexable = module.add_function(
            abi::R37_NOT_INDEXABLE,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i8.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R33 to R36: each takes the thread, two boxes and a byte to write.
        let compared = || {
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), ptr.into(), ptr.into()],
                Some(i32.into()),
            )
        };
        // Declared for every module; R12 calls R33 for a list or a tuple on
        // the right of `in` since AZ-0354, so the lowering reads no field.
        let _list_has = module.add_function(abi::R33_LIST_HAS, compared(), None);
        let is_same = module.add_function(abi::R34_IS_SAME, compared(), None);
        let value_eq = module.add_function(abi::R35_VALUE_EQ, compared(), None);
        let str_contains = module.add_function(abi::R36_STR_CONTAINS, compared(), None);
        let floor = module.add_function(
            abi::LLVM_FLOOR_F64,
            Self::fn_type(&void, &[f64.into()], Some(f64.into())),
            None,
        );
        let pow = module.add_function(
            abi::LLVM_POW_F64,
            Self::fn_type(&void, &[f64.into(), f64.into()], Some(f64.into())),
            None,
        );
        let sqrt = module.add_function(
            abi::LLVM_SQRT_F64,
            Self::fn_type(&void, &[f64.into()], Some(f64.into())),
            None,
        );
        // R20: `azro_status_t azro_mem_block_alloc(azro_thread_t* ctx, void** out,
        // int64_t size, int64_t align, int32_t allocator)` (AZ-0145).
        let mem_alloc = module.add_function(
            abi::R20_MEM_BLOCK_ALLOC,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), i64.into(), i32.into()],
                Some(i32.into()),
            ),
            None,
        );
        // R21: `void azro_mem_block_release(azro_thread_t* ctx, void* address,
        // int64_t size, int64_t align, int32_t allocator)`.
        let mem_release = module.add_function(
            abi::R21_MEM_BLOCK_RELEASE,
            Self::fn_type(
                &void,
                &[ptr.into(), ptr.into(), i64.into(), i64.into(), i32.into()],
                None,
            ),
            None,
        );
        Self {
            i1,
            i8,
            i32,
            i64,
            f64,
            void,
            value,
            thread,
            print_value,
            floor_div,
            rem,
            raise,
            str_cmp_boxes,
            memcmp,
            concat,
            release,
            type_check,
            list_new,
            tuple_new,
            list_len,
            list_get,
            list_set,
            list_append,
            dict_new,
            dict_len,
            dict_get,
            dict_set,
            dict_has,
            dy_call,
            list_map,
            closure_new,
            closure_get,
            param,
            fn_desc,
            class_new,
            instance_new,
            instance_get,
            instance_set,
            instance_call,
            class_field,
            class_method,
            class_desc,
            not_indexable,
            global_register: None,
            global_store: None,
            undefined_name: None,
            err_take: None,
            value_text: None,
            str_get,
            str_slice,
            str_len,
            str_repeat,
            str_upper,
            str_split,
            str_find,
            str_ord,
            int_chr: None,
            int_hex: None,
            dict_keys: None,
            type_name: None,
            str_parse_int: None,
            str_parse_float: None,
            err_restore: None,
            err_raise_value: None,
            err_type: None,
            dy_unop: None,
            dy_truthy: None,
            dy_binop,
            is_same,
            value_eq,
            str_contains,
            mem_alloc,
            mem_release,
            floor,
            pow,
            sqrt,
            ptr,
        }
    }

    /// The LLVM type of a value inside a function, `None` for `none`. An
    /// owner or a reference of the explicit domain is a pointer: the slot
    /// of the owner local, or the address of the reference.
    fn scalar(&self, ty: &Type) -> Result<Option<BasicTypeEnum<'ctx>>, &'static str> {
        match ty {
            Type::Int => Ok(Some(self.i64.into())),
            Type::Bool => Ok(Some(self.i1.into())),
            Type::Float => Ok(Some(self.f64.into())),
            Type::Dynamic | Type::Union(_) | Type::Str | Type::Function => {
                Ok(Some(self.value.into()))
            }
            Type::None => Ok(None),
            Type::Own { .. } | Type::Ref { .. } => Ok(Some(self.ptr.into())),
        }
    }

    /// The LLVM type of a value at a function boundary (ABI 4.1): a `bool`
    /// is one byte. An owner or a reference of the explicit domain never
    /// crosses one (V12; AZ-0145, section 3.6, rule 3).
    fn boundary(&self, ty: &Type) -> Result<Option<BasicTypeEnum<'ctx>>, &'static str> {
        match ty {
            Type::Bool => Ok(Some(self.i8.into())),
            Type::Own { .. } | Type::Ref { .. } => Err(EXPLICIT_BOUNDARY),
            other => self.scalar(other),
        }
    }
}

/// The instructions of 4.1 to 4.12 whose lowering has an error edge to the
/// `err` block (the Raises column): the same rows as the verifier's V6.
fn raises(op: &Op) -> bool {
    matches!(
        op,
        Op::Unbox { .. }
            | Op::LoadGlobal { .. }
            | Op::LoadLocal { .. }
            | Op::DynTruthy { .. }
            | Op::Binary {
                op: BinaryOp::IShl
                    | BinaryOp::IShr
                    | BinaryOp::ITrueDiv
                    | BinaryOp::IFloorDiv
                    | BinaryOp::IMod
                    | BinaryOp::FDiv
                    | BinaryOp::FFloorDiv
                    | BinaryOp::FMod,
                ..
            }
            | Op::Call { .. }
            | Op::ErrTake
            // R51 returns a status (AZ-0161); R56 to R59 return one too (AZ-0165).
            | Op::ValueText { .. }
            // R52 to R55 return a status (AZ-0164), and R60 to R62 too (AZ-0171).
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
            | Op::DynCall { .. }
            | Op::Print { .. }
            // R12 returns a status (AZ-0354): a type error takes the error edge.
            | Op::DynBinop { .. }
            | Op::DynUnop { .. }
            // R20 returns a status: a failed allocation takes the error edge.
            | Op::MemBlockAlloc { .. }
            // The list services return a status (R23 to R27) and the dict
            // services too (R28 to R32); R45 returns one for a tuple (AZ-0159).
            | Op::ListNew { .. }
            | Op::TupleNew { .. }
            | Op::ListLen { .. }
            | Op::ListGet { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::DictNew { .. }
            | Op::DictLen { .. }
            | Op::DictGet { .. }
            | Op::DictSet { .. }
            | Op::DictHas { .. }
            // R38 returns a status (AZ-0066): the error edge on a failure.
            | Op::ListMap { .. }
            | Op::ListFilter { .. }
            // R39 and R40 return a status (AZ-0066, slice 2).
            | Op::FnClosure { .. }
            | Op::ClosureGet { .. }
            // R46 to R50 return a status (AZ-0158): the error edge on a
            // failed creation, a missing attribute or an error of a method.
            | Op::ClassNew { .. }
            | Op::InstanceNew { .. }
            | Op::InstanceGet { .. }
            | Op::InstanceSet { .. }
            | Op::InstanceCall { .. }
    )
}

/// The blocks of a function that lower: those an edge from `entry` reaches,
/// and the `err` block when a reachable block raises (V6 guarantees it then
/// exists). An unreachable block generates no code and passes no edge.
fn reachable_blocks(function: &Function) -> HashSet<&str> {
    let by_label: HashMap<&str, &Block> = function
        .blocks
        .iter()
        .map(|block| (block.label.as_str(), block))
        .collect();
    let mut seen: HashSet<&str> = HashSet::new();
    let mut pending: Vec<&str> = vec!["entry"];
    let mut raises_somewhere = false;
    while let Some(label) = pending.pop() {
        let Some(block) = by_label.get(label) else {
            continue;
        };
        if !seen.insert(block.label.as_str()) {
            continue;
        }
        raises_somewhere |= block
            .instrs
            .iter()
            .any(|instruction| raises(&instruction.op));
        // The catch target of a call is an edge of its block (AZ-0157).
        for instruction in &block.instrs {
            if let Op::Call {
                catch: Some(target),
                ..
            } = &instruction.op
            {
                pending.push(target.as_str());
            }
        }
        match &block.term {
            Terminator::Jump { target, .. } => pending.push(target.as_str()),
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                pending.push(then_edge.target.as_str());
                pending.push(else_edge.target.as_str());
            }
            Terminator::Ret { .. } | Terminator::RetErr => {}
            Terminator::Raise { .. }
            | Terminator::RaiseType { .. }
            | Terminator::RaiseUndefined { .. }
            | Terminator::RaiseErr { .. }
            | Terminator::RaiseValue { .. } => {
                raises_somewhere = true;
                pending.push("err");
            }
        }
    }
    if raises_somewhere && by_label.contains_key("err") {
        seen.insert("err");
    }
    seen
}

/// The LLVM name of a block of a function: the IR `entry` is `body`, after
/// the prologue `entry`; every other label is escaped with a prefix.
fn block_name(label: &str) -> String {
    match label {
        "entry" => "body".to_owned(),
        other => format!("b_{}", abi::escape_name(other)),
    }
}

/// The distinct texts of the `const.str` instructions of the module, in the
/// order of their first use in the module: the order in which
/// [`lower_module`] numbers their constants.
fn string_literals(ir: &IrModule) -> Vec<&str> {
    let texts = ir
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::ConstStr(text) => Some(text.as_str()),
            _ => None,
        });
    let mut distinct: Vec<&str> = Vec::new();
    for text in texts {
        if !distinct.contains(&text) {
            distinct.push(text);
        }
    }
    distinct
}

/// The name of the binding a module-level slot holds the box of (AZ-0149):
/// the slot `global.<name>`, which the printer writes `$global.<name>`,
/// names the binding `<name>`. A slot outside that form names itself.
fn binding_name(slot: &str) -> &str {
    slot.strip_prefix("global.").unwrap_or(slot)
}

/// Lowers one verified Typed IR module to an LLVM module of `context`.
///
/// The module holds no plan of releases: a function that holds a `mem.*`
/// instruction of the explicit domain is refused, since the lowering never
/// releases an owner without the tables of the ownership analysis
/// ([`lower_module_with_releases`] lowers a module with them).
pub fn lower_module<'ctx>(
    context: &'ctx Context,
    ir: &IrModule,
) -> Result<Module<'ctx>, LoweringError> {
    lower_module_with_releases(context, ir, &BTreeMap::new())
}

/// The reason a managed instruction is refused inside a function published
/// as `mem explicit`.
const MANAGED_IN_EXPLICIT: &str = "a managed instruction inside a function published as `mem explicit`: \
                                   the function creates no managed object, and its call path does no \
                                   work of the collector";

/// The reason a call of a function that touches a managed object is refused
/// inside a function published as `mem explicit` (VERIFY-52, condition 1).
const MANAGED_CALLEE_IN_EXPLICIT: &str = "a call of a function that creates or reads a managed object, \
                                          directly or through its own callees, inside a function \
                                          published as `mem explicit`: the callee puts a managed \
                                          object on the call path of its caller, and the call path \
                                          of an explicit function does no work of the collector";

/// The first instruction of `function` that puts a managed object on its call
/// path, if any: a managed instruction, or a `call` of a function of
/// `managed` ([`azro_ir::managed::managed_functions`]) whose result is a
/// scalar: the callee
/// creates or reads the managed object on the call path of `function`
/// (VERIFY-52, condition 1). The label of its block, its index in the block,
/// its text and the reason of its refusal.
fn managed_instruction<'a>(
    function: &'a Function,
    managed: &BTreeSet<&str>,
) -> Option<(&'a str, usize, String, &'static str)> {
    function.blocks.iter().find_map(|block| {
        block
            .instrs
            .iter()
            .enumerate()
            .find_map(|(index, instruction)| {
                let direct = azro_ir::managed::is_managed_instruction(instruction);
                let callee = azro_ir::managed::calls_managed_function(instruction, managed);
                (direct || callee).then(|| {
                    (
                        block.label.as_str(),
                        index,
                        instruction_text(instruction),
                        if direct {
                            MANAGED_IN_EXPLICIT
                        } else {
                            MANAGED_CALLEE_IN_EXPLICIT
                        },
                    )
                })
            })
    })
}

/// The role of a module in the program its unit belongs to: what the object
/// of the unit exposes to the other units (AZ-0305; the design of the
/// multi-file build, its section 4).
///
/// A program is linked from one object per unit. The object of the entry
/// unit defines `azro_program_main`, which the runtime calls (ABI 4.2); the
/// object of a unit that is not the entry defines its module body under the
/// mangling of `module` in the unit (R-V5). A definition the unit exports has
/// external linkage under its mangled name, and so has its dynamic entry
/// (R-V2); a definition the unit does not export stays internal to the
/// object of its unit (R-V1). A module lowered without a role is lowered as
/// the entry unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitRole {
    /// Whether the unit is the entry of the program.
    pub entry: bool,
    /// The names, as the Typed IR writes them, of the definitions of the
    /// unit that the other units may call: the names the `export` statements
    /// of its file mark ([`azro_verify_pipeline::TranslatedModule::exports`]).
    pub exports: BTreeSet<String>,
}

impl UnitRole {
    /// The entry unit of a program, which exports none of its definitions:
    /// the role of a module lowered without one.
    #[must_use]
    pub fn entry() -> Self {
        Self {
            entry: true,
            exports: BTreeSet::new(),
        }
    }
}

/// The name of the LLVM function of `function`, a function of the unit
/// `module` lowered with `role`, and its linkage: the decision the loop
/// over the functions of a module makes for each of them.
///
/// A function without a block is a declaration (AZ-0303, V17): it names a
/// function of another unit by its symbol, the name `abi::mangle_function`
/// gave it there. The LLVM declaration takes that name as it is, with
/// external linkage, whatever the role: the linker resolves it to the
/// definition of its unit.
///
/// The module body (`@module`) is the entry of the object of its unit, with
/// external linkage: the entry unit defines it as `azro_program_main`, which
/// the runtime calls (ABI 4.2), and a unit that is not the entry defines it
/// under the mangling of `module` in its own module, which the initialization
/// of the program calls (R-V5).
///
/// A definition is mangled with the name of its unit. It has external
/// linkage when the unit exports it (R-V2) and internal linkage otherwise
/// (R-V1): no other unit can name it, and the linker cannot see it.
fn symbol_of(function: &Function, module: &str, role: &UnitRole) -> (String, Linkage) {
    let is_declaration = function.blocks.is_empty();
    let is_module_body = function.name.as_str() == MODULE_BODY;
    let name = if is_module_body && role.entry {
        abi::PROGRAM_ENTRY.to_owned()
    } else if is_declaration {
        function.name.as_str().to_owned()
    } else {
        abi::mangle_function(module, function.name.as_str())
    };
    let external =
        is_module_body || is_declaration || role.exports.contains(function.name.as_str());
    (
        name,
        if external {
            Linkage::External
        } else {
            Linkage::Internal
        },
    )
}

/// Lowers one verified Typed IR module to an LLVM module of `context`, with
/// the publication of each `mem explicit` function of the module: its
/// ownership analysis and the correspondence with the IR
/// (`azro_verify_pipeline::translate_module_with_ownership`). A function
/// that holds a `mem.*` instruction and has no publication is refused: the
/// plan of its releases cannot be built, and nothing is lowered through a
/// fallback. A published function that holds a managed instruction
/// (`dyn.binop`, a list form) is refused too, before its plan is built: the
/// translation refuses each of them by name, and the lowering does not
/// depend on that check alone.
///
/// The module is lowered as the entry unit of a program ([`UnitRole::entry`]):
/// [`lower_module_with_role`] lowers it with another role.
pub fn lower_module_with_releases<'ctx>(
    context: &'ctx Context,
    ir: &IrModule,
    explicit: &BTreeMap<String, ExplicitFunction>,
) -> Result<Module<'ctx>, LoweringError> {
    lower_module_with_role(context, ir, explicit, &UnitRole::entry())
}

/// Puts in `module` the reference of every generated object to the version
/// marker of the ABI (ABI 7; [`abi::ABI_VERSION_SYMBOL`]): the guard of the
/// major version at the link.
///
/// The module declares the marker, as the runtime defines it, and a private
/// constant holds its address. The constant is in `llvm.compiler.used`, so
/// the pipeline of optimisation keeps it although nothing reads it, and the
/// object keeps an undefined reference to the marker: a linker refuses the
/// object against a runtime that does not define the marker, on every
/// linker, before anything runs. The declaration alone would not do: a
/// declaration nothing reads leaves nothing in the object. The list is in
/// the `llvm.metadata` section, where the code generator expects it and
/// emits nothing of it; outside that section it reports the list as an
/// unknown variable. A unit that is not the entry takes the reference as
/// the entry does, since every object of a program is linked. The check of
/// R1 at run time stands behind the guard.
fn reference_abi_version_marker<'ctx>(context: &'ctx Context, module: &Module<'ctx>) {
    let marker = module.add_global(context.i32_type(), None, abi::ABI_VERSION_SYMBOL);
    marker.set_constant(true);
    let ptr = context.ptr_type(inkwell::AddressSpace::default());
    let reference = module.add_global(ptr, None, ABI_VERSION_REFERENCE);
    reference.set_initializer(&marker.as_pointer_value());
    reference.set_linkage(Linkage::Private);
    reference.set_constant(true);
    // Nothing else of the lowering puts a global in the list: a second global
    // of that name would be renamed, and nothing would keep its member.
    assert!(
        module.get_global(COMPILER_USED).is_none(),
        "the module already holds `{COMPILER_USED}`"
    );
    let used = module.add_global(ptr.array_type(1), None, COMPILER_USED);
    used.set_initializer(&ptr.const_array(&[reference.as_pointer_value()]));
    used.set_linkage(Linkage::Appending);
    used.set_section(Some(METADATA_SECTION));
}

/// [`lower_module_with_releases`] with `role`, the role of the module in the
/// program its unit belongs to: the linkage of every function of the LLVM
/// module follows it ([`UnitRole`]).
pub fn lower_module_with_role<'ctx>(
    context: &'ctx Context,
    ir: &IrModule,
    explicit: &BTreeMap<String, ExplicitFunction>,
    role: &UnitRole,
) -> Result<Module<'ctx>, LoweringError> {
    if let Err(report) = azro_ir::verify::verify_module(ir) {
        return Err(LoweringError::TypedIr(report.to_string()));
    }
    let module = context.create_module(&ir.name);
    let mut abi = Abi::declare(context, &module);
    // The reference to the version marker of the ABI, for every module
    // whatever its role (ABI 7).
    reference_abi_version_marker(context, &module);
    // The LLVM global of every module-level slot (AZ-0149; TYPED_IR 4.3): a
    // private global of the box type, initialised with the all-zero box
    // `AZVK_INVALID`, which the module body fills before its first call.
    let mut globals: HashMap<&str, PointerValue<'ctx>> = HashMap::new();
    // The global handle of every module-level binding (AZ-0160): a private
    // word, zero until the first registration of the binding and the handle of
    // its slot of the global root table from then on, so a later store finds
    // the slot instead of registering a second one.
    let mut global_handles: HashMap<&str, PointerValue<'ctx>> = HashMap::new();
    for slot in &ir.slots {
        let name = format!("azro.global.{}", abi::escape_name(slot.name.as_str()));
        let global = module.add_global(abi.value, None, &name);
        global.set_initializer(&abi.value.const_zero());
        global.set_linkage(Linkage::Private);
        globals.insert(slot.name.as_str(), global.as_pointer_value());
        let handle = module.add_global(
            abi.i64,
            None,
            &format!(
                "azro.global.handle.{}",
                abi::escape_name(slot.name.as_str())
            ),
        );
        handle.set_initializer(&abi.i64.const_zero());
        handle.set_linkage(Linkage::Private);
        global_handles.insert(slot.name.as_str(), handle.as_pointer_value());
    }
    // The registration in the global root table, the store into the slot of a
    // binding, and the service that names a binding read before its store,
    // are declared for a module with module-level slots alone: the LLVM
    // module of a program without them is unchanged.
    if !ir.slots.is_empty() {
        let ptr = BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default()));
        abi.global_register = Some(module.add_function(
            GLOBAL_REGISTER,
            Abi::fn_type(
                &abi.void,
                &[ptr, BasicTypeEnum::IntType(abi.i64), ptr],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
        abi.global_store = Some(module.add_function(
            GLOBAL_STORE,
            Abi::fn_type(
                &abi.void,
                &[
                    ptr,
                    BasicTypeEnum::IntType(abi.i64),
                    BasicTypeEnum::IntType(abi.i64),
                ],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
        abi.undefined_name = Some(module.add_function(
            UNDEFINED_NAME,
            Abi::fn_type(
                &abi.void,
                &[ptr, ptr, BasicTypeEnum::IntType(abi.i64)],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
    }
    // R10 (AZ-0343), the type error of two operand boxes, declared for a
    // module that holds a `raise.type` alone: the LLVM module of a program
    // without one is unchanged, and a proved concatenation declares no R10.
    if ir.functions.iter().any(|function| {
        function
            .blocks
            .iter()
            .any(|block| matches!(block.term, Terminator::RaiseType { .. }))
    }) {
        abi.err_type = Some(module.add_function(
            abi::R10_ERR_TYPE,
            Abi::fn_type(
                &abi.void,
                &[
                    BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                    BasicTypeEnum::IntType(abi.i32),
                    BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                    BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                ],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
    }
    // R11 and R15 (AZ-0360), the dynamic unary operation and the truthiness
    // of a box, declared for a module that holds the row alone: the LLVM
    // module of a program without them is unchanged, and a static program
    // declares neither.
    let holds = |row: fn(&azro_ir::Op) -> bool| {
        ir.functions.iter().any(|function| {
            function
                .blocks
                .iter()
                .any(|block| block.instrs.iter().any(|instruction| row(&instruction.op)))
        })
    };
    let ptr = BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default()));
    if holds(|op| matches!(op, azro_ir::Op::DynUnop { .. })) {
        abi.dy_unop = Some(module.add_function(
            abi::R11_DY_UNOP,
            Abi::fn_type(
                &abi.void,
                &[ptr, BasicTypeEnum::IntType(abi.i32), ptr, ptr],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
    }
    if holds(|op| matches!(op, azro_ir::Op::DynTruthy { .. })) {
        abi.dy_truthy = Some(module.add_function(
            abi::R15_DY_TRUTHY,
            Abi::fn_type(
                &abi.void,
                &[ptr, ptr, ptr],
                Some(BasicTypeEnum::IntType(abi.i32)),
            ),
            None,
        ));
    }
    // R42 to R44 (AZ-0157), declared for every module.
    abi.err_take = Some(module.add_function(
        ERR_TAKE,
        Abi::fn_type(
            &abi.void,
            &[
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
            ],
            Some(BasicTypeEnum::IntType(abi.i32)),
        ),
        None,
    ));
    // R56 to R59 (AZ-0165): the conversions of the built-ins.
    {
        let ptr = BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default()));
        let status = Some(BasicTypeEnum::IntType(abi.i32));
        abi.dict_keys = Some(module.add_function(
            abi::R56_DICT_KEYS,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
        abi.type_name = Some(module.add_function(
            abi::R57_TYPE_NAME,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
        abi.str_parse_int = Some(module.add_function(
            abi::R58_STR_PARSE_INT,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
        abi.str_parse_float = Some(module.add_function(
            abi::R59_STR_PARSE_FLOAT,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
    }
    // R64 and R65 (AZ-0342): the string of a code point and the hexadecimal
    // of an `int`.
    {
        let ptr = BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default()));
        let status = Some(BasicTypeEnum::IntType(abi.i32));
        abi.int_chr = Some(module.add_function(
            abi::R64_INT_CHR,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
        abi.int_hex = Some(module.add_function(
            abi::R65_INT_HEX,
            Abi::fn_type(&abi.void, &[ptr, ptr, ptr], status),
            None,
        ));
    }
    // R51 (AZ-0161): the text of a value as a managed string.
    abi.value_text = Some(module.add_function(
        abi::R51_VALUE_TEXT,
        Abi::fn_type(
            &abi.void,
            &[
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
            ],
            Some(BasicTypeEnum::IntType(abi.i32)),
        ),
        None,
    ));
    abi.err_restore = Some(module.add_function(
        ERR_RESTORE,
        Abi::fn_type(
            &abi.void,
            &[
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                BasicTypeEnum::IntType(abi.i32),
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
            ],
            Some(BasicTypeEnum::IntType(abi.i32)),
        ),
        None,
    ));
    abi.err_raise_value = Some(module.add_function(
        ERR_RAISE_VALUE,
        Abi::fn_type(
            &abi.void,
            &[
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
                BasicTypeEnum::PointerType(context.ptr_type(inkwell::AddressSpace::default())),
            ],
            Some(BasicTypeEnum::IntType(abi.i32)),
        ),
        None,
    ));
    let builder = context.create_builder();
    let mut functions: HashMap<&str, FunctionValue<'_>> = HashMap::new();
    for function in &ir.functions {
        if let Some(slot) = function.slots.first() {
            return Err(unsupported(
                format!("@{}", function.name.as_str()),
                format!("slot {}", slot.name),
                "function-local slots are outside the slice",
            ));
        }
        let position = format!("@{}", function.name.as_str());
        let mut params: Vec<BasicTypeEnum<'ctx>> = vec![BasicTypeEnum::PointerType(
            context.ptr_type(inkwell::AddressSpace::default()),
        )];
        for param in &function.params {
            let ty = abi
                .boundary(&param.ty)
                .map_err(|reason| {
                    unsupported(
                        position.clone(),
                        format!("parameter {} of type {}", param.name, param.ty),
                        reason,
                    )
                })?
                .expect("int, bool or a box has a type");
            params.push(ty);
        }
        let result = abi.boundary(&function.result).map_err(|reason| {
            unsupported(position, format!("result type {}", function.result), reason)
        })?;
        let (name, linkage) = symbol_of(function, &ir.name, role);
        let value = module.add_function(
            &name,
            Abi::fn_type(&abi.void, &params, result),
            Some(linkage),
        );
        functions.insert(function.name.as_str(), value);
    }
    // The plan of the releases of each explicit function, built before any
    // function lowers: a function that holds a form of the domain without a
    // publication is refused here (AZ-0145, section 3.6, rule 11).
    let managed = azro_ir::managed::managed_functions(&ir.functions);
    let mut plans: BTreeMap<&str, ReleasePlan> = BTreeMap::new();
    for function in &ir.functions {
        let position = format!("@{}", function.name.as_str());
        // A function the tables publish as `mem explicit` holds no managed
        // instruction (AZ-0145; the decision (226) of the Director: the call
        // path of an explicit program does no work of the collector) and
        // calls no function that touches a managed object, directly or
        // through its own callees (VERIFY-52, condition 1): the callee would
        // create or read it on the call path of the explicit function. The
        // translation refuses each managed instruction by name
        // (E-MEM-MANAGED); the lowering refuses it too, whatever its plan,
        // so that an emitter admitted without that check of the domain
        // cannot open the path silently.
        if let Some((block, index, text, reason)) = managed_instruction(function, &managed)
            && explicit.contains_key(function.name.as_str())
        {
            return Err(unsupported(
                format!("{position}/{block}/{index}"),
                format!("{text} in {}", function.name.as_str()),
                reason,
            ));
        }
        let holds = function
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .any(|instruction| {
                matches!(
                    instruction.op,
                    Op::MemBlockAlloc { .. }
                        | Op::MemBlockBorrow { .. }
                        | Op::MemBlockRead { .. }
                        | Op::MemBlockRelease { .. }
                )
            });
        match (explicit.get(function.name.as_str()), holds) {
            (Some(published), _) => {
                // The exits the plan lowers (AZ-0145): the exits by `return`
                // and the ladder of the block of error handling, first in
                // the `err` block. The other two are refused by name: a jump
                // that leaves the scope of its source, and the return of an
                // error in an ordinary block. Each would lower as the exit
                // by `return` does, before the terminator of its block, once
                // the forms that produce one are admitted in the domain (a
                // `break` or a `continue` out of a scope; a `fail`).
                let plan =
                    release_plan::plan(function, published).map_err(|error| match error {
                        PlanError::ExitNotLowered { .. } => unsupported(
                            position,
                            format!("the ownership analysis of {}", function.name.as_str()),
                            "the analysis places a release on an exit the lowering does not lower: \
                             an owner still held where the scope it is declared in ends, or the \
                             return of an error in an ordinary block",
                        ),
                        // The other failures of the plan are errors of the compiler:
                        // the translation and the analysis disagree.
                        error => LoweringError::Plan {
                            position,
                            message: format!(
                                "the plan of the releases of {} cannot be built: {error}",
                                function.name.as_str()
                            ),
                        },
                    })?;
                plans.insert(function.name.as_str(), plan);
            }
            (None, true) => {
                return Err(unsupported(
                    position,
                    format!(
                        "a form of the explicit memory domain in {}",
                        function.name.as_str()
                    ),
                    "a `mem.*` instruction in a function the ownership analysis does not cover: \
                     translate the module with `translate_module_with_ownership`",
                ));
            }
            (None, false) => {}
        }
    }
    // The private constant of every string literal of the module (ABI 3.2):
    // one per distinct text, numbered in order of first use and read by
    // every function. Like `functions`, the map is built here and only read
    // by the lowering: through a mutable reference the struct would be
    // invariant in `'ctx`, and the borrow checker then refuses the locals,
    // which are borrowed for less than `'ctx`.
    let mut strings: HashMap<&str, PointerValue<'ctx>> = HashMap::new();
    for text in string_literals(ir) {
        let name = format!("{}{}", abi::STR_CONSTANT_PREFIX, strings.len() + 1);
        let ty = abi.i8.array_type(text.len() as u32);
        let global = module.add_global(ty, None, &name);
        if text.is_empty() {
            // The empty literal is the zero constant of `[0 x i8]`: no byte
            // is given to the constructor of string constants.
            global.set_initializer(&ty.const_zero());
        } else {
            global.set_initializer(&context.const_string(text.as_bytes(), false));
        }
        global.set_linkage(Linkage::Private);
        global.set_constant(true);
        global.set_alignment(1);
        strings.insert(text, global.as_pointer_value());
    }
    // The bytes of the name of each module-level binding (AZ-0149): the text
    // R41 names when a function reads the binding before the module body
    // stored it. Read through the same map as the literals, under a prefix
    // of their own, so the constants of the literals keep their names.
    let mut names = 0;
    for slot in &ir.slots {
        let name = binding_name(slot.name.as_str());
        if strings.contains_key(name) {
            continue;
        }
        names += 1;
        let ty = abi.i8.array_type(name.len() as u32);
        let global = module.add_global(ty, None, &format!("{GLOBAL_NAME_PREFIX}{names}"));
        if name.is_empty() {
            // As for the empty literal: no byte is given to the constructor.
            global.set_initializer(&ty.const_zero());
        } else {
            global.set_initializer(&context.const_string(name.as_bytes(), false));
        }
        global.set_linkage(Linkage::Private);
        global.set_constant(true);
        global.set_alignment(1);
        strings.insert(name, global.as_pointer_value());
    }
    // The bytes of the name of every attribute the forms of the class read,
    // store or call (AZ-0158): R48 to R50 take the address and the length of
    // the name, as R41 takes those of a binding. Under a prefix of their own,
    // in the same map as the literals.
    let mut attributes = 0;
    for name in attribute_names(ir) {
        if strings.contains_key(name) {
            continue;
        }
        attributes += 1;
        let ty = abi.i8.array_type(name.len() as u32);
        let global = module.add_global(
            ty,
            None,
            &format!("{ATTRIBUTE_CONSTANT_PREFIX}{attributes}"),
        );
        if name.is_empty() {
            global.set_initializer(&ty.const_zero());
        } else {
            global.set_initializer(&context.const_string(name.as_bytes(), false));
        }
        global.set_linkage(Linkage::Private);
        global.set_constant(true);
        global.set_alignment(1);
        strings.insert(name, global.as_pointer_value());
    }
    // The string analysis of the module (AZ-0140): the plan of each function
    // under what its callees return, computed once.
    let string_plans = azro_ir::strings::ModuleStrings::new(ir);
    // The functions a `fn.ref` names (AZ-0066, slice 1): each gets a dynamic
    // entry (4.1), declared here and lowered after the static forms, and the
    // private constant of its descriptor (4.4), declared here so that every
    // `fn.ref` of the module takes its address, and initialised last, once
    // the entry exists.
    let ptr = context.ptr_type(inkwell::AddressSpace::default());
    let entry_type = Abi::fn_type(
        &abi.void,
        &[
            ptr.into(),
            abi.i64.into(),
            ptr.into(),
            abi.i64.into(),
            ptr.into(),
        ],
        Some(abi.value.into()),
    );
    let mut referenced: BTreeSet<&str> = BTreeSet::new();
    for instruction in ir
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
    {
        // A function a `fn.ref` names and a lifted lambda a `fn.closure`
        // names (AZ-0066, slice 2) both take a descriptor.
        if let Some(callee) = instruction.op.referenced_function() {
            referenced.insert(callee.as_str());
        }
    }
    // Every method of every class takes a descriptor too (AZ-0158): R50
    // calls it through the body of R13 as a plain function, and the static
    // class descriptor names it.
    for (_, function) in ir.classes.iter().flat_map(|class| class.methods.iter()) {
        referenced.insert(function.as_str());
    }
    // The lifted functions reached through a closure alone: their descriptor
    // lists the parameters of the lambda, since R13 hands the environment to
    // the entry as a first argument the arity check does not count.
    let closures: BTreeSet<&str> = ir
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::FnClosure { callee, .. } => Some(callee.as_str()),
            _ => None,
        })
        .collect();
    let mut descriptors: HashMap<&str, PointerValue<'ctx>> = HashMap::new();
    let mut described: Vec<(&str, FunctionValue<'ctx>, GlobalValue<'ctx>)> = Vec::new();
    for name in &referenced {
        let referenced_function = ir
            .functions
            .iter()
            .find(|function| function.name.as_str() == *name)
            .ok_or_else(|| {
                LoweringError::TypedIr(format!(
                    "fn.ref names @{name}, which is not a function of the module"
                ))
            })?;
        // A declaration (AZ-0303) has no body a dynamic entry could bind
        // (V17 refuses the `fn.ref`, the `fn.closure` and the method that
        // would name one): no entry is built from blocks the unit lacks.
        if referenced_function.blocks.is_empty() {
            return Err(LoweringError::TypedIr(format!(
                "the dynamic entry of @{name}: a declaration has no body in this unit"
            )));
        }
        let escaped = abi::escape_name(name);
        // The dynamic entry of a definition the unit exports has external
        // linkage, as its definition does (R-V2); every other one stays
        // internal to the object of its unit (R-V1).
        let linkage = if role.exports.contains(*name) {
            Linkage::External
        } else {
            Linkage::Internal
        };
        let entry = module.add_function(
            &dynamic_entry_name(&ir.name, name),
            entry_type,
            Some(linkage),
        );
        let descriptor =
            module.add_global(abi.fn_desc, None, &format!("{DESCRIPTOR_PREFIX}{escaped}"));
        descriptors.insert(name, descriptor.as_pointer_value());
        described.push((name, entry, descriptor));
    }
    // The private constant of the static class descriptor of every class of
    // the module (AZ-0158), declared here so that every `class.new` takes its
    // address, and initialised last, once the descriptors of the methods exist.
    let mut class_descriptors: HashMap<&str, PointerValue<'ctx>> = HashMap::new();
    let mut class_globals: Vec<(&str, GlobalValue<'ctx>)> = Vec::new();
    for class in &ir.classes {
        let escaped = abi::escape_name(class.name.as_str());
        let global = module.add_global(
            abi.class_desc,
            None,
            &format!("{CLASS_DESCRIPTOR_PREFIX}{escaped}"),
        );
        class_descriptors.insert(class.name.as_str(), global.as_pointer_value());
        class_globals.push((class.name.as_str(), global));
    }
    for function in &ir.functions {
        // A declaration (AZ-0303) has no body: the LLVM module holds its
        // external declaration alone, and no prologue is built for it.
        if function.blocks.is_empty() {
            continue;
        }
        FunctionLowerer {
            context,
            builder: &builder,
            abi: &abi,
            functions: &functions,
            strings: &strings,
            globals: &globals,
            global_handles: &global_handles,
            module: ir,
            ir: function,
            value: functions[function.name.as_str()],
            prologue: None,
            values: HashMap::new(),
            types: HashMap::new(),
            blocks: HashMap::new(),
            phis: HashMap::new(),
            reachable: reachable_blocks(function),
            err_block: None,
            old_depth: None,
            entry_term: None,
            fresh: 0,
            plan: string_plans.plan(function).clone(),
            handle_slots: Vec::new(),
            handle_of: HashMap::new(),
            store_releases: None,
            binding_releases: None,
            temporary_releases: None,
            last_use_releases: None,
            release_plan: plans.remove(function.name.as_str()),
            owner_slots: HashMap::new(),
            owner_of_value: HashMap::new(),
            flag_slots: Vec::new(),
            flag_of_id: HashMap::new(),
            shape: Shape::Static,
            descriptors: &descriptors,
            class_descriptors: &class_descriptors,
        }
        .lower()?;
    }
    // The dynamic entries (4.1): the body of each referenced function a
    // second time, without the bracket, binding its parameters from the
    // argument array and returning its result as a box. R13 runs the bracket.
    for (name, entry, _) in &described {
        let function = ir
            .functions
            .iter()
            .find(|function| function.name.as_str() == *name)
            .expect("a referenced function of the module");
        let position = format!("@{}", function.name.as_str());
        FunctionLowerer {
            context,
            builder: &builder,
            abi: &abi,
            functions: &functions,
            strings: &strings,
            module: ir,
            ir: function,
            value: *entry,
            prologue: None,
            values: HashMap::new(),
            types: HashMap::new(),
            blocks: HashMap::new(),
            phis: HashMap::new(),
            reachable: reachable_blocks(function),
            err_block: None,
            old_depth: None,
            entry_term: None,
            fresh: 0,
            plan: string_plans.plan(function).clone(),
            handle_slots: Vec::new(),
            handle_of: HashMap::new(),
            store_releases: None,
            binding_releases: None,
            temporary_releases: None,
            last_use_releases: None,
            release_plan: None,
            owner_slots: HashMap::new(),
            owner_of_value: HashMap::new(),
            flag_slots: Vec::new(),
            flag_of_id: HashMap::new(),
            shape: Shape::Dynamic,
            descriptors: &descriptors,
            class_descriptors: &class_descriptors,
            globals: &globals,
            global_handles: &global_handles,
        }
        .lower()
        .map_err(|error| match error {
            LoweringError::Unsupported { .. } => LoweringError::Unsupported {
                position: position.clone(),
                instruction: format!("the dynamic entry of {}", function.name.as_str()),
                reason: "a function a `fn.ref` names holds a form its dynamic entry cannot lower: the \
                         translation admits a function value of a function without a parameter of the \
                         explicit memory domain or a `mem explicit` modifier",
            },
            other => other,
        })?;
    }
    // The descriptors (4.4): the name of the function, its parameters and
    // the dynamic entry, with no environment.
    for (name, entry, descriptor) in described {
        let function = ir
            .functions
            .iter()
            .find(|function| function.name.as_str() == name)
            .expect("a referenced function of the module");
        let closure = closures.contains(name);
        initialise_descriptor(context, &module, &abi, function, entry, descriptor, closure)?;
    }
    // The static class descriptors (AZ-0158): the name of the class, its
    // fields in shape order and its methods by the descriptors of their
    // functions.
    for class in &ir.classes {
        let (_, descriptor) = class_globals
            .iter()
            .find(|(name, _)| *name == class.name.as_str())
            .expect("a class of the module has its descriptor");
        initialise_class_descriptor(context, &module, &abi, class, &descriptors, *descriptor)?;
    }
    Ok(module)
}

/// The initialiser of the static class descriptor `descriptor` of `class`
/// (AZ-0158): the name of the class in a private constant, one
/// `azro_class_field_t` per field in shape order, one `azro_class_method_t`
/// per method naming the descriptor of its function, and the counts.
fn initialise_class_descriptor<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    abi: &Abi<'ctx>,
    class: &azro_ir::ClassDesc,
    descriptors: &HashMap<&str, PointerValue<'ctx>>,
    descriptor: GlobalValue<'ctx>,
) -> Result<(), LoweringError> {
    // Each name is a private constant named after what it holds, under the
    // name of the descriptor: the lowered text reads the class.
    let escaped = abi::escape_name(class.name.as_str());
    let bytes_of = |text: &str, what: &str| -> (PointerValue<'ctx>, IntValue<'ctx>) {
        let global = module.add_global(
            abi.i8.array_type(text.len() as u32),
            None,
            &format!("{CLASS_DESCRIPTOR_PREFIX}{escaped}.{what}"),
        );
        if text.is_empty() {
            global.set_initializer(&abi.i8.array_type(0).const_zero());
        } else {
            global.set_initializer(&context.const_string(text.as_bytes(), false));
        }
        global.set_linkage(Linkage::Private);
        global.set_constant(true);
        global.set_alignment(1);
        (
            global.as_pointer_value(),
            abi.i64.const_int(text.len() as u64, false),
        )
    };
    let (name, name_len) = bytes_of(class.name.as_str(), "name");
    // The fields, in shape order: a struct of `n` fields
    // `azro_class_field_t`, the layout of `[n x azro_class_field_t]`.
    let fields = if class.fields.is_empty() {
        abi.ptr.const_null()
    } else {
        let mut entries: Vec<StructValue<'ctx>> = Vec::with_capacity(class.fields.len());
        for field in &class.fields {
            let (pointer, len) = bytes_of(field, &format!("field.{field}"));
            entries.push(
                abi.class_field
                    .const_named_struct(&[pointer.into(), len.into()]),
            );
        }
        let layout: Vec<BasicTypeEnum<'ctx>> =
            std::iter::repeat_n(abi.class_field.into(), entries.len()).collect();
        let table = module.add_global(
            context.struct_type(&layout, false),
            None,
            &format!("{CLASS_DESCRIPTOR_PREFIX}{escaped}.fields"),
        );
        let elements: Vec<BasicValueEnum<'ctx>> = entries
            .iter()
            .copied()
            .map(BasicValueEnum::StructValue)
            .collect();
        table.set_initializer(&context.const_struct(&elements, false));
        table.set_linkage(Linkage::Private);
        table.set_constant(true);
        table.as_pointer_value()
    };
    // The methods: a struct of `m` methods `azro_class_method_t`, each
    // naming the descriptor of its function.
    let methods = if class.methods.is_empty() {
        abi.ptr.const_null()
    } else {
        let mut entries: Vec<StructValue<'ctx>> = Vec::with_capacity(class.methods.len());
        for (method, function) in &class.methods {
            let function_descriptor = descriptors.get(function.as_str()).copied().ok_or_else(|| {
                LoweringError::TypedIr(format!(
                    "the method {method} of the class {} names {function}, which has no descriptor",
                    class.name
                ))
            })?;
            let (pointer, len) = bytes_of(method, &format!("method.{method}"));
            entries.push(abi.class_method.const_named_struct(&[
                pointer.into(),
                len.into(),
                function_descriptor.into(),
            ]));
        }
        let layout: Vec<BasicTypeEnum<'ctx>> =
            std::iter::repeat_n(abi.class_method.into(), entries.len()).collect();
        let table = module.add_global(
            context.struct_type(&layout, false),
            None,
            &format!("{CLASS_DESCRIPTOR_PREFIX}{escaped}.methods"),
        );
        let elements: Vec<BasicValueEnum<'ctx>> = entries
            .iter()
            .copied()
            .map(BasicValueEnum::StructValue)
            .collect();
        table.set_initializer(&context.const_struct(&elements, false));
        table.set_linkage(Linkage::Private);
        table.set_constant(true);
        table.as_pointer_value()
    };
    descriptor.set_initializer(&abi.class_desc.const_named_struct(&[
        name.into(),
        name_len.into(),
        abi.i64.const_int(class.fields.len() as u64, false).into(),
        fields.into(),
        abi.i64.const_int(class.methods.len() as u64, false).into(),
        methods.into(),
    ]));
    descriptor.set_linkage(Linkage::Private);
    descriptor.set_constant(true);
    Ok(())
}

/// The names of the attributes the forms of the class of `ir` read, store
/// or call (AZ-0158), each once.
fn attribute_names(ir: &IrModule) -> Vec<&str> {
    let mut names: Vec<&str> = Vec::new();
    for instruction in ir
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
    {
        let name = match &instruction.op {
            Op::InstanceGet { name, .. }
            | Op::InstanceSet { name, .. }
            | Op::InstanceCall { name, .. } => name.as_str(),
            _ => continue,
        };
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// `azro_dy_<mangled function>`: the name of the dynamic entry of a function
/// of the module (4.1), distinct from every static form `azro_fn_...`.
fn dynamic_entry_name(module: &str, function: &str) -> String {
    let module = abi::escape_name(module);
    let function = abi::escape_name(function);
    format!(
        "{DYNAMIC_ENTRY_PREFIX}{}_{}_{}_{}",
        module.len(),
        module,
        function.len(),
        function
    )
}

/// The initialiser of the descriptor `descriptor` of `function` (4.4): the
/// name of the function in a private constant, one `azro_param_t` per
/// parameter in source order (no parameter has a default in this slice),
/// the dynamic entry `entry`, and no environment.
fn initialise_descriptor<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    abi: &Abi<'ctx>,
    function: &Function,
    entry: FunctionValue<'ctx>,
    descriptor: GlobalValue<'ctx>,
    closure: bool,
) -> Result<(), LoweringError> {
    // The name of the descriptor is the name the print of the function value
    // writes (AZ-0187; the decision (552)): the source name of a nested
    // function, which the translation lifts under `<fn inner L:C>`, and the
    // name of every other function as it is, a lambda's `<lambda L:C>` too.
    let name = source_name(function.name.as_str());
    // The descriptor of a lifted lambda that captures lists the parameters
    // of the lambda alone (AZ-0066, slice 2): its environment, the first
    // parameter of the function, is not an argument of a call.
    let params_of: &[azro_ir::Param] = if closure {
        &function.params[1..]
    } else {
        &function.params
    };
    let bytes = name.as_bytes();
    let name_global = module.add_global(abi.i8.array_type(bytes.len() as u32), None, "");
    name_global.set_initializer(&context.const_string(bytes, false));
    name_global.set_linkage(Linkage::Private);
    name_global.set_constant(true);
    let params = if params_of.is_empty() {
        abi.ptr.const_null()
    } else {
        let mut params: Vec<StructValue<'ctx>> = Vec::with_capacity(params_of.len());
        for param in params_of {
            let bytes = param.name.as_str().as_bytes();
            let param_name = module.add_global(abi.i8.array_type(bytes.len() as u32), None, "");
            param_name.set_initializer(&context.const_string(bytes, false));
            param_name.set_linkage(Linkage::Private);
            param_name.set_constant(true);
            params.push(abi.param.const_named_struct(&[
                param_name.as_pointer_value().into(),
                abi.i64.const_int(bytes.len() as u64, false).into(),
                abi.i8.const_zero().into(),
                abi.i8.array_type(7).const_zero().into(),
            ]));
        }
        // A struct of `n` fields `azro_param_t`: the layout of `[n x azro_param_t]`,
        // which the runtime reads as the array of the parameters.
        let fields: Vec<BasicTypeEnum<'ctx>> =
            std::iter::repeat_n(abi.param.into(), params.len()).collect();
        let table_ty = context.struct_type(&fields, false);
        let table = module.add_global(table_ty, None, "");
        let elements: Vec<BasicValueEnum<'ctx>> = params
            .iter()
            .copied()
            .map(BasicValueEnum::StructValue)
            .collect();
        table.set_initializer(&context.const_struct(&elements, false));
        table.set_linkage(Linkage::Private);
        table.set_constant(true);
        table.as_pointer_value()
    };
    descriptor.set_initializer(&abi.fn_desc.const_named_struct(&[
        name_global.as_pointer_value().into(),
        abi.i64.const_int(bytes.len() as u64, false).into(),
        abi.i64.const_int(params_of.len() as u64, false).into(),
        params.into(),
        entry.as_global_value().as_pointer_value().into(),
        abi.ptr.const_null().into(),
    ]));
    descriptor.set_linkage(Linkage::Private);
    descriptor.set_constant(true);
    Ok(())
}

/// The LLVM form a function of the module lowers to (ABI 4.1): the static
/// form `azro_fn_<name>`, with the call-depth bracket of 5.2, which a direct
/// `call` reaches; or the dynamic entry `azro_dy_<name>` of a function a
/// `fn.ref` names (AZ-0066, slice 1), without a bracket (R13 runs it), which
/// binds each parameter from the argument array of a call through a value,
/// checks a scalar parameter through R16 and returns the result as a box.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape {
    Static,
    Dynamic,
}

struct FunctionLowerer<'f, 'ctx> {
    context: &'f Context,
    builder: &'f Builder<'ctx>,
    abi: &'f Abi<'ctx>,
    functions: &'f HashMap<&'f str, FunctionValue<'ctx>>,
    /// The address of the bytes of the constant of every string literal of
    /// the module, by its text; [`lower_module`] creates them first.
    strings: &'f HashMap<&'f str, PointerValue<'ctx>>,
    /// The LLVM global of every module-level slot of the module, by slot
    /// (AZ-0149).
    globals: &'f HashMap<&'f str, PointerValue<'ctx>>,
    /// The word of the global handle of every module-level binding, by slot
    /// (AZ-0160): zero until the first registration of the binding.
    global_handles: &'f HashMap<&'f str, PointerValue<'ctx>>,
    /// The module lowered, for the signatures of the callees.
    module: &'f IrModule,
    ir: &'f Function,
    value: FunctionValue<'ctx>,
    /// The prologue block, the first of the function.
    prologue: Option<BasicBlock<'ctx>>,
    /// The lowered value of every value identifier the blocks define.
    values: HashMap<&'f str, Val<'ctx>>,
    /// The IR type of every value identifier.
    types: HashMap<&'f str, Type>,
    /// The LLVM block of every reachable IR block, by label.
    blocks: HashMap<&'f str, BasicBlock<'ctx>>,
    /// The `phi` nodes of every block with parameters, in parameter order.
    phis: HashMap<&'f str, Vec<PhiValue<'ctx>>>,
    reachable: HashSet<&'f str>,
    /// The `err` block, when it lowers.
    err_block: Option<BasicBlock<'ctx>>,
    /// The `call_depth` read on entry, restored on every return; `None` for
    /// the module body, which has no bracket (6.5).
    old_depth: Option<IntValue<'ctx>>,
    /// The last instruction of the prologue: allocas go before it.
    entry_term: Option<InstructionValue<'ctx>>,
    /// A counter for the names of generated blocks and values.
    fresh: u32,
    /// Which `dyn.binop Add` are concatenations and which values may carry a
    /// handle ([`abi::string_plan`]).
    plan: abi::StringPlan<'f>,
    /// One slot per concatenation of the plan, created before any block
    /// lowers: each holds the handle of its concatenation or
    /// [`abi::NO_HANDLE`], and every exit releases each of them through R19
    /// (rule M5), whichever block was lowered first.
    handle_slots: Vec<PointerValue<'ctx>>,
    /// The handle slot of each concatenation, by the value it defines.
    handle_of: HashMap<&'f str, PointerValue<'ctx>>,
    /// The values whose slot is released before the store of their next
    /// execution ([`crate::release_plan::store_releases`]; AZ-0154), built on
    /// the first store that asks.
    store_releases: Option<BTreeSet<&'f str>>,
    /// The stores of the module body after which the slots of the makers of
    /// the stored value are released
    /// ([`crate::release_plan::binding_releases`]; AZ-0177), by the position
    /// of the store, built on the first of them.
    binding_releases: Option<BTreeMap<String, Vec<&'f str>>>,
    /// The temporaries of the module body released at the end of their
    /// statement ([`crate::release_plan::temporary_releases`]; AZ-0184),
    /// built on the first release that asks.
    temporary_releases: Option<crate::release_plan::TemporaryReleases<'f>>,
    /// The built values released at their last use on every path
    /// ([`crate::release_plan::last_use_releases`]; AZ-0099, slice 4f),
    /// built on the first release that asks.
    last_use_releases: Option<crate::release_plan::LastUseReleases<'f>>,
    /// The plan of the releases of a `mem explicit` function (AZ-0145);
    /// `None` for every other function.
    release_plan: Option<ReleasePlan>,
    /// The frame slot of each owner local, by name (A2: one per owner local).
    owner_slots: HashMap<String, PointerValue<'ctx>>,
    /// The frame slot of the owner local each value of `own<T, A>` is bound
    /// to, by value: the slot the value lowers to.
    owner_of_value: HashMap<String, PointerValue<'ctx>>,
    /// The frame slot of each drop flag, in the order of the plan
    /// ([`ReleasePlan::flags`]); [`Self::flag_of_id`] gives the index of the
    /// slot of a flag from the id the analysis gave it.
    flag_slots: Vec<PointerValue<'ctx>>,
    /// The index in `flag_slots` of the frame slot of each drop flag, by the
    /// id the analysis gave it (AZ-0147, F3): an id is the analysis's own
    /// number, not an index, and only the plan says which slot holds the
    /// flag. Built once, where the slots are created.
    flag_of_id: HashMap<usize, usize>,
    /// The form lowered: the static function or its dynamic entry.
    shape: Shape,
    /// The private constant of the descriptor of every function a `fn.ref`
    /// names (4.4; AZ-0066), by the name of the function: the payload of a
    /// function value is its address.
    descriptors: &'f HashMap<&'f str, PointerValue<'ctx>>,
    /// The static class descriptor of every class of the module (AZ-0158),
    /// by name, for the `class.new` forms.
    class_descriptors: &'f HashMap<&'f str, PointerValue<'ctx>>,
}

impl<'f: 'ctx, 'ctx> FunctionLowerer<'f, 'ctx> {
    fn position(&self, block: &str, index: usize) -> String {
        // The rule of section 7 of TYPED_IR, as the verifier writes it: the
        // bare name, without the `@` its display form carries.
        format!("@{}/{block}/{index}", self.ir.name.as_str())
    }

    fn llvm(&self, position: impl Into<String>, error: BuilderError) -> LoweringError {
        LoweringError::Llvm {
            position: position.into(),
            message: error.to_string(),
        }
    }

    fn internal(&self, position: impl Into<String>, message: impl Into<String>) -> LoweringError {
        LoweringError::Llvm {
            position: position.into(),
            message: message.into(),
        }
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    fn ctx(&self) -> PointerValue<'ctx> {
        self.value
            .get_nth_param(0)
            .expect("the ctx parameter")
            .into_pointer_value()
    }

    /// `getelementptr` of a field of the thread state through `ctx`.
    fn thread_field(
        &self,
        index: u32,
        position: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        self.builder
            .build_struct_gep(self.abi.thread, self.ctx(), index, "")
            .map_err(|error| self.llvm(position, error))
    }

    /// A value the verifier admitted; missing only if the lowering lost it.
    fn value(&self, id: &ValueId) -> Result<Val<'ctx>, LoweringError> {
        self.values.get(id.as_str()).copied().ok_or_else(|| {
            self.internal(
                format!("@{}", self.ir.name.as_str()),
                format!("operand {id} is not lowered where it is used"),
            )
        })
    }

    fn bool_value(&self, id: &ValueId, position: &str) -> Result<IntValue<'ctx>, LoweringError> {
        match self.value(id)? {
            Val::Bool(value) => Ok(value),
            _ => Err(self.internal(
                position,
                format!("operand {id} is not a bool where the verifier admitted bool"),
            )),
        }
    }

    /// The IR type of a value identifier: the type of its definition.
    fn ty(&self, id: &ValueId) -> Result<Type, LoweringError> {
        self.types.get(id.as_str()).cloned().ok_or_else(|| {
            self.internal(
                format!("@{}", self.ir.name.as_str()),
                format!("the type of {id} is not recorded"),
            )
        })
    }

    fn define(&mut self, id: &'f ValueId, ty: Type, value: Val<'ctx>) {
        self.values.insert(id.as_str(), value);
        self.types.insert(id.as_str(), ty);
    }

    /// An `alloca` in the prologue `entry`, before its last instruction, with
    /// the builder restored to the block it was building.
    fn entry_alloca(
        &mut self,
        ty: impl inkwell::types::BasicType<'ctx>,
        prefix: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        let current = self.builder.get_insert_block();
        let term = self
            .entry_term
            .expect("the prologue is built before any instruction");
        self.builder.position_before(&term);
        let name = self.fresh_name(prefix);
        let slot = self
            .builder
            .build_alloca(ty, &name)
            .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error))?;
        if let Some(current) = current {
            self.builder.position_at_end(current);
        }
        Ok(slot)
    }

    /// The zero value of the result type (4.1): never `undef` or `poison`.
    fn zero_result(&self) -> Option<BasicValueEnum<'ctx>> {
        if self.shape == Shape::Dynamic {
            // The error return of a dynamic entry gives the all-zero box.
            return Some(BasicValueEnum::StructValue(self.abi.value.const_zero()));
        }
        match self.ir.result {
            Type::None => None,
            Type::Int => Some(BasicValueEnum::IntValue(self.abi.i64.const_zero())),
            Type::Bool => Some(BasicValueEnum::IntValue(self.abi.i8.const_zero())),
            // ABI 4.1: the zero of a float result is `0.0`.
            Type::Float => Some(BasicValueEnum::FloatValue(self.abi.f64.const_zero())),
            // A `function` value is a box too (AZ-0066): a function that
            // returns a closure gives the all-zero box on its error return.
            Type::Dynamic | Type::Union(_) | Type::Str | Type::Function => {
                Some(BasicValueEnum::StructValue(self.abi.value.const_zero()))
            }
            _ => unreachable!("a function of another type was refused before"),
        }
    }

    /// An `alloca` of an `i64` in the prologue `entry` that holds no handle
    /// from the start of the function: the slot of a handle a concatenation
    /// registers, which an exit releases whether or not the concatenation
    /// ran (R19 accepts the handle that names no slot). The builder returns
    /// to the block it was building.
    fn entry_handle_slot(&mut self, prefix: &str) -> Result<PointerValue<'ctx>, LoweringError> {
        let slot = self.entry_alloca(self.abi.i64, prefix)?;
        let current = self.builder.get_insert_block();
        let term = self
            .entry_term
            .expect("the prologue is built before any instruction");
        self.builder.position_before(&term);
        let none = self.abi.i64.const_int(abi::NO_HANDLE, false);
        let stored = self
            .builder
            .build_store(slot, none)
            .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error));
        if let Some(current) = current {
            self.builder.position_at_end(current);
        }
        stored?;
        Ok(slot)
    }

    /// Rule M5: every handle the function registered is released, in order
    /// of registration, before the exit half of the bracket. The status of
    /// R19 is not branched on: the service fails only for a handle that names
    /// no live slot, a fault of the lowering, and then records code 7, which
    /// the caller or the end of the program reports (6.5); branching to `err`
    /// from the error return itself would not end. Rule M5 with the slots of
    /// the values in `kept` left in place: the handles a `ret` transfers to
    /// the caller with the box it returns (D-C10, AZ-0099 slice 4c).
    ///
    /// With `carried`, the handle the returned box carries, a kept slot stays
    /// in place when it holds that handle and is released otherwise
    /// ([`Self::release_unless_carried`]): the caller takes the release of
    /// the carried handle alone over, so at a `ret` whose box may carry the
    /// handle of one of several slots the other handles are released here
    /// (AZ-0140; C1 of the review VERIFY-64). Without it, every kept slot
    /// stays in place: a box whose slot holds its handle by construction, or
    /// no box at all. The slots in `emptied` hold no handle at the exit, a
    /// temporary of the module body released at the end of its statement
    /// (AZ-0184): the exit releases the handles still live and none of them.
    fn release_handles_except(
        &mut self,
        kept: &BTreeSet<&str>,
        carried: Option<IntValue<'ctx>>,
        emptied: &[PointerValue<'ctx>],
        position: &str,
    ) -> Result<(), LoweringError> {
        let transferred: Vec<PointerValue<'ctx>> = self
            .handle_of
            .iter()
            .filter(|(id, _)| kept.contains(*id))
            .map(|(_, slot)| *slot)
            .collect();
        let slots: Vec<PointerValue<'ctx>> = self.handle_slots.clone();
        for slot in &slots {
            if emptied.contains(slot) {
                continue;
            }
            if transferred.contains(slot) {
                if let Some(carried) = carried {
                    self.release_unless_carried(*slot, carried, position)?;
                }
                continue;
            }
            self.release_handle(*slot, position)?;
        }
        Ok(())
    }

    /// The handle of `slot` released through R19, whatever it names: a slot
    /// that holds no handle names none, which R19 accepts.
    fn release_handle(
        &self,
        slot: PointerValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let handle = self
            .builder
            .build_load(self.abi.i64, slot, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.builder
            .build_call(self.abi.release, &[self.ctx().into(), handle.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// The handle of `slot` released unless it is `carried`, the handle the
    /// returned box carries: the comparison [`Self::take_returned_handle`]
    /// emits, around a branch, so that the slot that leaves with the box
    /// makes no call of R19 and the caller takes its release over. The
    /// builder continues after the two blocks.
    fn release_unless_carried(
        &mut self,
        slot: PointerValue<'ctx>,
        carried: IntValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let handle = self
            .builder
            .build_load(self.abi.i64, slot, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let same = self
            .builder
            .build_int_compare(IntPredicate::EQ, handle, carried, "")
            .map_err(|error| self.llvm(position, error))?;
        let release = self
            .context
            .append_basic_block(self.value, &self.fresh_name("ret.release."));
        let kept = self
            .context
            .append_basic_block(self.value, &self.fresh_name("ret.kept."));
        self.builder
            .build_conditional_branch(same, kept, release)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(release);
        self.builder
            .build_call(self.abi.release, &[self.ctx().into(), handle.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_unconditional_branch(kept)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(kept);
        Ok(())
    }

    /// The edges out of a terminator: the label each one enters and the
    /// arguments it passes there.
    fn edges(terminator: &Terminator) -> Vec<(&str, &[ValueId])> {
        match terminator {
            Terminator::Jump { target, args, .. } => vec![(target.as_str(), args)],
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => vec![
                (then_edge.target.as_str(), &then_edge.args),
                (else_edge.target.as_str(), &else_edge.args),
            ],
            _ => Vec::new(),
        }
    }

    /// The values whose slot a box may carry the handle of (D-C10, AZ-0099
    /// slice 4c): `id` itself when it registers a handle (a concatenation, a
    /// `list.new`, a `list.get` or a call whose result is a box); for a block
    /// parameter, the sources of the value each edge into its block passes at
    /// its position, to a fixpoint since a loop header receives its own
    /// parameter back; for a call, the boxes it received as arguments too,
    /// since the callee may return one of them with its handle (AZ-0140; C1
    /// of the review VERIFY-64). Empty for a value that carries no handle of
    /// this function.
    fn sources(&self, id: &ValueId) -> BTreeSet<&'f str> {
        let mut sources = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut queue: Vec<&'f str> = Vec::new();
        for block in &self.ir.blocks {
            for param in &block.params {
                if param.name.as_str() == id.as_str() {
                    queue.push(param.name.as_str());
                }
            }
        }
        if let Some((key, _)) = self.handle_of.get_key_value(id.as_str()) {
            queue.push(*key);
        }
        while let Some(current) = queue.pop() {
            if !seen.insert(current) {
                continue;
            }
            if let Some((key, _)) = self.handle_of.get_key_value(current) {
                sources.insert(*key);
                // The boxes a call hands to its callee: the callee may
                // return one of them, and the caller then holds its handle
                // in the slot of that argument and none in the slot of the
                // call ([`Self::take_returned_handle`]).
                if let Some(instruction) = self.definition(current)
                    && let Some(arguments) = Self::called_arguments(&instruction.op)
                {
                    for argument in arguments {
                        if self.is_box(argument) {
                            queue.push(argument.as_str());
                        }
                    }
                }
                continue;
            }
            for block in &self.ir.blocks {
                for (position, param) in block.params.iter().enumerate() {
                    if param.name.as_str() != current {
                        continue;
                    }
                    for predecessor in &self.ir.blocks {
                        for (target, args) in Self::edges(&predecessor.term) {
                            if target == block.label.as_str()
                                && let Some(arg) = args.get(position)
                            {
                                queue.push(arg.as_str());
                            }
                        }
                    }
                }
            }
        }
        sources
    }

    /// The instruction that defines `id`, when one does.
    fn definition(&self, id: &str) -> Option<&'f Instruction> {
        self.ir
            .blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .find(|instruction| {
                instruction
                    .result
                    .as_ref()
                    .is_some_and(|value| value.as_str() == id)
            })
    }

    /// The values a call hands to its callee: its arguments, and the values
    /// of its keyword arguments for a `dyn.call`. `None` for an operation
    /// that is no call.
    fn called_arguments(op: &Op) -> Option<Vec<&ValueId>> {
        match op {
            Op::Call { args, .. } => Some(args.iter().collect()),
            // The callee box of a call through a value is handed to the
            // callee as well (AZ-0066, slice 2): a closure may be returned
            // by the function it names, with the handle of its environment.
            Op::DynCall {
                callee,
                args,
                kwargs,
            } => Some(
                std::iter::once(callee)
                    .chain(args.iter())
                    .chain(kwargs.iter().map(|kwarg| &kwarg.value))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// Whether `id` is a box that may carry a handle: `dynamic`, a union or a
    /// `str` that may be a built string.
    fn is_box(&self, id: &ValueId) -> bool {
        // A `function` value is a box too (AZ-0066): a closure carries the
        // handle of its environment.
        matches!(
            self.types.get(id.as_str()),
            Some(Type::Dynamic | Type::Union(_) | Type::Str | Type::Function)
        )
    }

    /// Whether the box of `id` carries the handle of its own slot by
    /// construction: a concatenation, a `list.new`, a `list.get`, a
    /// `dict.new` or a `dict.get`, whose lowering stores the handle of its
    /// box into the slot. Not a call: its slot holds the handle the returned
    /// box carries only when no other slot of the function holds that handle
    /// ([`Self::take_returned_handle`]).
    fn carries_own_handle(&self, id: &ValueId) -> bool {
        self.handle_of.contains_key(id.as_str())
            && self
                .definition(id.as_str())
                .is_some_and(|instruction| Self::called_arguments(&instruction.op).is_none())
    }

    /// A value of the managed heap leaves its function as the rule of the
    /// handle says (AZ-0140 for a built string, D-C10 for a list, AZ-0099
    /// slice 4c): an argument keeps the handle of its caller, which releases
    /// it on each of its exits, and a returned box takes the release of its
    /// handle over to the receiver ([`Self::return_value`] keeps the slots of
    /// its sources in place, [`Self::take_returned_handle`] fills the slot of
    /// the call). AZ-0145, section 3.6, rule 3: an owner or a reference of
    /// the explicit domain does not cross a function boundary (V12).
    fn crosses_no_boundary(&self, id: &ValueId, position: &str) -> Result<(), LoweringError> {
        if matches!(
            self.types.get(id.as_str()),
            Some(Type::Own { .. } | Type::Ref { .. })
        ) {
            return Err(unsupported(
                position,
                format!("the value {id} of the explicit memory domain"),
                EXPLICIT_BOUNDARY,
            ));
        }
        Ok(())
    }

    /// The exit half of the bracket, then `ret`: on both returns. Every
    /// handle of the function is released first (rule M5), except the ones
    /// in `kept`, which leave with the returned box (D-C10). A kept slot is
    /// released when it does not hold the handle the box carries, unless
    /// `certain` says the box carries the handle of its own slot by
    /// construction ([`Self::carries_own_handle`]). The slots in `emptied`
    /// are left alone: those of the temporaries of the module body released
    /// at the end of their statement, at a return alone
    /// ([`Self::emptied_slots`]; AZ-0184).
    fn return_value(
        &mut self,
        value: Option<BasicValueEnum<'ctx>>,
        position: &str,
        kept: &BTreeSet<&'f str>,
        certain: bool,
        emptied: &[PointerValue<'ctx>],
    ) -> Result<(), LoweringError> {
        let carried = match value.as_ref() {
            Some(BasicValueEnum::StructValue(boxed)) if !kept.is_empty() && !certain => {
                Some(self.carried_handle(*boxed, position)?)
            }
            _ => None,
        };
        self.release_handles_except(kept, carried, emptied, position)?;
        if let Some(old_depth) = self.old_depth {
            let depth = self.thread_field(abi::THREAD_CALL_DEPTH, position)?;
            self.builder
                .build_store(depth, old_depth)
                .map_err(|error| self.llvm(position, error))?;
        }
        let returned: Option<&dyn BasicValue<'ctx>> =
            value.as_ref().map(|value| value as &dyn BasicValue<'ctx>);
        self.builder
            .build_return(returned)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// The error return: the exit half of the bracket, then `ret` of the zero
    /// value of the result type.
    fn return_error(&mut self, position: &str) -> Result<(), LoweringError> {
        self.return_value(self.zero_result(), position, &BTreeSet::new(), true, &[])
    }

    /// The error return of a terminator that raises (`ret_err`, `raise`) in
    /// the block `label` of the IR it stands. In the block of error handling
    /// the ladder has run already ([`Self::lower_plan_at`], AZ-0145, slice
    /// 2), so the error return follows; in any other block of a `mem explicit`
    /// function the lowering refuses the terminator by name: the analysis
    /// builds the ladder from the error edges the translation records, and
    /// the translation emits `ret_err` in the block of error handling alone
    /// and `raise` nowhere (BACKEND-70, AZ-0145), so an emitter that produced
    /// one elsewhere would reach the ladder with a state the tables never
    /// considered: an owner released twice or never. An ordinary function
    /// holds no owner of the domain and makes the error return as before.
    /// The block is read from the IR, not from the builder: a ladder whose
    /// rungs are under a flag leaves the builder in the continuation of its
    /// last rung, a block appended after the block of error handling.
    fn raising_terminator_return(
        &mut self,
        position: &str,
        terminator: &str,
        label: &str,
    ) -> Result<(), LoweringError> {
        if self.release_plan.is_some() && label != "err" {
            return Err(unsupported(
                position,
                format!("{terminator} in a block other than the block of error handling"),
                "a `mem explicit` function makes its error return in the block of error \
                 handling alone, where the ladder releases the owners held: the translation \
                 records no error edge for this terminator",
            ));
        }
        self.return_error(position)
    }

    /// The status of a service call, an `i32` (6.1).
    fn status(
        &self,
        call: CallSiteValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        match call.try_as_basic_value() {
            ValueKind::Basic(BasicValueEnum::IntValue(status)) => Ok(status),
            _ => Err(self.internal(position, "a service did not return its i32 status")),
        }
    }

    /// The error edge after a service or a call (5.4): `br` to `err` when the
    /// status is not `AZ_OK`, otherwise to a fresh continuation block where
    /// the builder continues.
    /// The error edge of a guarded call (AZ-0157): when `pending_error` is
    /// set after the call, the block goes to the catch target of the call
    /// with the error left pending; otherwise to a fresh continuation.
    fn branch_on_error_to_target(
        &mut self,
        target: &str,
        position: &str,
    ) -> Result<(), LoweringError> {
        let dest = *self.blocks.get(target).ok_or_else(|| {
            self.internal(position, "a call names a catch target that is not lowered")
        })?;
        let pending_slot = self.thread_field(abi::THREAD_PENDING_ERROR, position)?;
        let pending = self
            .builder
            .build_load(self.abi.i32, pending_slot, "pending_error")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let failed = self
            .builder
            .build_int_compare(IntPredicate::NE, pending, self.abi.i32.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        let continuation = self
            .context
            .append_basic_block(self.value, &self.fresh_name("ok"));
        self.builder
            .build_conditional_branch(failed, dest, continuation)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(continuation);
        Ok(())
    }

    /// R42 on an `err.take` (AZ-0157): the box `AZVK_STR` of the text of the
    /// pending error, its handle stored in the slot of the result as the
    /// concatenation stores the handle of the string it builds.
    fn err_take(
        &mut self,
        defined: Option<&'f ValueId>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let out = self.entry_alloca(self.abi.value, "err.take.out.")?;
        let service = self
            .abi
            .err_take
            .ok_or_else(|| self.internal(position, "R42 is not declared"))?;
        let call = self
            .builder
            .build_call(service, &[self.ctx().into(), out.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        // R42 returns AZ_ERR_INTERNAL with nothing pending, the error 14 on
        // a target without a managed heap, and the errors 13 and 15 of the
        // string it builds.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let handle_slot = self.handle_slot(defined, position)?;
        self.release_before_store(defined, handle_slot, position)?;
        self.builder
            .build_store(handle_slot, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Box(boxed))
    }

    /// R51 on a `value.text` (AZ-0161): the box `AZVK_STR` of the text of the
    /// operand box as the print spells it, its handle stored in the slot of
    /// the result as the concatenation stores the handle of the string it
    /// builds. The operand box is stored to a slot of the entry block so
    /// that its address can be passed (4.3); the status is tested before the
    /// result is read.
    fn value_text(
        &mut self,
        defined: Option<&'f ValueId>,
        operand: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let boxed = self.boxed_operand(operand, position)?;
        let source = self.box_slot(boxed, "value.text.in.", position)?;
        let out = self.entry_alloca(self.abi.value, "value.text.out.")?;
        let service = self
            .abi
            .value_text
            .ok_or_else(|| self.internal(position, "R51 is not declared"))?;
        let call = self
            .builder
            .build_call(service, &[self.ctx().into(), source.into(), out.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        // R51 returns AZ_ERR_INTERNAL for a box it cannot spell, the error 13
        // over the limit of the language, the error 15 on an exhausted heap
        // and the error 14 on a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let result = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(result, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let handle_slot = self.handle_slot(defined, position)?;
        self.release_before_store(defined, handle_slot, position)?;
        self.builder
            .build_store(handle_slot, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Box(result))
    }

    /// R56 to R59 on a box: the operand box is stored to a slot of the entry
    /// block so that its address can be passed (4.3), the service is called
    /// with `prefix` naming its slots, and the status is tested before the
    /// result is read. The result carries a handle of the frame (`dict.keys`
    /// and `type.name`: stored in the slot of the result as the concatenation
    /// stores it); a parse answers a box that carries none.
    fn boxed_service(
        &mut self,
        defined: Option<&'f ValueId>,
        operand: &ValueId,
        prefix: &str,
        service: Option<FunctionValue<'ctx>>,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        self.service_on_box(defined, operand, prefix, service, position, true)
    }

    /// R58 or R59 on a box: the conversion answers an `int` or a `float` box
    /// that carries no handle.
    fn parsed_box(
        &mut self,
        defined: Option<&'f ValueId>,
        operand: &ValueId,
        service: Option<FunctionValue<'ctx>>,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        self.service_on_box(defined, operand, "str.parse", service, position, false)
    }

    /// The body shared by the services of a box (R56 to R59); `handle` says
    /// whether the result carries a handle of the frame. The loaded result is
    /// named after the value it defines.
    fn service_on_box(
        &mut self,
        defined: Option<&'f ValueId>,
        operand: &ValueId,
        prefix: &str,
        service: Option<FunctionValue<'ctx>>,
        position: &str,
        handle: bool,
    ) -> Result<Val<'ctx>, LoweringError> {
        let boxed = self.boxed_operand(operand, position)?;
        let source = self.box_slot(boxed, &format!("{prefix}.in."), position)?;
        let out = self.entry_alloca(self.abi.value, &format!("{prefix}.out."))?;
        let service =
            service.ok_or_else(|| self.internal(position, "the service is not declared"))?;
        let call = self
            .builder
            .build_call(service, &[self.ctx().into(), source.into(), out.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let name = defined.map_or("converted", ValueId::as_str);
        let result = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        if handle {
            let handle = self
                .builder
                .build_extract_value(result, 1, "")
                .map_err(|error| self.llvm(position, error))?
                .into_int_value();
            let handle_slot = self.handle_slot(defined, position)?;
            self.release_before_store(defined, handle_slot, position)?;
            self.builder
                .build_store(handle_slot, handle)
                .map_err(|error| self.llvm(position, error))?;
        }
        Ok(Val::Box(result))
    }

    fn branch_on_error(
        &mut self,
        status: IntValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let err = self
            .err_block
            .ok_or_else(|| self.internal(position, "a raising instruction has no err block"))?;
        let failed = self
            .builder
            .build_int_compare(IntPredicate::NE, status, self.abi.i32.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        let continuation = self
            .context
            .append_basic_block(self.value, &self.fresh_name("ok"));
        self.builder
            .build_conditional_branch(failed, err, continuation)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(continuation);
        Ok(())
    }

    /// The error edge of a condition the lowering tests itself: `br` to a
    /// fresh block that raises `code` through R7, otherwise to a fresh
    /// continuation block where the builder continues. The block that raises
    /// then enters the block of error handling when the function has one,
    /// where the ladder releases the owners held across the instruction
    /// (AZ-0145, section 3.6, rule 8; V2 of the review VERIFY-57) and the
    /// error return follows, like every error edge of a service; a module
    /// without an error block (one the verifier did not admit) gets the
    /// error return there.
    fn branch_on_condition(
        &mut self,
        failed: IntValue<'ctx>,
        code: ErrorCode,
        position: &str,
    ) -> Result<(), LoweringError> {
        let raise_block = self
            .context
            .append_basic_block(self.value, &self.fresh_name("raise"));
        let continuation = self
            .context
            .append_basic_block(self.value, &self.fresh_name("ok"));
        self.builder
            .build_conditional_branch(failed, raise_block, continuation)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(raise_block);
        let code_value = self.abi.i32.const_int(abi::error_code(code) as u64, true);
        let ctx = self.ctx();
        self.builder
            .build_call(self.abi.raise, &[ctx.into(), code_value.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        if let Some(err) = self.err_block {
            self.builder
                .build_unconditional_branch(err)
                .map_err(|error| self.llvm(position, error))?;
        } else {
            self.return_error(position)?;
        }
        self.builder.position_at_end(continuation);
        Ok(())
    }

    /// `i2f`: the `int` as a `double`, rounded to nearest as the `as f64`
    /// of the interpreter converts (ABI 3.1: `float` is `f64`).
    fn to_float(
        &self,
        int: IntValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<FloatValue<'ctx>, LoweringError> {
        self.builder
            .build_signed_int_to_float(int, self.abi.f64, name)
            .map_err(|error| self.llvm(position, error))
    }

    /// The `double` a call returned (`llvm.floor.f64`).
    fn float_of_call(
        &self,
        call: CallSiteValue<'ctx>,
        position: &str,
    ) -> Result<FloatValue<'ctx>, LoweringError> {
        match call.try_as_basic_value() {
            ValueKind::Basic(BasicValueEnum::FloatValue(value)) => Ok(value),
            _ => Err(self.internal(position, "a call did not return its double")),
        }
    }

    /// The error edge after `pending_error` is read (4.10, 5.4).
    fn branch_on_pending_error(&mut self, position: &str) -> Result<(), LoweringError> {
        let pending_slot = self.thread_field(abi::THREAD_PENDING_ERROR, position)?;
        let pending = self
            .builder
            .build_load(self.abi.i32, pending_slot, "pending_error")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.branch_on_error(pending, position)
    }

    fn lower(mut self) -> Result<(), LoweringError> {
        let is_module_body = self.ir.name.as_str() == "module";
        // The prologue first, so it is the entry block of the function.
        self.prologue = Some(self.context.append_basic_block(self.value, "entry"));
        for block in &self.ir.blocks {
            if self.reachable.contains(block.label.as_str()) {
                let basic_block = self
                    .context
                    .append_basic_block(self.value, &block_name(block.label.as_str()));
                self.blocks.insert(block.label.as_str(), basic_block);
                if block.label.as_str() == "err" {
                    self.err_block = Some(basic_block);
                }
            }
        }
        // One `phi` per block parameter, first in its block (LangRef: the
        // phi instructions come first); the incoming values come from the
        // edges, once every predecessor block is lowered.
        for block in &self.ir.blocks {
            if block.params.is_empty() || !self.reachable.contains(block.label.as_str()) {
                continue;
            }
            self.builder
                .position_at_end(self.blocks[block.label.as_str()]);
            let mut phis = Vec::with_capacity(block.params.len());
            for param in &block.params {
                let ty = self
                    .abi
                    .scalar(&param.ty)
                    .map_err(|reason| {
                        unsupported(
                            format!("@{}/{}", self.ir.name.as_str(), block.label),
                            format!("parameter {} of type {}", param.name, param.ty),
                            reason,
                        )
                    })?
                    .expect("int, bool or a box has a type");
                let name = format!("v{}", abi::escape_name(param.name.as_str()));
                let phi = self.builder.build_phi(ty, &name).map_err(|error| {
                    self.llvm(format!("@{}/{}", self.ir.name.as_str(), block.label), error)
                })?;
                phis.push(phi);
            }
            self.phis.insert(block.label.as_str(), phis);
        }
        self.lower_prologue(is_module_body)?;
        // The slot of every handle the function may register exists before
        // any block lowers: an exit, the error edge or a block that raises
        // releases every slot, whatever the order of the blocks.
        let concatenations: Vec<&'f str> = self.plan.concatenations.iter().copied().collect();
        for id in &concatenations {
            let slot = self.entry_handle_slot("concat.handle.")?;
            self.handle_slots.push(slot);
            self.handle_of.insert(*id, slot);
        }
        // The result of an arithmetic `dyn.binop` (AZ-0354, B-74): R12 builds
        // a string for two string operands, so the plan gives it a slot; an
        // `int`, a `float` or a `bool` stores no handle there.
        let operations: Vec<&'f str> = self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter(|instruction| {
                matches!(&instruction.op, Op::DynBinop { op, .. } if !op.is_comparison())
            })
            .filter_map(|instruction| instruction.result.as_ref())
            .map(ValueId::as_str)
            .filter(|id| !concatenations.contains(id))
            .collect();
        for id in operations {
            let slot = self.entry_handle_slot("binop.handle.")?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The slot of the handle of every `list.new` and `list.get` (AZ-0099,
        // slice 4b), created before any block lowers: the creation roots the
        // list, a read roots a reference element, and every exit releases
        // each slot through R19 (the rule of the handle).
        let lists: Vec<&'f str> = self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter_map(|instruction| {
                let id = instruction.result.as_ref()?;
                matches!(
                    instruction.op,
                    Op::ListNew { .. }
                        | Op::TupleNew { .. }
                        | Op::ListGet { .. }
                        | Op::ListMap { .. }
                        | Op::ListFilter { .. }
                )
                .then(|| id.as_str())
            })
            .collect();
        for id in lists {
            let slot = self.entry_handle_slot("list.handle.")?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The slot of the handle of every `dict.new` and `dict.get` (AZ-0099,
        // slice 4d), on the rule of the handle: one slot per read, released
        // by every exit through R19.
        let dicts: Vec<&'f str> = self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter_map(|instruction| {
                let id = instruction.result.as_ref()?;
                matches!(instruction.op, Op::DictNew { .. } | Op::DictGet { .. })
                    .then(|| id.as_str())
            })
            .collect();
        for id in dicts {
            let slot = self.entry_handle_slot("dict.handle.")?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The slot of the handle of the environment of every `fn.closure`
        // (R39 roots it) and of every `closure.get` whose value may carry a
        // reference (AZ-0066, slice 2): on the rule of the handle, one slot
        // per value, released by every exit through R19, unless the function
        // value leaves with a returned box.
        for instruction in self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter(|instruction| {
                matches!(instruction.op, Op::FnClosure { .. } | Op::ClosureGet { .. })
            })
        {
            let id = instruction
                .result
                .as_ref()
                .map(ValueId::as_str)
                .expect("both closure forms define a value");
            let prefix = match instruction.op {
                Op::FnClosure { .. } => "closure.handle.",
                _ => "closure.read.",
            };
            let slot = self.entry_handle_slot(prefix)?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The slot of the handle of every `class.new`, `instance.new`,
        // `instance.get` and `instance.call` (AZ-0158): R46 and R47 root a
        // new object, R48 and R50 may bring back a box that carries a
        // reference; one slot per value, released by every exit through R19,
        // unless a module-level binding registers the value or it leaves with
        // a returned box (the rule of the handle).
        for instruction in self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter(|instruction| {
                matches!(
                    instruction.op,
                    Op::ClassNew { .. }
                        | Op::InstanceNew { .. }
                        | Op::InstanceGet { .. }
                        | Op::InstanceCall { .. }
                )
            })
        {
            let id = instruction
                .result
                .as_ref()
                .map(ValueId::as_str)
                .expect("the class forms with a handle define a value");
            let prefix = match instruction.op {
                Op::ClassNew { .. } => "class.handle.",
                Op::InstanceNew { .. } => "instance.handle.",
                Op::InstanceGet { .. } => "instance.read.",
                _ => "instance.call.",
            };
            let slot = self.entry_handle_slot(prefix)?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The slot of the handle a call brings back (AZ-0099, slice 4c,
        // D-C10): one per call whose result is a box, or of type `str` that
        // may be a built string (AZ-0140, rule 7 of the string analysis),
        // filled after the call with the handle the returned box carries
        // when it carries one and no slot of this function already holds it.
        // Created before any block lowers, like the others, so every exit
        // releases it.
        let calls: Vec<&'f str> = self
            .ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .filter(|instruction| {
                let Some(result) = &instruction.result else {
                    return false;
                };
                match (&instruction.op, &instruction.ty) {
                    // A `function` result is a box too: a closure returned by a
                    // direct call carries the handle of its environment.
                    (Op::Call { .. }, Some(Type::Dynamic | Type::Union(_) | Type::Function)) => {
                        true
                    }
                    // The text of a pending error is a managed string whose handle the function releases (AZ-0157).
                    (Op::ErrTake, _) => true,
                    // The text of a value is a managed string whose handle the function releases (AZ-0161).
                    (Op::ValueText { .. }, _) => true,
                    // A scalar value, a slice and a repetition of a string are
                    // managed strings whose handle the function releases (AZ-0164).
                    (Op::StrGet { .. } | Op::StrSlice { .. } | Op::StrRepeat { .. }, _) => true,
                    // The `upper` and the `split` of a string are managed boxes whose handle the function releases (AZ-0171).
                    (Op::StrUpper { .. } | Op::StrSplit { .. }, _) => true,
                    // The keys of a dict and the name of a kind carry a handle the function releases (AZ-0165).
                    (Op::DictKeys { .. }, _) => true,
                    (Op::TypeName { .. }, _) => true,
                    // The string of a code point and the hexadecimal of an int
                    // are managed strings whose handle the function releases (AZ-0342).
                    (Op::IntChr { .. } | Op::IntHex { .. }, _) => true,
                    (Op::Call { .. }, Some(Type::Str)) => self.plan.built.contains(result.as_str()),
                    // The box a call through a value returns may carry a
                    // handle (AZ-0066).
                    (Op::DynCall { .. }, _) => true,
                    _ => false,
                }
            })
            .filter_map(|instruction| instruction.result.as_ref().map(ValueId::as_str))
            .collect();
        for id in calls {
            let slot = self.entry_handle_slot("call.handle.")?;
            self.handle_slots.push(slot);
            self.handle_of.insert(id, slot);
        }
        // The frame slot of every owner local and of every drop flag exists
        // before any block lowers (A2): a release in any block reads them,
        // whatever the order of the blocks. A slot starts empty: the owner
        // holds no block before its first allocation, and a path that
        // reaches a release under a flag without allocating finds the flag
        // clear.
        if let Some(plan) = &self.release_plan {
            let owners: Vec<(String, Vec<String>)> = plan
                .owners
                .iter()
                .map(|owner| {
                    (
                        owner.name.clone(),
                        owner
                            .values
                            .iter()
                            .map(|value| value.as_str().to_owned())
                            .collect(),
                    )
                })
                .collect();
            let on_entry = plan.flags_on_entry().to_vec();
            // The id of each flag, in the order of its slot.
            let ids: Vec<usize> = plan.flags.iter().map(|flag| flag.id).collect();
            for (name, values) in owners {
                let slot = self.entry_null_slot(&format!("owner.{name}."))?;
                for value in values {
                    self.owner_of_value.insert(value, slot);
                }
                self.owner_slots.insert(name, slot);
            }
            for (index, id) in ids.into_iter().enumerate() {
                let slot = self.entry_flag_slot()?;
                self.flag_slots.push(slot);
                if self.flag_of_id.insert(id, index).is_some() {
                    return Err(self.internal(
                        format!("@{}", self.ir.name.as_str()),
                        format!(
                            "two drop flags carry the id {id}: the analysis and the plan disagree"
                        ),
                    ));
                }
            }
            // The drop flags set on entry (AZ-0147): those of the owner
            // parameters, which hold their block from the entry. One store of
            // `1` into each, after every zero store and before the terminator
            // of the prologue, in the order of the plan.
            for id in on_entry {
                let slot = self.flag_slot(id).ok_or_else(|| {
                    self.internal(
                        format!("@{}", self.ir.name.as_str()),
                        format!(
                            "the drop flag {id} is set on entry but the plan published no slot for it"
                        ),
                    )
                })?;
                self.entry_flag_set(slot)?;
            }
        }
        // The parameters bind in `body` once the slots exist: an owner
        // parameter stores its block into the slot of its owner local.
        self.lower_parameters()?;
        for block in &self.ir.blocks {
            if self.reachable.contains(block.label.as_str()) {
                self.lower_block(block)?;
            }
        }
        Ok(())
    }

    /// An `alloca` of a pointer in the prologue `entry` that holds the null
    /// pointer from the start of the function: the slot of an owner local,
    /// empty until its first allocation stores the address of a block.
    fn entry_null_slot(&mut self, prefix: &str) -> Result<PointerValue<'ctx>, LoweringError> {
        let slot = self.entry_alloca(self.abi.ptr, prefix)?;
        let current = self.builder.get_insert_block();
        let term = self
            .entry_term
            .expect("the prologue is built before any instruction");
        self.builder.position_before(&term);
        let null = self.abi.ptr.const_null();
        let stored = self
            .builder
            .build_store(slot, null)
            .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error));
        if let Some(current) = current {
            self.builder.position_at_end(current);
        }
        stored?;
        Ok(slot)
    }

    /// An `alloca` of a byte in the prologue `entry` that holds zero from
    /// the start of the function: the slot of a drop flag.
    fn entry_flag_slot(&mut self) -> Result<PointerValue<'ctx>, LoweringError> {
        let slot = self.entry_alloca(self.abi.i8, "flag.")?;
        let current = self.builder.get_insert_block();
        let term = self
            .entry_term
            .expect("the prologue is built before any instruction");
        self.builder.position_before(&term);
        let stored = self
            .builder
            .build_store(slot, self.abi.i8.const_zero())
            .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error));
        if let Some(current) = current {
            self.builder.position_at_end(current);
        }
        stored?;
        Ok(slot)
    }

    /// Stores `1` into the drop flag `slot` before the terminator of the
    /// prologue: a flag set on entry to the function (AZ-0147), after the
    /// zero store of every flag.
    fn entry_flag_set(&mut self, slot: PointerValue<'ctx>) -> Result<(), LoweringError> {
        let current = self.builder.get_insert_block();
        let term = self
            .entry_term
            .expect("the prologue is built before any instruction");
        self.builder.position_before(&term);
        let stored = self
            .builder
            .build_store(slot, self.abi.i8.const_int(1, false))
            .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error));
        if let Some(current) = current {
            self.builder.position_at_end(current);
        }
        stored.map(|_| ())
    }

    /// The index, in `flag_slots`, of the drop flag the analysis numbered
    /// `id` (AZ-0147, F3): `None` for a flag the plan did not publish.
    fn flag_index(&self, id: usize) -> Option<usize> {
        self.flag_of_id.get(&id).copied()
    }

    /// The frame slot of the drop flag the analysis numbered `id`; `None`
    /// for a flag the plan did not publish (rule 10 of section 3.6).
    fn flag_slot(&self, id: usize) -> Option<PointerValue<'ctx>> {
        self.flag_index(id)
            .and_then(|index| self.flag_slots.get(index))
            .copied()
    }

    /// The frame slot of the owner local that the `own<T, A>` value `id` is
    /// bound to (A2): every allocation into the local stored its address
    /// there. Missing only if the plan and the IR disagree.
    fn owner_slot(
        &self,
        id: &ValueId,
        position: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        self.owner_of_value
            .get(id.as_str())
            .copied()
            .ok_or_else(|| {
                self.internal(
                    position,
                    format!(
                        "the owner {id} is bound to no owner local: the plan and the IR disagree"
                    ),
                )
            })
    }

    /// What the lowering of a release point needs for this function.
    fn release_context(&self) -> ReleaseContext<'ctx> {
        ReleaseContext {
            release: self.abi.mem_release,
            ctx: self.ctx(),
            allocator: abi::HOST_ALLOCATOR,
            pointer_type: self.abi.ptr,
            flag_type: self.abi.i8,
            flags: self.flag_slots.clone(),
        }
    }

    /// The leaf of one released owner of the plan: the slot of its local,
    /// the drop flag that guards its release when the mode is under a flag,
    /// every other flag of the owner the tables clear with it (TYPES-12,
    /// F6), and its layout. The flags are named by the index of their slot
    /// ([`Self::flag_index`]), which [`block::lower_releases`] reads.
    fn leaf_of(&self, entry: &ReleaseEntry, position: &str) -> Result<Leaf<'ctx>, LoweringError> {
        let owner = *self.owner_slots.get(&entry.owner).ok_or_else(|| {
            self.internal(
                position,
                format!(
                    "the owner `{}` has no frame slot: the plan and the IR disagree",
                    entry.owner
                ),
            )
        })?;
        let unpublished = |what: String| {
            unsupported(
                position,
                what,
                "a release under, or clearing, a drop flag the analysis did not publish",
            )
        };
        let flag = match entry.mode {
            Mode::Always => None,
            Mode::IfFlag(id) => Some(
                self.flag_index(id)
                    .ok_or_else(|| unpublished(format!("the release of `{}`", entry.owner)))?,
            ),
        };
        let mut clears = Vec::new();
        for id in entry.clears.iter().copied() {
            let index = self.flag_index(id).ok_or_else(|| {
                unpublished(format!(
                    "the release of `{}`, which clears the drop flag {id}",
                    entry.owner
                ))
            })?;
            if Some(index) != flag {
                clears.push(index);
            }
        }
        Ok(Leaf {
            owner,
            flag,
            clears,
            size: abi::ELEMENT_SIZE,
            align: i64::from(entry.align),
        })
    }

    /// Emits the releases of `entries` at the position of the builder, one
    /// per owner, through [`lower_releases`]: the builder continues after
    /// them, in the last continuation block when a release was under a flag.
    fn lower_release_entries(
        &mut self,
        entries: &[ReleaseEntry],
        prefix: &str,
        position: &str,
    ) -> Result<(), LoweringError> {
        if entries.is_empty() {
            return Ok(());
        }
        let mut leaves = Vec::with_capacity(entries.len());
        for entry in entries {
            leaves.push((self.leaf_of(entry, position)?, entry.mode));
        }
        let context = self.release_context();
        lower_releases(
            self.context,
            self.builder,
            self.value,
            &context,
            &leaves,
            prefix,
        )
        .map_err(|error| LoweringError::Llvm {
            position: position.to_owned(),
            message: error.to_string(),
        })
    }

    /// Stores `value` into the slot of the drop flag the analysis numbered
    /// `flag`.
    fn store_flag(&mut self, flag: usize, set: bool, position: &str) -> Result<(), LoweringError> {
        let Some(slot) = self.flag_slot(flag) else {
            return Err(unsupported(
                position,
                format!("the drop flag {flag}"),
                "a drop flag the analysis did not publish",
            ));
        };
        let value = self.abi.i8.const_int(u64::from(set), false);
        self.builder
            .build_store(slot, value)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// Emits what the plan places at `point` (AZ-0145, section 3.5): the
    /// flags set there first, so that a release under a flag reads the value
    /// of its path; the releases of the last-use sites; the flags cleared
    /// there; then, before an instruction, the assignment releases of the
    /// statement that begins there, and, before a `ret`, the cleanup of the
    /// exit of that block and the ladder of the block of error handling when
    /// `point` is the entry of that block (AZ-0145, slice 2). The releases
    /// may end the current block with a branch around a release under a
    /// flag: the builder then continues in the block that follows.
    fn lower_plan_at(&mut self, point: &IrPoint, terminator: bool) -> Result<(), LoweringError> {
        let Some(plan) = &self.release_plan else {
            return Ok(());
        };
        let position = format!("@{}/{}/{}", self.ir.name.as_str(), point.block, point.index);
        let sets = plan.sets_at(point).to_vec();
        let clears = plan.clears_at(point).to_vec();
        let sites: Vec<ReleaseEntry> = plan.sites_at(point).to_vec();
        let assignments: Vec<ReleaseEntry> = if terminator {
            Vec::new()
        } else {
            plan.assignments_at(point).to_vec()
        };
        let exits: Vec<ReleaseEntry> = if terminator {
            plan.exit_at(point).to_vec()
        } else {
            Vec::new()
        };
        // The ladder of the block of error handling (AZ-0145, slice 2) lies
        // at the entry of that block, which a bare block lowers here once,
        // before its `ret_err`.
        let ladder: Vec<ReleaseEntry> = plan.ladder_at(point).to_vec();
        for flag in sets {
            self.store_flag(flag, true, &position)?;
        }
        self.lower_release_entries(&sites, "site.", &position)?;
        for flag in clears {
            self.store_flag(flag, false, &position)?;
        }
        self.lower_release_entries(&assignments, "assign.", &position)?;
        self.lower_release_entries(&exits, "exit.", &position)?;
        self.lower_release_entries(&ladder, "ladder.", &position)
    }

    /// The prologue `entry`: for a function the call-depth bracket of 5.2,
    /// then `br body`; for the module body only `br body`.
    fn lower_prologue(&mut self, is_module_body: bool) -> Result<(), LoweringError> {
        let position = format!("@{}", self.ir.name.as_str());
        self.builder
            .position_at_end(self.prologue.expect("the prologue exists"));
        let body = self.blocks["entry"];
        // The module body has no bracket (6.5), nor has a dynamic entry: R13
        // runs the bracket of a call through a value before it calls the
        // entry (4.1).
        if is_module_body || self.shape == Shape::Dynamic {
            self.entry_term = Some(
                self.builder
                    .build_unconditional_branch(body)
                    .map_err(|error| self.llvm(position, error))?,
            );
            return Ok(());
        }
        let depth = self.thread_field(abi::THREAD_CALL_DEPTH, &position)?;
        let old_depth = self
            .builder
            .build_load(self.abi.i64, depth, "old_depth")
            .map_err(|error| self.llvm(position.clone(), error))?
            .into_int_value();
        self.old_depth = Some(old_depth);
        let new_depth = self
            .builder
            .build_int_add(old_depth, self.abi.i64.const_int(1, false), "new_depth")
            .map_err(|error| self.llvm(position.clone(), error))?;
        let max_slot = self.thread_field(abi::THREAD_MAX_CALL_DEPTH, &position)?;
        let max = self
            .builder
            .build_load(self.abi.i64, max_slot, "max_depth")
            .map_err(|error| self.llvm(position.clone(), error))?
            .into_int_value();
        let over = self
            .builder
            .build_int_compare(IntPredicate::UGT, new_depth, max, "depth_over")
            .map_err(|error| self.llvm(position.clone(), error))?;
        let depth_fail = self.context.append_basic_block(self.value, "depth_fail");
        let depth_ok = self.context.append_basic_block(self.value, "depth_ok");
        self.entry_term = Some(
            self.builder
                .build_conditional_branch(over, depth_fail, depth_ok)
                .map_err(|error| self.llvm(position.clone(), error))?,
        );
        // The failed call does not count: `call_depth` is unchanged, R7
        // stores code 5 and the error return follows.
        self.builder.position_at_end(depth_fail);
        let code = self.abi.i32.const_int(
            abi::error_code(azro_ir::ErrorCode::StackOverflow) as u64,
            true,
        );
        self.builder
            .build_call(self.abi.raise, &[self.ctx().into(), code.into()], "")
            .map_err(|error| self.llvm(position.clone(), error))?;
        self.return_error(&position)?;
        self.builder.position_at_end(depth_ok);
        self.builder
            .build_store(depth, new_depth)
            .map_err(|error| self.llvm(position.clone(), error))?;
        self.builder
            .build_unconditional_branch(body)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// The null value: the box `AZVK_NONE` of 3.3, which R3 prints as `null`.
    fn none_box(&self) -> StructValue<'ctx> {
        self.abi.value.const_named_struct(&[
            self.abi
                .i64
                .const_int(abi::kind_code(Kind::None), false)
                .into(),
            self.abi.i64.const_zero().into(),
        ])
    }

    /// The value an edge carries to a block parameter of type `parameter`: a
    /// scalar takes its box where it crosses when the parameter is a box,
    /// whatever its kind — an `int`, a `float` or a `bool` in the kind of its
    /// value, a `str` as the box `AZVK_STR_STATIC` (ABI 3.3). The Typed IR
    /// admits a scalar for a `dynamic` or a `union` parameter (T3), so a
    /// local merged from arms of different kinds reaches its block parameter
    /// as a box on every edge, as a `ret` and a call carry a scalar to a box
    /// result and a box parameter ([`Self::result_value`],
    /// [`Self::argument_value`]). A scalar parameter receives the scalar.
    fn edge_value(
        &mut self,
        value: Val<'ctx>,
        parameter: &Type,
        position: &str,
    ) -> Result<BasicValueEnum<'ctx>, LoweringError> {
        match value {
            Val::Str { .. } => Ok(BasicValueEnum::StructValue(
                self.box_value(value, position)?,
            )),
            Val::Int(_) | Val::Float(_) | Val::Bool(_)
                if matches!(parameter, Type::Dynamic | Type::Union(_)) =>
            {
                Ok(BasicValueEnum::StructValue(
                    self.box_value(value, position)?,
                ))
            }
            other => Ok(other.basic()),
        }
    }

    /// The value at a function boundary (ABI 4.1): a `bool` is one byte, a
    /// `float` a `double` and a `str` its box.
    fn boundary_value(
        &mut self,
        value: Val<'ctx>,
        position: &str,
    ) -> Result<BasicValueEnum<'ctx>, LoweringError> {
        match value {
            Val::Str { .. } => self.edge_value(value, &Type::Str, position),
            Val::Bool(byte) => Ok(BasicValueEnum::IntValue(
                self.builder
                    .build_int_z_extend(byte, self.abi.i8, "")
                    .map_err(|error| self.llvm(position, error))?,
            )),
            other => Ok(other.basic()),
        }
    }

    /// The value of an argument at a call (ABI 4.1): a [`Self::boundary_value`],
    /// boxed when the parameter of the callee is a box and the value is a
    /// scalar. A scalar passed to a parameter annotated `list` (p4 of the
    /// review of AZ-0099) then crosses as a box of its kind, which the list
    /// service of the callee refuses at run time, instead of failing the
    /// verifier of LLVM; the type of the parameter is read from the callee.
    fn argument_value(
        &mut self,
        value: Val<'ctx>,
        parameter: Option<&BasicMetadataTypeEnum<'ctx>>,
        position: &str,
    ) -> Result<BasicValueEnum<'ctx>, LoweringError> {
        match (parameter, value) {
            (
                Some(BasicMetadataTypeEnum::StructType(_)),
                Val::Int(_) | Val::Float(_) | Val::Bool(_),
            ) => Ok(BasicValueEnum::StructValue(
                self.box_value(value, position)?,
            )),
            (_, other) => self.boundary_value(other, position),
        }
    }

    /// The value a `ret` returns (ABI 4.1): a [`Self::boundary_value`], or
    /// the box of a scalar when the result of the function is a box. A
    /// function whose result is `dynamic` returns a list on one path and a
    /// scalar on another (an element or `0`, p6 of the review of AZ-0099);
    /// the verifier of LLVM refuses a scalar returned where the function
    /// declares a box. The box of a scalar carries no handle, so the
    /// transfer of D-C10 gives the caller nothing to release for it.
    fn result_value(
        &mut self,
        value: Val<'ctx>,
        position: &str,
    ) -> Result<BasicValueEnum<'ctx>, LoweringError> {
        // A `function` result is a box that may carry the handle of an
        // environment (AZ-0066, slice 2).
        let boxed_result = matches!(
            self.ir.result,
            Type::Dynamic | Type::Union(_) | Type::Function
        );
        match (boxed_result, value) {
            (true, Val::Int(_) | Val::Float(_) | Val::Bool(_)) => Ok(BasicValueEnum::StructValue(
                self.box_value(value, position)?,
            )),
            (_, other) => self.boundary_value(other, position),
        }
    }

    /// The parameters of the function, bound in `body` before the first IR
    /// instruction; a `bool` parameter arrives as one byte (4.1); an owner
    /// parameter stores the block the caller passed into the slot of its
    /// owner local (AZ-0147).
    fn lower_parameters(&mut self) -> Result<(), LoweringError> {
        self.builder.position_at_end(self.blocks["entry"]);
        for (index, param) in self.ir.params.iter().enumerate() {
            if self.shape == Shape::Dynamic {
                let position = format!("@{}", self.ir.name.as_str());
                let lowered = self.dynamic_parameter(index, &param.ty, &position)?;
                self.define(&param.name, param.ty.clone(), lowered);
                continue;
            }
            let value = self
                .value
                .get_nth_param(index as u32 + 1)
                .expect("a declared parameter");
            let lowered = match (param.ty.clone(), value) {
                (Type::Bool, BasicValueEnum::IntValue(byte)) => Val::Bool(
                    self.builder
                        .build_int_compare(IntPredicate::NE, byte, self.abi.i8.const_zero(), "")
                        .map_err(|error| self.llvm(format!("@{}", self.ir.name.as_str()), error))?,
                ),
                (Type::Int, BasicValueEnum::IntValue(int)) => Val::Int(int),
                (Type::Float, BasicValueEnum::FloatValue(float)) => Val::Float(float),
                (
                    Type::Dynamic | Type::Union(_) | Type::Str | Type::Function,
                    BasicValueEnum::StructValue(struct_),
                ) => Val::Box(struct_),
                // An owner parameter (AZ-0147): the caller passed the address
                // of its block. It goes into the frame slot of the owner
                // local of the parameter, the slot every release of the
                // parameter loads, and the value lowers to that slot (A2).
                (Type::Own { .. }, BasicValueEnum::PointerValue(block)) => {
                    let position = format!("@{}", self.ir.name.as_str());
                    let slot = self
                        .owner_slots
                        .get(param.name.as_str())
                        .copied()
                        .ok_or_else(|| {
                            self.internal(
                                position.clone(),
                                format!(
                                    "the parameter {} is an owner the plan did not publish: the plan and the IR disagree",
                                    param.name
                                ),
                            )
                        })?;
                    self.builder
                        .build_store(slot, block)
                        .map_err(|error| self.llvm(position, error))?;
                    self.owner_of_value
                        .insert(param.name.as_str().to_owned(), slot);
                    Val::Slot(slot)
                }
                _ => unreachable!("a parameter has the type of its declaration"),
            };
            self.define(&param.name, param.ty.clone(), lowered);
        }
        // A dynamic entry reads a scalar parameter behind the type check of
        // R16, which ends in a continuation block: the body of the IR entry
        // block is emitted in the last of them.
        if self.shape == Shape::Dynamic {
            let continued = self
                .builder
                .get_insert_block()
                .is_some_and(|block| block != self.blocks["entry"]);
            if continued {
                let continuation = self
                    .builder
                    .get_insert_block()
                    .expect("the continuation of the parameter checks exists");
                self.blocks.insert("entry", continuation);
            }
        }
        Ok(())
    }

    /// Adds to the `phi` nodes of the target the arguments an edge passes;
    /// `predecessor` is the LLVM block holding the edge's terminator.
    fn add_incoming(
        &mut self,
        target: &Label,
        args: &[ValueId],
        predecessor: BasicBlock<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let Some(phis) = self.phis.get(target.as_str()) else {
            return if args.is_empty() {
                Ok(())
            } else {
                Err(self.internal(
                    position,
                    format!(
                        "block {target} takes no parameter but the edge passes {}",
                        args.len()
                    ),
                ))
            };
        };
        if phis.len() != args.len() {
            return Err(self.internal(
                position,
                format!(
                    "block {target} takes {} parameters but the edge passes {}",
                    phis.len(),
                    args.len()
                ),
            ));
        }
        // The type of each parameter of the target block decides what an
        // edge carries to it ([`Self::edge_value`]).
        let ir = self.ir;
        let parameters: Vec<&Type> = ir
            .blocks
            .iter()
            .find(|block| block.label.as_str() == target.as_str())
            .map(|block| block.params.iter().map(|param| &param.ty).collect())
            .unwrap_or_default();
        for (index, arg) in args.iter().enumerate() {
            let parameter = parameters.get(index).copied().unwrap_or(&Type::Dynamic);
            let value = self.edge_value(self.value(arg)?, parameter, position)?;
            self.phis[target.as_str()][index].add_incoming(&[(&value, predecessor)]);
        }
        Ok(())
    }

    fn lower_block(&mut self, block: &'f Block) -> Result<(), LoweringError> {
        let label = block.label.as_str();
        self.builder.position_at_end(self.blocks[label]);
        let phi_values: Vec<BasicValueEnum<'ctx>> =
            self.phis.get(label).map_or_else(Vec::new, |phis| {
                phis.iter().map(|phi| phi.as_basic_value()).collect()
            });
        for (param, value) in block.params.iter().zip(phi_values) {
            let lowered = match (param.ty.clone(), value) {
                (Type::Bool, BasicValueEnum::IntValue(int)) => Val::Bool(int),
                (Type::Int, BasicValueEnum::IntValue(int)) => Val::Int(int),
                (Type::Float, BasicValueEnum::FloatValue(float)) => Val::Float(float),
                (
                    Type::Dynamic | Type::Union(_) | Type::Str | Type::Function,
                    BasicValueEnum::StructValue(struct_),
                ) => Val::Box(struct_),
                // The explicit domain (AZ-0145, A2): the parameter of a block
                // where two bindings of a reference, or of an owner local,
                // merge is a pointer: the address of the reference, or the
                // slot of the owner local, the same on every edge.
                (Type::Ref { .. }, BasicValueEnum::PointerValue(address)) => Val::Ptr(address),
                (Type::Own { .. }, BasicValueEnum::PointerValue(slot)) => Val::Slot(slot),
                _ => unreachable!("a phi has the type of its parameter"),
            };
            self.define(&param.name, param.ty.clone(), lowered);
        }
        for (index, instruction) in block.instrs.iter().enumerate() {
            // What the plan places before this instruction (AZ-0145).
            self.lower_plan_at(
                &IrPoint {
                    block: label.to_owned(),
                    index,
                },
                false,
            )?;
            // The built values whose last use the instruction follows are
            // released before it (AZ-0099, slice 4f).
            let before = self.position(label, index);
            let released = self.released_at_last_use(&before)?;
            self.release_makers(&released, &before)?;
            self.lower_instruction(instruction, &self.position(label, index))?;
            // The temporaries whose statement ends with this instruction are
            // released right after it (AZ-0184).
            let position = self.position(label, index);
            let released = self.released_temporaries(&position)?;
            self.release_makers(&released, &position)?;
        }
        // The sites, the flag stores and the cleanup of the exit that lie at
        // the entry of the terminator.
        self.lower_plan_at(
            &IrPoint {
                block: label.to_owned(),
                index: block.instrs.len(),
            },
            true,
        )?;
        // The built values whose last use the terminator follows.
        let before = self.position(label, block.instrs.len());
        let released = self.released_at_last_use(&before)?;
        self.release_makers(&released, &before)?;
        self.lower_terminator(
            &block.term,
            &self.position(label, block.instrs.len()),
            label,
        )
    }

    /// The boxed form of a scalar: the kind byte in `meta`, the payload in
    /// the second field (3.3); built from the zero box, never from `undef`.
    /// A `str` is the box `AZVK_STR_STATIC`: the byte length above the kind
    /// byte in `meta`, the address of the first byte in the second field.
    /// A `float` is the box `AZVK_FLOAT`: nothing above the kind byte, and
    /// the bit pattern of the `double` in the second field (3.3), which the
    /// runtime reads back with `f64::from_bits`; R3 builds the text from it.
    fn box_value(
        &mut self,
        operand: Val<'ctx>,
        position: &str,
    ) -> Result<StructValue<'ctx>, LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let (meta, payload): (IntValue<'ctx>, IntValue<'ctx>) = match operand {
            Val::Int(value) => (
                self.abi.i64.const_int(abi::kind_code(Kind::Int), false),
                value,
            ),
            Val::Float(value) => (
                self.abi.i64.const_int(abi::kind_code(Kind::Float), false),
                // `bitcast` reinterprets the 64 bits: the payload is the
                // pattern of the double, never its integer value.
                self.builder
                    .build_bit_cast(value, self.abi.i64, "")
                    .map_err(build)?
                    .into_int_value(),
            ),
            Val::Bool(value) => (
                self.abi.i64.const_int(abi::kind_code(Kind::Bool), false),
                self.builder
                    .build_int_z_extend(value, self.abi.i64, "")
                    .map_err(build)?,
            ),
            Val::Str { data, len } => {
                let shifted = self
                    .builder
                    .build_left_shift(
                        len,
                        self.abi.i64.const_int(abi::STR_STATIC_LEN_SHIFT, false),
                        "",
                    )
                    .map_err(build)?;
                let meta = self
                    .builder
                    .build_or(
                        self.abi
                            .i64
                            .const_int(abi::kind_code(Kind::StrStatic), false),
                        shifted,
                        "",
                    )
                    .map_err(build)?;
                let address = self
                    .builder
                    .build_ptr_to_int(data, self.abi.i64, "")
                    .map_err(build)?;
                (meta, address)
            }
            Val::Box(_) | Val::Slot(_) | Val::Ptr(_) => {
                return Err(self.internal(
                    position,
                    "a box, an owner or a reference is boxed again where the verifier admitted a scalar",
                ));
            }
        };
        let zero = self.abi.value.const_zero();
        let with_kind = self
            .builder
            .build_insert_value(zero, meta, 0, "")
            .map_err(build)?;
        let boxed = self
            .builder
            .build_insert_value(with_kind, payload, 1, "")
            .map_err(build)?;
        Ok(match boxed {
            AggregateValueEnum::StructValue(struct_) => struct_,
            _ => unreachable!("an insertvalue on a struct gives a struct"),
        })
    }

    /// The borrowed pair of a string constant (ABI 3.2): the address of the
    /// first byte and the byte length. The bytes are the private constant
    /// [`lower_module`] created for the text: UTF-8, without a terminator
    /// (they may hold zero bytes: the length travels with the address) and
    /// aligned on one byte. The literal is the key: the same text in two
    /// functions is one constant, read by both.
    fn string_constant(&self, text: &str) -> Val<'ctx> {
        let data = self
            .strings
            .get(text)
            .copied()
            .expect("every const.str of the module has its constant");
        let len = self.abi.i64.const_int(text.len() as u64, false);
        Val::Str { data, len }
    }

    /// The box of a string operand of R18: a literal takes its box
    /// `AZVK_STR_STATIC` (3.3); a value that crossed an edge or is a
    /// concatenation result is its box already.
    fn string_box(
        &mut self,
        operand: &ValueId,
        position: &str,
    ) -> Result<StructValue<'ctx>, LoweringError> {
        match self.value(operand)? {
            Val::Str { .. } => self.box_value(self.value(operand)?, position),
            Val::Box(boxed) => Ok(boxed),
            _ => Err(self.internal(
                position,
                format!("operand {operand} is not a string where the plan admits it"),
            )),
        }
    }

    /// `dyn.binop Add` on two string boxes (AZ-0099, slice 3): R18 builds
    /// the result on the managed heap and roots it. The two operand boxes
    /// are stored to slots of the entry block so that their addresses can be
    /// passed (4.3); the status is tested before the result is read; the box
    /// `AZVK_STR` of the result is the value, and its handle also goes to a
    /// slot of the frame that every exit releases through R19 (rule M5).
    fn string_concat(
        &mut self,
        defined: Option<&'f ValueId>,
        lhs: &ValueId,
        rhs: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let left = self.string_box(lhs, position)?;
        let right = self.string_box(rhs, position)?;
        let left_slot = self.entry_alloca(self.abi.value, "concat.a.")?;
        let right_slot = self.entry_alloca(self.abi.value, "concat.b.")?;
        let out = self.entry_alloca(self.abi.value, "concat.out.")?;
        self.builder
            .build_store(left_slot, left)
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_store(right_slot, right)
            .map_err(|error| self.llvm(position, error))?;
        let call = self
            .builder
            .build_call(
                self.abi.concat,
                &[
                    self.ctx().into(),
                    left_slot.into(),
                    right_slot.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R18 returns AZ_ERR_OUT_OF_MEMORY on an exhausted heap, the error
        // 13 over the limit of the language, and the error 14 on a target
        // without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let handle_slot = self.handle_slot(defined, position)?;
        self.release_before_store(defined, handle_slot, position)?;
        self.builder
            .build_store(handle_slot, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Box(boxed))
    }

    /// An arithmetic `dyn.binop` on two boxes (AZ-0354): R12 with the code of
    /// the operator and the two boxes stored to slots of the entry block; the
    /// status takes the error edge, as after every service, and the result is
    /// the box R12 wrote. The result may carry a handle: R12 concatenates two
    /// strings through R18 (B-74), and answers an `int`, a `float` or a
    /// `bool` otherwise, boxes without a handle. The handle goes to the slot
    /// of the result, after the release of the handle the slot holds (the
    /// loop rule, AZ-0154): the release is followed by its store at once, as
    /// for every maker.
    #[allow(clippy::too_many_arguments)]
    fn dynamic_binop(
        &mut self,
        defined: Option<&'f ValueId>,
        op: OperatorCode,
        lhs: &ValueId,
        rhs: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let left = self.box_slot(self.boxed_operand(lhs, position)?, "binop.l.", position)?;
        let right = self.box_slot(self.boxed_operand(rhs, position)?, "binop.r.", position)?;
        let out = self.entry_alloca(self.abi.value, "binop.out.")?;
        let code = self.abi.i32.const_int(abi::operator_code(op) as u64, true);
        let call = self
            .builder
            .build_call(
                self.abi.dy_binop,
                &[
                    self.ctx().into(),
                    code.into(),
                    left.into(),
                    right.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        // R12 builds a string for two string operands (B-74): the plan of the
        // releases gives the result a slot, and the handle it carries (none
        // for a number or a `bool`) is stored there for the exits to release.
        let key = defined.map_or("", ValueId::as_str);
        if let Some(&slot) = self.handle_of.get(key) {
            let handle = self.carried_handle(boxed, position)?;
            self.release_before_store(defined, slot, position)?;
            self.builder
                .build_store(slot, handle)
                .map_err(|error| self.llvm(position, error))?;
        }
        Ok(Val::Box(boxed))
    }

    /// `dyn.binop` of `in` or `not in` on a right operand the plan proves no
    /// string (AZ-0354): R12 answers a `bool` box, whose payload is the byte
    /// the condition reads. A `not in` asks R12 for `in` and negates the
    /// answer by one `xor`, as the services R33 and R36 do (AZ-0343).
    fn membership_through_r12(
        &mut self,
        op: OperatorCode,
        lhs: &ValueId,
        rhs: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let Val::Box(boxed) = self.dynamic_binop(None, OperatorCode::In, lhs, rhs, "", position)?
        else {
            return Err(self.internal(position, "R12 answers a box for a membership"));
        };
        let payload = self
            .builder
            .build_extract_value(boxed, 1, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let answer = self
            .builder
            .build_int_compare(IntPredicate::NE, payload, self.abi.i64.const_zero(), name)
            .map_err(|error| self.llvm(position, error))?;
        if op == OperatorCode::In {
            return Ok(Val::Bool(answer));
        }
        let negated = self
            .builder
            .build_xor(answer, self.abi.i1.const_int(1, false), name)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Bool(negated))
    }

    /// `dyn.unop` on a box (AZ-0360): R11 with the code of the operator and
    /// the operand box stored to a slot of the entry block; the status takes
    /// the error edge, as after every service, and the result is the box R11
    /// wrote: an `int`, a `float` or a `bool`, which carries no handle, so
    /// the plan of the releases gives it no slot.
    fn dynamic_unop(
        &mut self,
        op: OperatorCode,
        operand: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let Some(service) = self.abi.dy_unop else {
            return Err(self.internal(position, "R11 is not declared for a `dyn.unop`"));
        };
        let boxed = self.box_slot(self.boxed_operand(operand, position)?, "unop.v.", position)?;
        let out = self.entry_alloca(self.abi.value, "unop.out.")?;
        let code = self.abi.i32.const_int(abi::operator_code(op) as u64, true);
        let call = self
            .builder
            .build_call(
                service,
                &[self.ctx().into(), code.into(), boxed.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let result = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        Ok(Val::Box(result))
    }

    /// `dyn.truthy` on a box (AZ-0360): R15 writes 1 or 0 to a byte; the
    /// status takes the error edge, as after every service, and the byte read
    /// as not 0 is the `bool` of the condition.
    fn dynamic_truthy(
        &mut self,
        operand: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let Some(service) = self.abi.dy_truthy else {
            return Err(self.internal(position, "R15 is not declared for a `dyn.truthy`"));
        };
        let boxed = self.box_slot(
            self.boxed_operand(operand, position)?,
            "truthy.v.",
            position,
        )?;
        let out = self.entry_alloca(self.abi.i8, "truthy.out.")?;
        let call = self
            .builder
            .build_call(service, &[self.ctx().into(), boxed.into(), out.into()], "")
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let byte = self
            .builder
            .build_load(self.abi.i8, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let truth = self
            .builder
            .build_int_compare(IntPredicate::NE, byte, self.abi.i8.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Bool(truth))
    }

    /// R5 or R6 on two ints, the result read only after the status is tested
    /// (4.5).
    fn integer_service(
        &mut self,
        service: FunctionValue<'ctx>,
        lhs: IntValue<'ctx>,
        rhs: IntValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let out = self.entry_alloca(self.abi.i64, "out.")?;
        let call = self
            .builder
            .build_call(
                service,
                &[self.ctx().into(), lhs.into(), rhs.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let result = self
            .builder
            .build_load(self.abi.i64, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(result))
    }

    /// The box of an operand the verifier typed as a box (V13): a box is
    /// taken as it is.
    fn boxed_operand(
        &self,
        operand: &ValueId,
        position: &str,
    ) -> Result<StructValue<'ctx>, LoweringError> {
        match self.value(operand)? {
            Val::Box(boxed) => Ok(boxed),
            _ => Err(self.internal(
                position,
                format!("operand {operand} is not a box where the verifier admitted a box"),
            )),
        }
    }

    /// A box stored to a slot of the entry block, so that its address can be
    /// passed to a service (4.3).
    fn box_slot(
        &mut self,
        boxed: StructValue<'ctx>,
        prefix: &str,
        position: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        let slot = self.entry_alloca(self.abi.value, prefix)?;
        self.builder
            .build_store(slot, boxed)
            .map_err(|error| self.llvm(position, error))?;
        Ok(slot)
    }

    /// The index of a read or a store of a list, as an `i64`: an `int` as it
    /// is; a box branches on its kind byte: a `bool` is read as 0 or 1, any
    /// other kind is checked through R16 first, which accepts `AZVK_INT`
    /// alone and records the code 8 with its text otherwise (the recorded
    /// `expected int, got float` of the corpus), then its payload is read as
    /// the index (3.3).
    fn list_index(
        &mut self,
        index: &ValueId,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        if self.ty(index)? == Type::Int {
            return match self.value(index)? {
                Val::Int(int) => Ok(int),
                _ => Err(self.internal(
                    position,
                    format!("operand {index} is not an int where the verifier typed it int"),
                )),
            };
        }
        let boxed = self.boxed_operand(index, position)?;
        let slot = self.box_slot(boxed, "list.index.", position)?;
        // An `int` is an index; a `bool` is one too, read as 1 or 0 as
        // `as_int` of the retired interpreter reads it (AZ-0099, TYPES-19).
        // The `bool` skips R16, which names the kinds it accepts: with
        // `AZVK_INT` alone the refusal keeps the recorded text
        // `expected int, got float`.
        let out = self.entry_alloca(self.abi.i64, "list.index.")?;
        let bool_block = self.block("list.index.bool");
        let int_block = self.block("list.index.int");
        let join = self.block("list.index.join");
        self.builder
            .build_conditional_branch(
                self.kind_is(boxed, Kind::Bool, position)?,
                bool_block,
                int_block,
            )
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(bool_block);
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let truth = self
            .builder
            .build_int_compare(IntPredicate::NE, payload, self.abi.i64.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        let one_or_zero = self
            .builder
            .build_int_z_extend(truth, self.abi.i64, "")
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_store(out, one_or_zero)
            .map_err(|error| self.llvm(position, error))?;
        self.jump(join, position)?;
        self.builder.position_at_end(int_block);
        let kinds = self.abi.i32.const_int(u64::from(abi::KINDS_INT), false);
        let call = self
            .builder
            .build_call(
                self.abi.type_check,
                &[self.ctx().into(), slot.into(), kinds.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.builder
            .build_store(out, payload)
            .map_err(|error| self.llvm(position, error))?;
        self.jump(join, position)?;
        self.builder.position_at_end(join);
        Ok(self
            .builder
            .build_load(self.abi.i64, out, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value())
    }

    /// `unbox` to an `int`, a `float` or a `bool` (AZ-0099, slice 4c): R16
    /// with the kinds of the target on the box, which records the type error
    /// of an element of another kind (the `expected int, got float` of the
    /// corpus), then its payload, read as the index of a list is. An `unbox`
    /// to another type stays outside the slice.
    fn unboxed(
        &mut self,
        operand: &ValueId,
        target: Option<&Type>,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let kind = match target {
            Some(Type::Int) => Kind::Int,
            Some(Type::Float) => Kind::Float,
            Some(Type::Bool) => Kind::Bool,
            Some(other) => {
                return Err(unsupported(
                    position,
                    format!("unbox -> {other}"),
                    "an `unbox` to a type other than int, float or bool is outside the slice",
                ));
            }
            None => return Err(self.internal(position, "unbox writes no result type; R1")),
        };
        let boxed = self.boxed_operand(operand, position)?;
        let slot = self.box_slot(boxed, "unbox.", position)?;
        let kinds = self.abi.i32.const_int(1 << abi::kind_code(kind), false);
        let call = self
            .builder
            .build_call(
                self.abi.type_check,
                &[self.ctx().into(), slot.into(), kinds.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let build = |error: BuilderError| self.llvm(position, error);
        Ok(match kind {
            // The bit pattern of the double, as `box_value` wrote it.
            Kind::Float => Val::Float(
                self.builder
                    .build_bit_cast(payload, self.abi.f64, "")
                    .map_err(build)?
                    .into_float_value(),
            ),
            // The payload of a `bool` box is 0 or 1: the `bool` of the body is
            // the comparison of the payload with zero, as a direct function
            // reads its one-byte parameter.
            Kind::Bool => Val::Bool(
                self.builder
                    .build_int_compare(IntPredicate::NE, payload, self.abi.i64.const_zero(), "")
                    .map_err(build)?,
            ),
            _ => Val::Int(payload),
        })
    }

    /// The slot of the handle of `defined`: a concatenation, a `list.new`, a
    /// `list.get`, a `dict.new`, a `dict.get` or a call whose result is a box.
    fn handle_slot(
        &self,
        defined: Option<&'f ValueId>,
        position: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        self.handle_of
            .get(defined.map_or("", ValueId::as_str))
            .copied()
            .ok_or_else(|| {
                self.internal(
                    position,
                    "a list form has no handle slot: the plan and the lowering differ",
                )
            })
    }

    /// The handle `handle` of `defined` stored into the slot of its
    /// instruction. An instruction that runs again in a loop overwrote the
    /// handle of its previous execution, which stayed a root of the thread
    /// until its end (AZ-0154): when no value of the function still holds
    /// that handle ([`crate::release_plan::store_releases`]), it is released
    /// through R19 right before the store. The slot then holds a handle of
    /// the thread or none, which R19 accepts; the operands of the instruction
    /// were read before, and an error edge leaves the previous handle in
    /// place for the ladder of the exits.
    fn store_handle(
        &mut self,
        defined: Option<&'f ValueId>,
        handle: IntValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let slot = self.handle_slot(defined, position)?;
        self.release_before_store(defined, slot, position)?;
        self.builder
            .build_store(slot, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// R19 on the handle `slot` holds before the store of the handle of
    /// `defined`, when the plan names `defined`.
    fn release_before_store(
        &mut self,
        defined: Option<&'f ValueId>,
        slot: PointerValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let Some(defined) = defined else {
            return Ok(());
        };
        let ir = self.ir;
        let releases = self
            .store_releases
            .get_or_insert_with(|| crate::release_plan::store_releases(ir));
        let release = releases.contains(defined.as_str());
        if release {
            self.release_handle(slot, position)?;
        }
        Ok(())
    }

    /// The slots the store of the module body at `position` releases right
    /// after it (AZ-0177): the plan names the makers of the stored value
    /// that nothing reads after the store, and a name without a slot is a
    /// fault of the lowering, as for a store of a handle.
    fn released_makers(
        &mut self,
        position: &str,
    ) -> Result<Vec<PointerValue<'ctx>>, LoweringError> {
        let ir = self.ir;
        let releases = self
            .binding_releases
            .get_or_insert_with(|| crate::release_plan::binding_releases(ir));
        let mut makers: Vec<&'f str> = Vec::new();
        if let Some(named) = releases.get(position) {
            makers.extend(named.iter().copied());
        }
        self.slots_of(
            &makers,
            position,
            "a maker the plan releases after its store has no handle slot",
        )
    }

    /// The slots of the built values whose last use precedes the instruction
    /// at `position` (AZ-0099, slice 4f): the plan names the makers whose
    /// value nothing reads after it on that path; they are released there and
    /// a name without a slot is a fault of the lowering.
    fn released_at_last_use(
        &mut self,
        position: &str,
    ) -> Result<Vec<PointerValue<'ctx>>, LoweringError> {
        let ir = self.ir;
        let releases = self
            .last_use_releases
            .get_or_insert_with(|| crate::release_plan::last_use_releases(ir));
        let makers: Vec<&'f str> = releases.at(position).to_vec();
        self.slots_of(
            &makers,
            position,
            "a built value the plan releases at its last use has no handle slot",
        )
    }

    /// The slots of the temporaries of the module body whose statement ends
    /// with the instruction at `position` (AZ-0184): the plan names the makers
    /// their statement reads no more; they are released right after the
    /// instruction, and a name without a slot is a fault of the lowering.
    fn released_temporaries(
        &mut self,
        position: &str,
    ) -> Result<Vec<PointerValue<'ctx>>, LoweringError> {
        let ir = self.ir;
        let temporaries = self
            .temporary_releases
            .get_or_insert_with(|| crate::release_plan::temporary_releases(ir));
        let makers: Vec<&'f str> = temporaries.at(position).to_vec();
        self.slots_of(
            &makers,
            position,
            "a temporary the plan releases at the end of its statement has no handle slot",
        )
    }

    /// The slots of the temporaries of the module body released at the end of
    /// their statement (AZ-0184): a return leaves them alone, since their
    /// slot holds no handle there. The error return releases every slot.
    fn emptied_slots(&mut self) -> Result<Vec<PointerValue<'ctx>>, LoweringError> {
        let ir = self.ir;
        let temporaries = self
            .temporary_releases
            .get_or_insert_with(|| crate::release_plan::temporary_releases(ir));
        let makers: Vec<&'f str> = temporaries.makers().to_vec();
        let position = format!("@{}", ir.name.as_str());
        self.slots_of(
            &makers,
            &position,
            "a temporary the plan names has no handle slot",
        )
    }

    /// The slots of `makers`; a name without a slot is a fault of the
    /// lowering, `fault` saying which: the plan and the lowering differ.
    fn slots_of(
        &self,
        makers: &[&'f str],
        position: &str,
        fault: &str,
    ) -> Result<Vec<PointerValue<'ctx>>, LoweringError> {
        let mut slots = Vec::new();
        for maker in makers {
            slots.push(self.handle_of.get(*maker).copied().ok_or_else(|| {
                self.internal(
                    position,
                    format!("{fault}: the plan and the lowering differ"),
                )
            })?);
        }
        Ok(slots)
    }

    /// R19 on each slot of `makers`, then the store of the handle that names
    /// no slot into it (AZ-0177): a release followed by its store, so that
    /// no exit releases the same handle again. The binding roots the value
    /// from the service on; the slot is released once, where the store runs
    /// once, and the path of a box that carries no handle never reaches it.
    /// A temporary of the module body ([`Self::released_temporaries`]) is
    /// released the same way at the end of its statement, which nothing of
    /// it reads again (AZ-0184).
    fn release_makers(
        &mut self,
        makers: &[PointerValue<'ctx>],
        position: &str,
    ) -> Result<(), LoweringError> {
        let none = self.abi.i64.const_int(abi::NO_HANDLE, false);
        for slot in makers {
            self.release_handle(*slot, position)?;
            self.builder
                .build_store(*slot, none)
                .map_err(|error| self.llvm(position, error))?;
        }
        Ok(())
    }

    /// `list.new`: the element boxes into an array of the entry block, then
    /// R23 with the count and the address of the array; the status is tested
    /// before the result is read; the handle of the box `AZVK_LIST` goes to
    /// the slot of the frame that every exit releases through R19 (rule M5).
    /// `tuple.new` takes the same path through R45 (AZ-0159), `service`.
    fn list_new(
        &mut self,
        defined: Option<&'f ValueId>,
        elements: &[ValueId],
        service: FunctionValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let elements_ty = self.abi.value.array_type(elements.len() as u32);
        let mut array = elements_ty.const_zero();
        for (index, element) in elements.iter().enumerate() {
            let boxed = self.boxed_operand(element, position)?;
            array = match self
                .builder
                .build_insert_value(array, boxed, index as u32, "")
                .map_err(|error| self.llvm(position, error))?
            {
                AggregateValueEnum::ArrayValue(array) => array,
                _ => unreachable!("an insertvalue on an array gives an array"),
            };
        }
        let slots = self.entry_alloca(elements_ty, "list.elements.")?;
        self.builder
            .build_store(slots, array)
            .map_err(|error| self.llvm(position, error))?;
        let out = self.entry_alloca(self.abi.value, "list.out.")?;
        let call = self
            .builder
            .build_call(
                service,
                &[
                    self.ctx().into(),
                    self.abi.i64.const_int(elements.len() as u64, false).into(),
                    slots.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R23 returns the error 13 over the limit of the language, the error
        // 15 on an exhausted heap, the error 7 for an element it cannot
        // store and the error 14 on a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `list.len`: R24 with the list box in a slot; the status, then the
    /// length.
    fn list_len(
        &mut self,
        list: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let slot = self.box_slot(self.boxed_operand(list, position)?, "list.a.", position)?;
        let out = self.entry_alloca(self.abi.i64, "list.len.")?;
        let call = self
            .builder
            .build_call(
                self.abi.list_len,
                &[self.ctx().into(), slot.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let length = self
            .builder
            .build_load(self.abi.i64, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(length))
    }

    /// `str.len` (AZ-0164): R54 with the string box in a slot; the status,
    /// then the payload of the int box of the count of scalar values.
    fn str_len(
        &mut self,
        string: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let boxed = self.string_box(string, position)?;
        let slot = self.box_slot(boxed, "str.a.", position)?;
        let out = self.entry_alloca(self.abi.value, "str.len.")?;
        let call = self
            .builder
            .build_call(
                self.abi.str_len,
                &[self.ctx().into(), slot.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R54 returns the error 8 for a box that is no string, the text of
        // `len` of another kind, and the error 14 on a target without a heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let count = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(count))
    }

    /// `str.find` (AZ-0171): R62 with the string box and the part box in
    /// slots; the status, then the `int64_t` of the index in scalar values.
    fn str_find(
        &mut self,
        string: &ValueId,
        needle: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let string = self.string_box(string, position)?;
        let string = self.box_slot(string, "str.a.", position)?;
        let needle = self.string_box(needle, position)?;
        let needle = self.box_slot(needle, "str.b.", position)?;
        let out = self.entry_alloca(self.abi.i64, "str.find.")?;
        let call = self
            .builder
            .build_call(
                self.abi.str_find,
                &[self.ctx().into(), string.into(), needle.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R62 returns the error 8 for a box that is no string and the
        // error 7 for a handle it cannot read; it allocates nothing.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let found = self
            .builder
            .build_load(self.abi.i64, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(found))
    }

    /// `str.ord` (AZ-0325): R63 with the string box in a slot; the status,
    /// then the `int64_t` of the code point of the first scalar value.
    fn str_ord(
        &mut self,
        string: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let string = self.string_box(string, position)?;
        let string = self.box_slot(string, "str.a.", position)?;
        let out = self.entry_alloca(self.abi.i64, "str.ord.")?;
        let call = self
            .builder
            .build_call(
                self.abi.str_ord,
                &[self.ctx().into(), string.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R63 returns the error 17 for an empty string and the error 8 for a
        // box that is no string; it allocates nothing.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let code = self
            .builder
            .build_load(self.abi.i64, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(code))
    }

    /// `str.split` (AZ-0171): R61 with the string box and the separator box
    /// in slots; the status is tested before the box is read, and the handle
    /// of the new list goes to the slot of the result, as `list.new` stores
    /// the handle of the list it builds.
    fn split_service(
        &mut self,
        defined: Option<&'f ValueId>,
        string: &ValueId,
        separator: &ValueId,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let string = self.string_box(string, position)?;
        let string = self.box_slot(string, "str.a.", position)?;
        let separator = self.string_box(separator, position)?;
        let separator = self.box_slot(separator, "str.b.", position)?;
        let out = self.entry_alloca(self.abi.value, "str.split.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.str_split,
                &[
                    self.ctx().into(),
                    string.into(),
                    separator.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R61 returns the error 8 for a box that is no string, the error 13
        // over the limit of a list, the error 15 on an exhausted heap and
        // the error 14 on a target without a heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let name = defined.map_or("split", ValueId::as_str);
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let handle_slot = self.handle_slot(defined, position)?;
        self.release_before_store(defined, handle_slot, position)?;
        self.builder
            .build_store(handle_slot, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Box(boxed))
    }

    /// R52, R53 or R55 on the string box `string` with the `int` operands
    /// `rest` (R16 first for a box): the string box goes to a slot of the
    /// entry block, the status is tested before the box is read, and the
    /// handle of the new managed string goes to the slot of the result, as
    /// the concatenation stores the handle of the string it builds.
    fn string_service(
        &mut self,
        defined: Option<&'f ValueId>,
        service: FunctionValue<'ctx>,
        string: &ValueId,
        rest: &[ValueId],
        tag: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let boxed = self.string_box(string, position)?;
        let slot = self.box_slot(boxed, "str.a.", position)?;
        let mut operands: Vec<IntValue<'ctx>> = Vec::with_capacity(rest.len());
        for operand in rest {
            operands.push(self.list_index(operand, position)?);
        }
        let out = self.entry_alloca(self.abi.value, tag)?;
        let mut arguments: Vec<inkwell::values::BasicMetadataValueEnum<'ctx>> =
            vec![self.ctx().into(), slot.into()];
        arguments.extend(
            operands
                .into_iter()
                .map(|value: IntValue<'ctx>| inkwell::values::BasicMetadataValueEnum::from(value)),
        );
        arguments.push(out.into());
        let call = self
            .builder
            .build_call(service, &arguments, "")
            .map_err(|error| self.llvm(position, error))?;
        // R52 returns the error 17 for an index out of range; the three
        // return the error 8 for a box that is no string, the errors 13 and
        // 15 of a string and the error 14 on a target without a heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, tag)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `list.get`: the index (R16 first for a box), R25 with the list box in
    /// a slot, the status, then the box read. Its handle goes to the slot of
    /// the frame only when the element carries one, the kind byte being 6,
    /// 7 or 17 (decision (187)): an immediate element registers no root, and
    /// the slot keeps the handle that names no slot, which R19 accepts.
    fn list_get(
        &mut self,
        defined: Option<&'f ValueId>,
        list: &ValueId,
        index: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let index = self.list_index(index, position)?;
        let slot = self.box_slot(self.boxed_operand(list, position)?, "list.a.", position)?;
        let out = self.entry_alloca(self.abi.value, "list.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.list_get,
                &[self.ctx().into(), slot.into(), index.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R25 returns the error 17 for an index out of range, with the text
        // of the retired interpreter, and the error 7 for a box that is no
        // live list.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `dict.new`: the key boxes and the value boxes into two arrays of the
    /// entry block (the verifier holds the two lists the same length, V13),
    /// then R28 with the count and their addresses; the status is tested
    /// before the result is read; the handle of the box `AZVK_DICT` goes to
    /// the slot of the frame that every exit releases through R19.
    fn dict_new(
        &mut self,
        defined: Option<&'f ValueId>,
        keys: &[ValueId],
        values: &[ValueId],
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        if keys.len() != values.len() {
            return Err(self.internal(
                position,
                format!(
                    "dict.new takes {} keys and {} values: the verifier admits equal lists",
                    keys.len(),
                    values.len()
                ),
            ));
        }
        let array_ty = self.abi.value.array_type(keys.len() as u32);
        let mut key_array = array_ty.const_zero();
        let mut value_array = array_ty.const_zero();
        let insert = |array: ArrayValue<'ctx>,
                      operand: &ValueId,
                      index: u32|
         -> Result<ArrayValue<'ctx>, LoweringError> {
            let boxed = self.boxed_operand(operand, position)?;
            match self
                .builder
                .build_insert_value(array, boxed, index, "")
                .map_err(|error| self.llvm(position, error))?
            {
                AggregateValueEnum::ArrayValue(array) => Ok(array),
                _ => unreachable!("an insertvalue on an array gives an array"),
            }
        };
        for (index, (key, value)) in keys.iter().zip(values).enumerate() {
            key_array = insert(key_array, key, index as u32)?;
            value_array = insert(value_array, value, index as u32)?;
        }
        let key_slots = self.entry_alloca(array_ty, "dict.keys.")?;
        let value_slots = self.entry_alloca(array_ty, "dict.values.")?;
        self.builder
            .build_store(key_slots, key_array)
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_store(value_slots, value_array)
            .map_err(|error| self.llvm(position, error))?;
        let out = self.entry_alloca(self.abi.value, "dict.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_new,
                &[
                    self.ctx().into(),
                    self.abi.i64.const_int(keys.len() as u64, false).into(),
                    key_slots.into(),
                    value_slots.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R28 returns the error 8 for an unhashable key, the error 13 over
        // the limit of the language, the error 15 on an exhausted heap, the
        // error 7 for a box it cannot store and the error 14 on a target
        // without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `dict.len`: R29 with the dict box in a slot; the status, then the
    /// length.
    fn dict_len(
        &mut self,
        dict: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let slot = self.box_slot(self.boxed_operand(dict, position)?, "dict.a.", position)?;
        let out = self.entry_alloca(self.abi.i64, "dict.len.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_len,
                &[self.ctx().into(), slot.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let length = self
            .builder
            .build_load(self.abi.i64, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(Val::Int(length))
    }

    /// `dict.get`: R30 with the dict box and the key box in slots, the
    /// status, then the value read. Its handle goes to the slot of the frame
    /// only when the value carries one, as for a read element (decision
    /// (187)).
    fn dict_get(
        &mut self,
        defined: Option<&'f ValueId>,
        dict: &ValueId,
        key: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let slot = self.box_slot(self.boxed_operand(dict, position)?, "dict.a.", position)?;
        let key = self.box_slot(self.boxed_operand(key, position)?, "dict.k.", position)?;
        let out = self.entry_alloca(self.abi.value, "dict.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_get,
                &[self.ctx().into(), slot.into(), key.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R30 returns the error 18 for an absent key, with the text of the
        // retired interpreter, and the error 8 for an unhashable key.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `dict.set`: R31 with the dict box, the key box and the value box in
    /// slots; the status. The growth the service may run allocates on the
    /// managed heap.
    fn dict_set(
        &mut self,
        dict: &ValueId,
        key: &ValueId,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let slot = self.box_slot(self.boxed_operand(dict, position)?, "dict.a.", position)?;
        let key = self.box_slot(self.boxed_operand(key, position)?, "dict.k.", position)?;
        let value = self.box_slot(self.boxed_operand(value, position)?, "dict.v.", position)?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_set,
                &[self.ctx().into(), slot.into(), key.into(), value.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R31 returns the error 8 for an unhashable key, the error 13 at the
        // limit of the language and the error 15 when the heap cannot hold
        // the growth, with the dict unchanged.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// `dict.has`: R32 with the dict box and the key box in slots; the
    /// status, then the byte read as a `bool`.
    fn dict_has(
        &mut self,
        dict: &ValueId,
        key: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let slot = self.box_slot(self.boxed_operand(dict, position)?, "dict.a.", position)?;
        let key = self.box_slot(self.boxed_operand(key, position)?, "dict.k.", position)?;
        let out = self.entry_alloca(self.abi.i8, "dict.has.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_has,
                &[self.ctx().into(), slot.into(), key.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R32 returns the error 8 for an unhashable key; an absent key is
        // the byte 0, not an error.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let byte = self
            .builder
            .build_load(self.abi.i8, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let has = self
            .builder
            .build_int_compare(IntPredicate::NE, byte, self.abi.i8.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Bool(has))
    }

    /// A comparison of two boxes, `dyn.binop` with a comparison code
    /// (AZ-0099, slice 4e): the two boxes in slots, one call of the service
    /// the code names, the status tested, the byte read as a `bool`. `In`
    /// and `NotIn` call R36 when the plan proves the second operand a string
    /// box and R33 otherwise, with the collection first and the element
    /// second, as the services take them; `Is` and `IsNot` call R34, `Eq`
    /// and `Ne` R35. A `not in`, an `is not` and a `!=` are the negation of
    /// the byte, by one `xor`: the services answer the positive form alone.
    fn box_comparison(
        &mut self,
        op: OperatorCode,
        lhs: &ValueId,
        rhs: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        // A membership whose right operand the plan proves no string goes to
        // R12 (AZ-0354), which reads a list, a tuple or a dict through the
        // service of its membership and decides by the kind at run time.
        if matches!(op, OperatorCode::In | OperatorCode::NotIn)
            && !self.plan.strings.contains(rhs.as_str())
        {
            return self.membership_through_r12(op, lhs, rhs, name, position);
        }
        let (service, negated, (first, second)) = match op {
            OperatorCode::In | OperatorCode::NotIn => {
                (self.abi.str_contains, op == OperatorCode::NotIn, (rhs, lhs))
            }
            OperatorCode::Is | OperatorCode::IsNot => {
                (self.abi.is_same, op == OperatorCode::IsNot, (lhs, rhs))
            }
            // The verifier's row gives these codes the result `bool`, and
            // the four orders were refused by the caller.
            OperatorCode::Eq | OperatorCode::Ne => {
                (self.abi.value_eq, op == OperatorCode::Ne, (lhs, rhs))
            }
            _ => {
                return Err(self.internal(
                    position,
                    format!("`dyn.binop {op}` reaches the comparison of two boxes"),
                ));
            }
        };
        let first = self.box_slot(self.boxed_operand(first, position)?, "cmp.a.", position)?;
        let second = self.box_slot(self.boxed_operand(second, position)?, "cmp.b.", position)?;
        let out = self.entry_alloca(self.abi.i8, "cmp.")?;
        let call = self
            .builder
            .build_call(
                service,
                &[self.ctx().into(), first.into(), second.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // The services return the error 8 for a box of another kind than
        // the one they read (a string for R36, a list for R33), the error 7
        // for an invalid box and, for R35, the error 9 when a comparison is
        // nested deeper than the limit of the heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let byte = self
            .builder
            .build_load(self.abi.i8, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let answer = self
            .builder
            .build_int_compare(IntPredicate::NE, byte, self.abi.i8.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        if !negated {
            return Ok(Val::Bool(answer));
        }
        let negated = self
            .builder
            .build_xor(answer, self.abi.i1.const_int(1, false), name)
            .map_err(|error| self.llvm(position, error))?;
        Ok(Val::Bool(negated))
    }

    /// The handle a box carries, or the handle that names no slot: the
    /// payload of a box of kind `AZVK_LIST`, `AZVK_DICT`, `AZVK_STR`,
    /// `AZVK_TUPLE`, `AZVK_CLASS` or `AZVK_INSTANCE` (3.3), or of a function
    /// box flagged as a closure. A box of another kind carries none.
    fn carried_handle(
        &self,
        boxed: StructValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let meta = self
            .builder
            .build_extract_value(boxed, 0, "")
            .map_err(build)?
            .into_int_value();
        let kind = self
            .builder
            .build_and(meta, self.abi.i64.const_int(0xff, false), "")
            .map_err(build)?;
        let is = |expected: Kind| -> Result<IntValue<'ctx>, LoweringError> {
            self.builder
                .build_int_compare(
                    IntPredicate::EQ,
                    kind,
                    self.abi.i64.const_int(abi::kind_code(expected), false),
                    "",
                )
                .map_err(|error| self.llvm(position, error))
        };
        let carries = self
            .builder
            .build_or(is(Kind::List)?, is(Kind::Dict)?, "")
            .map_err(build)?;
        let carries = self
            .builder
            .build_or(carries, is(Kind::Str)?, "")
            .map_err(build)?;
        // A tuple box carries the handle of its container (AZ-0159), and a
        // class box or an instance box the handle of its object (AZ-0158).
        let carries = self
            .builder
            .build_or(carries, is(Kind::Tuple)?, "")
            .map_err(build)?;
        let carries = self
            .builder
            .build_or(carries, is(Kind::Class)?, "")
            .map_err(build)?;
        let carries = self
            .builder
            .build_or(carries, is(Kind::Instance)?, "")
            .map_err(build)?;
        // A function box flagged as a closure carries the handle of its
        // environment (AZ-0066, slice 2): bit 8 of `meta`.
        let flagged = self
            .builder
            .build_and(
                meta,
                self.abi.i64.const_int(FUNCTION_CLOSURE_FLAG, false),
                "",
            )
            .map_err(build)?;
        let flagged = self
            .builder
            .build_int_compare(IntPredicate::NE, flagged, self.abi.i64.const_zero(), "")
            .map_err(build)?;
        let closure = self
            .builder
            .build_and(is(Kind::Function)?, flagged, "")
            .map_err(build)?;
        let carries = self.builder.build_or(carries, closure, "").map_err(build)?;
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(build)?
            .into_int_value();
        Ok(self
            .builder
            .build_select(
                carries,
                payload,
                self.abi.i64.const_int(abi::NO_HANDLE, false),
                "",
            )
            .map_err(build)?
            .into_int_value())
    }

    /// D-C10: the caller stores the handle the returned box carries in the
    /// slot of the call, unless the caller already holds that handle: in a
    /// slot of its frame, or in a parameter of type `dynamic` it received
    /// (a parameter annotated `list` is in no slot: its box is bound as a
    /// parameter, and its release stays with its owner). Such a handle is a
    /// list the caller owns or received and got back, directly or through
    /// another callee. The comparison is emitted inline, once per slot of
    /// the caller and once per parameter that may carry a handle. A `call`
    /// and a `dyn.call` both take the handle over through this function
    /// (C-1 of the review VERIFY-70): a `dyn.call` stored the handle without
    /// the mask below, so a global handle reached the exit and R19 refused
    /// it, and a handle of a slot of the caller was stored a second time.
    fn take_returned_handle(
        &mut self,
        defined: Option<&'f ValueId>,
        boxed: StructValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let mut handle = self.carried_handle(boxed, position)?;
        // A global handle belongs to a module-level binding (AZ-0149): no
        // slot of a frame holds it and R19 refuses it, so a returned box that
        // carries one leaves nothing for the caller to take over.
        let bits = self
            .builder
            .build_right_shift(handle, self.abi.i64.const_int(32, false), false, "")
            .map_err(|error| self.llvm(position, error))?;
        let of_a_thread = self
            .builder
            .build_int_compare(IntPredicate::NE, bits, self.abi.i64.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        handle = self
            .builder
            .build_select(
                of_a_thread,
                handle,
                self.abi.i64.const_int(abi::NO_HANDLE, false),
                "",
            )
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let own = self.handle_slot(defined, position)?;
        let mut held: Vec<IntValue<'ctx>> = Vec::new();
        for slot in &self.handle_slots {
            if *slot == own {
                continue;
            }
            held.push(
                self.builder
                    .build_load(self.abi.i64, *slot, "")
                    .map_err(build)?
                    .into_int_value(),
            );
        }
        // The boxes the function received (AZ-0099 for a list, AZ-0140 for a
        // built string): the handle each box parameter carries, `NO_HANDLE`
        // for a box of another kind or a static string.
        let received: Vec<StructValue<'ctx>> = self
            .ir
            .params
            .iter()
            .filter(|param| {
                matches!(
                    param.ty,
                    Type::Dynamic | Type::Union(_) | Type::Str | Type::Function
                )
            })
            .filter_map(|param| match self.values.get(param.name.as_str()) {
                Some(Val::Box(value)) => Some(*value),
                _ => None,
            })
            .collect();
        for value in received {
            held.push(self.carried_handle(value, position)?);
        }
        for held in held {
            let same = self
                .builder
                .build_int_compare(IntPredicate::EQ, handle, held, "")
                .map_err(build)?;
            handle = self
                .builder
                .build_select(
                    same,
                    self.abi.i64.const_int(abi::NO_HANDLE, false),
                    handle,
                    "",
                )
                .map_err(build)?
                .into_int_value();
        }
        // The handle the slot holds from the previous execution of the call,
        // released before the store when nothing still holds it (AZ-0154):
        // after the comparisons above, which read the other slots.
        self.release_before_store(defined, own, position)?;
        self.builder
            .build_store(own, handle)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// Whether the box whose `meta` word is `meta` carries a handle of the
    /// heap in its payload (AZ-0149): a list, a dict, a built string, a class
    /// object or an instance (AZ-0158) by its kind, or a function box flagged
    /// as a closure, whose handle names its environment (AZ-0066, slice 2).
    /// The kind decides, never the payload: the payload of a scalar box is its
    /// value, that of a static string an address and that of a lambda that
    /// captures nothing a static descriptor, which name no slot.
    fn box_carries_handle(
        &self,
        meta: IntValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let zero = self.abi.i64.const_zero();
        let kind = self
            .builder
            .build_and(meta, self.abi.i64.const_int(0xff, false), "")
            .map_err(|error| self.llvm(position, error))?;
        let is = |of_kind: Kind| {
            self.builder
                .build_int_compare(
                    IntPredicate::EQ,
                    kind,
                    self.abi.i64.const_int(abi::kind_code(of_kind), false),
                    "",
                )
                .map_err(|error| self.llvm(position, error))
        };
        let mut carries = is(Kind::List)?;
        for of_kind in [Kind::Dict, Kind::Str, Kind::Class, Kind::Instance] {
            carries = self
                .builder
                .build_or(carries, is(of_kind)?, "")
                .map_err(|error| self.llvm(position, error))?;
        }
        let function = is(Kind::Function)?;
        let flagged = self
            .builder
            .build_and(
                meta,
                self.abi.i64.const_int(FUNCTION_CLOSURE_FLAG, false),
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let flagged = self
            .builder
            .build_int_compare(IntPredicate::NE, flagged, zero, "")
            .map_err(|error| self.llvm(position, error))?;
        let closure = self
            .builder
            .build_and(function, flagged, "")
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_or(carries, closure, "")
            .map_err(|error| self.llvm(position, error))
    }

    /// The store of a value of a kind that carries no handle into a binding
    /// that owns a slot of the global root table (AZ-0160): the slot is
    /// emptied through `azro_rt_global_store` with the source `NO_HANDLE`, so
    /// the value it held is rooted by it no longer; the slot stays the
    /// binding's. `owned` is the global handle of the binding, which is not
    /// zero on every path here.
    fn empty_module_slot(
        &mut self,
        owned: IntValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let service = self.abi.global_store.ok_or_else(|| {
            self.internal(
                position,
                "a module-level slot without the store service of the global root table",
            )
        })?;
        let no_handle = self.abi.i64.const_int(abi::NO_HANDLE, false);
        let call = self
            .builder
            .build_call(
                service,
                &[self.ctx().into(), owned.into(), no_handle.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// A module-level binding written by the module body (AZ-0149, AZ-0160):
    /// the box of the value goes to the LLVM global of its slot. A value
    /// whose box carries a handle of the thread (a list, a dict, a built
    /// string, a class object or an instance (AZ-0158), or a function box
    /// flagged as a closure, whose handle names its environment) is rooted in
    /// the global root table first: the value is
    /// rooted in the slot of the frame before the call and in the global slot
    /// after it, and the box stored carries the global handle. The frame
    /// releases its own handle at its exit, as it releases every handle it
    /// registered; the binding keeps the value alive, so a function calls the
    /// closure through the binding once that frame is gone. The binding owns
    /// at most one slot of the table, whatever the number of its assignments
    /// (AZ-0160): the word of its global handle is zero until its first store
    /// of a value that carries a handle, which registers a slot as before and
    /// keeps the handle; a later store writes into that slot through
    /// `azro_rt_global_store`, so the slot roots the value it held no longer
    /// and a pause reclaims it, where a registration per store kept one slot
    /// per assignment to the end of the process (F81-3, unbounded from a loop
    /// of the module body). A store of a value that carries no handle (a
    /// scalar, a static string, a function value built by `fn.ref`, which
    /// carries none by construction) into a binding that owns a slot empties
    /// the slot the same way; the slot stays the binding's and the next value
    /// that carries a handle takes it. The kind of every other box decides at
    /// run time.
    ///
    /// The binding roots the value from its service on, so the slot of the
    /// maker of a value built by the module body is released right after the
    /// store on each path that carries a handle (AZ-0177), when nothing reads
    /// that value after the store ([`Self::released_makers`]): a value the
    /// binding drops later is reclaimed from the next pause instead of
    /// staying rooted by the frame to the exit of the module body. The path
    /// of a box that carries no handle reaches no release.
    fn store_module_binding(
        &mut self,
        slot: &str,
        operand: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let (Some(global), Some(owned_slot)) = (
            self.globals.get(slot).copied(),
            self.global_handles.get(slot).copied(),
        ) else {
            return Err(unsupported(
                position,
                format!("store.box ${slot}"),
                MODULE_SLOT_OUTSIDE,
            ));
        };
        if self.ir.name.as_str() != MODULE_BODY {
            return Err(unsupported(
                position,
                format!("store.box ${slot}"),
                MODULE_SLOT_OUTSIDE,
            ));
        }
        let released = self.released_makers(position)?;
        let boxed = self.boxed_operand(operand, position)?;
        let plain_value = self
            .definition(operand.as_str())
            .is_some_and(|instruction| matches!(instruction.op, Op::FnRef { .. }));
        let out = self.entry_alloca(self.abi.value, "global.out.")?;
        // The global handle of the binding: zero while it owns no slot.
        let owned = self
            .builder
            .build_load(self.abi.i64, owned_slot, "global.owned")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let owns = self
            .builder
            .build_int_compare(IntPredicate::NE, owned, self.abi.i64.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        let meta = self
            .builder
            .build_extract_value(boxed, 0, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        let plain = self.context.append_basic_block(self.value, "global.plain");
        let done = self.context.append_basic_block(self.value, "global.done");
        if plain_value {
            // A function value built by `fn.ref` carries no handle by
            // construction: nothing is registered and the kind test is left
            // out; a slot the binding owns is emptied below, as for every
            // box that carries no handle.
            self.builder
                .build_unconditional_branch(plain)
                .map_err(|error| self.llvm(position, error))?;
        } else {
            let carry = self.context.append_basic_block(self.value, "global.carry");
            self.builder
                .build_conditional_branch(self.box_carries_handle(meta, position)?, carry, plain)
                .map_err(|error| self.llvm(position, error))?;
            // The binding owns a slot: the value takes it. It owns none: the
            // first value that carries a handle registers one.
            self.builder.position_at_end(carry);
            let store = self.context.append_basic_block(self.value, "global.store");
            let register = self
                .context
                .append_basic_block(self.value, "global.register");
            self.builder
                .build_conditional_branch(owns, store, register)
                .map_err(|error| self.llvm(position, error))?;
            self.builder.position_at_end(store);
            let service = self.abi.global_store.ok_or_else(|| {
                self.internal(
                    position,
                    "a module-level slot without the store service of the global root table",
                )
            })?;
            let call = self
                .builder
                .build_call(
                    service,
                    &[self.ctx().into(), owned.into(), payload.into()],
                    "",
                )
                .map_err(|error| self.llvm(position, error))?;
            let status = self.status(call, position)?;
            self.branch_on_error(status, position)?;
            self.build_boxed_handle(out, meta, owned, position)?;
            self.release_makers(&released, position)?;
            self.builder
                .build_unconditional_branch(done)
                .map_err(|error| self.llvm(position, error))?;
            self.builder.position_at_end(register);
            let out_handle = self.entry_alloca(self.abi.i64, "global.handle.")?;
            let service = self.abi.global_register.ok_or_else(|| {
                self.internal(
                    position,
                    "a module-level slot without the registration service",
                )
            })?;
            let call = self
                .builder
                .build_call(
                    service,
                    &[self.ctx().into(), payload.into(), out_handle.into()],
                    "",
                )
                .map_err(|error| self.llvm(position, error))?;
            let status = self.status(call, position)?;
            self.branch_on_error(status, position)?;
            let handle = self
                .builder
                .build_load(self.abi.i64, out_handle, "")
                .map_err(|error| self.llvm(position, error))?
                .into_int_value();
            // The binding owns the slot from now on: a later store finds it.
            self.builder
                .build_store(owned_slot, handle)
                .map_err(|error| self.llvm(position, error))?;
            self.build_boxed_handle(out, meta, handle, position)?;
            self.release_makers(&released, position)?;
            self.builder
                .build_unconditional_branch(done)
                .map_err(|error| self.llvm(position, error))?;
        }
        // A box that carries no handle is stored as it is; a slot the binding
        // owns is emptied, since the binding takes a value of a kind that
        // carries none.
        self.builder.position_at_end(plain);
        let empty = self.context.append_basic_block(self.value, "global.empty");
        let store_plain = self.context.append_basic_block(self.value, "global.as.is");
        self.builder
            .build_conditional_branch(owns, empty, store_plain)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(empty);
        self.empty_module_slot(owned, position)?;
        self.builder
            .build_unconditional_branch(store_plain)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(store_plain);
        self.builder
            .build_store(out, boxed)
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(done);
        let stored = self
            .builder
            .build_load(self.abi.value, out, "")
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        self.builder
            .build_store(global, stored)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// The box `out` receives: the two words `meta` and `handle`, a box of
    /// the kind of the value whose payload is the global handle of its slot.
    /// The box is built from two values of the current block: a constant
    /// struct may not hold an instruction (the LLVM verifier refuses it).
    fn build_boxed_handle(
        &mut self,
        out: PointerValue<'ctx>,
        meta: IntValue<'ctx>,
        handle: IntValue<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let zero = self.abi.value.const_zero();
        let registered = self
            .builder
            .build_insert_value(zero, meta, 0, "")
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let registered = self
            .builder
            .build_insert_value(registered, handle, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        self.builder
            .build_store(out, registered)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// A module-level binding read inside a function (AZ-0149): the box of
    /// the LLVM global of its slot. A slot nothing stored yet holds the box
    /// `AZVK_INVALID`: the read raises the undefined-name error through R41,
    /// with the name of the binding, and returns the error, as TYPED_IR 4.3
    /// says. A box that carries a global handle gets no slot of the frame, so
    /// no exit of the function releases it (R19 refuses a global handle): the
    /// binding owns the root.
    fn load_module_binding(
        &mut self,
        slot: &str,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let Some(global) = self.globals.get(slot).copied() else {
            return Err(unsupported(
                position,
                format!("load.global ${slot}"),
                MODULE_SLOT_OUTSIDE,
            ));
        };
        let build = |error: BuilderError| self.llvm(position, error);
        let boxed = self
            .builder
            .build_load(self.abi.value, global, name)
            .map_err(build)?
            .into_struct_value();
        let meta = self
            .builder
            .build_extract_value(boxed, 0, "")
            .map_err(build)?
            .into_int_value();
        let kind = self
            .builder
            .build_and(meta, self.abi.i64.const_int(0xff, false), "")
            .map_err(build)?;
        let undefined = self
            .builder
            .build_int_compare(IntPredicate::EQ, kind, self.abi.i64.const_zero(), "")
            .map_err(build)?;
        let raise = self
            .context
            .append_basic_block(self.value, "global.undefined");
        let read = self.context.append_basic_block(self.value, "global.read");
        self.builder
            .build_conditional_branch(undefined, raise, read)
            .map_err(build)?;
        self.builder.position_at_end(raise);
        // R41 raises the error 10 with the name of the binding (C-2 of the
        // review VERIFY-70): R7 takes a code alone and names no binding, and
        // the program ended with `unknown error code 10` where the retired
        // interpreter printed the name.
        let service = self.abi.undefined_name.ok_or_else(|| {
            self.internal(
                position,
                "a module-level slot without the service that names an unstored binding: the plan \
                 and the lowering differ",
            )
        })?;
        let Val::Str { data, len } = self.string_constant(binding_name(slot)) else {
            unreachable!("the name of a module-level binding has its constant")
        };
        self.builder
            .build_call(service, &[self.ctx().into(), data.into(), len.into()], "")
            .map_err(build)?;
        self.return_error(position)?;
        self.builder.position_at_end(read);
        Ok(Val::Box(boxed))
    }

    /// `list.set`: the index (R16 first for a box), then R26 with the list
    /// box and the value box in slots; the status.
    fn list_set(
        &mut self,
        list: &ValueId,
        index: &ValueId,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let index = self.list_index(index, position)?;
        let slot = self.box_slot(self.boxed_operand(list, position)?, "list.a.", position)?;
        let value = self.box_slot(self.boxed_operand(value, position)?, "list.v.", position)?;
        let call = self
            .builder
            .build_call(
                self.abi.list_set,
                &[self.ctx().into(), slot.into(), index.into(), value.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R26 returns the error 17 for an index out of range, with the list
        // unchanged.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// `list.append`: R27 with the list box and the value box in slots; the
    /// status. The growth the service may run allocates on the managed heap.
    fn list_append(
        &mut self,
        list: &ValueId,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let slot = self.box_slot(self.boxed_operand(list, position)?, "list.a.", position)?;
        let value = self.box_slot(self.boxed_operand(value, position)?, "list.v.", position)?;
        let call = self
            .builder
            .build_call(
                self.abi.list_append,
                &[self.ctx().into(), slot.into(), value.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R27 returns the error 13 at the limit of the language and the
        // error 15 when the heap cannot hold the growth, with the list
        // unchanged.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// The parameter `index` of the dynamic entry, bound from the argument
    /// array `argv` of the call (4.1): a scalar parameter is checked through
    /// R16 with its kind, which records the type error of an argument of
    /// another kind (the `expected int, got float` of the corpus), then read
    /// from the payload of its box; a box parameter (`str`, `dynamic`, a
    /// union or a `function` value) is the argument box as it is. A failed
    /// check enters the `err` block of the function when it has one, and
    /// otherwise makes the error return of the entry there.
    fn dynamic_parameter(
        &mut self,
        index: usize,
        ty: &Type,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        // `argv` is the third parameter of the entry, after `ctx` and `argc`.
        let argv = self
            .value
            .get_nth_param(2)
            .expect("the argv parameter of a dynamic entry")
            .into_pointer_value();
        // SAFETY: `argv` addresses `argc` boxes of a call through a value, and
        // the verifier admitted the call with one argument per parameter; the
        // index is below the count, so the element is within the array.
        let slot = unsafe {
            self.builder.build_gep(
                self.abi.value,
                argv,
                &[self.abi.i64.const_int(index as u64, false)],
                "",
            )
        }
        .map_err(|error| self.llvm(position, error))?;
        let boxed = self
            .builder
            .build_load(self.abi.value, slot, "")
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        match ty {
            Type::Dynamic | Type::Union(_) | Type::Str | Type::Function => Ok(Val::Box(boxed)),
            Type::Int | Type::Float | Type::Bool => self.checked_unbox(boxed, ty, position),
            other => Err(unsupported(
                position,
                format!("a parameter of type {other} of a dynamic entry"),
                "a parameter of `none` or of the explicit memory domain has no form in a dynamic entry: \
                 the translation refuses it first",
            )),
        }
    }

    /// A box bound to a scalar parameter `ty` (`int`, `float` or `bool`):
    /// R16 checks its kind, then the payload is read as that kind (4.1). The
    /// binding of a scalar parameter of a dynamic entry, and of an argument
    /// of a `call` that is a box for a scalar parameter of the callee
    /// (AZ-0066, TYPES-23): the check stands at the call site, so a value of
    /// another kind fails with the recorded type error. A failed check enters
    /// the `err` block of the function when it has one, and otherwise makes
    /// the error return of the entry there.
    fn checked_unbox(
        &mut self,
        boxed: StructValue<'ctx>,
        ty: &Type,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let kind = match ty {
            Type::Int => Kind::Int,
            Type::Float => Kind::Float,
            Type::Bool => Kind::Bool,
            _ => unreachable!("a scalar parameter is `int`, `float` or `bool`"),
        };
        let slot = self.box_slot(boxed, "arg.", position)?;
        let kinds = self.abi.i32.const_int(1 << abi::kind_code(kind), false);
        let call = self
            .builder
            .build_call(
                self.abi.type_check,
                &[self.ctx().into(), slot.into(), kinds.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        let failed = self
            .builder
            .build_int_compare(IntPredicate::NE, status, self.abi.i32.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        let continuation = self
            .context
            .append_basic_block(self.value, &self.fresh_name("arg_ok"));
        match self.err_block {
            Some(err) => {
                self.builder
                    .build_conditional_branch(failed, err, continuation)
                    .map_err(|error| self.llvm(position, error))?;
            }
            None => {
                let fail = self
                    .context
                    .append_basic_block(self.value, &self.fresh_name("arg_fail"));
                self.builder
                    .build_conditional_branch(failed, fail, continuation)
                    .map_err(|error| self.llvm(position, error))?;
                self.builder.position_at_end(fail);
                self.return_error(position)?;
            }
        }
        self.builder.position_at_end(continuation);
        let payload = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        Ok(match kind {
            // The bit pattern of the double, as `box_value` wrote it.
            Kind::Float => Val::Float(
                self.builder
                    .build_bit_cast(payload, self.abi.f64, "")
                    .map_err(|error| self.llvm(position, error))?
                    .into_float_value(),
            ),
            // The payload of a `bool` box is 0 or 1: the `bool` of the body is
            // the comparison of the payload with zero, as a direct function
            // reads its one-byte parameter.
            Kind::Bool => Val::Bool(
                self.builder
                    .build_int_compare(IntPredicate::NE, payload, self.abi.i64.const_zero(), "")
                    .map_err(|error| self.llvm(position, error))?,
            ),
            _ => Val::Int(payload),
        })
    }

    /// The result of the dynamic entry (4.1): a box, whatever the result of
    /// the function is; a function that returns nothing gives the null box
    /// at its `ret`.
    fn dynamic_result(
        &mut self,
        value: Val<'ctx>,
        position: &str,
    ) -> Result<BasicValueEnum<'ctx>, LoweringError> {
        match value {
            Val::Box(boxed) => Ok(BasicValueEnum::StructValue(boxed)),
            other => Ok(BasicValueEnum::StructValue(
                self.box_value(other, position)?,
            )),
        }
    }

    /// `fn.ref @g`: the box `AZVK_FUNCTION` whose payload is the address of
    /// the descriptor of `@g` (4.4), a constant of the module.
    fn fn_ref(&mut self, callee: &FnName, position: &str) -> Result<Val<'ctx>, LoweringError> {
        let descriptor = self
            .descriptors
            .get(callee.as_str())
            .copied()
            .ok_or_else(|| {
                self.internal(
                    position,
                    format!(
                        "fn.ref names {callee}, which has no descriptor: the verifier admitted a \
                     function the lowering did not describe"
                    ),
                )
            })?;
        let build = |error: BuilderError| self.llvm(position, error);
        let address = self
            .builder
            .build_ptr_to_int(descriptor, self.abi.i64, "")
            .map_err(build)?;
        let zero = self.abi.value.const_zero();
        let with_kind = self
            .builder
            .build_insert_value(
                zero,
                self.abi
                    .i64
                    .const_int(abi::kind_code(Kind::Function), false),
                0,
                "",
            )
            .map_err(build)?;
        let boxed = self
            .builder
            .build_insert_value(with_kind, address, 1, "")
            .map_err(build)?;
        Ok(Val::Box(match boxed {
            AggregateValueEnum::StructValue(struct_) => struct_,
            _ => unreachable!("an insertvalue on a struct gives a struct"),
        }))
    }

    /// `list.map` and `list.filter`: R38 with the list box and the callback
    /// box in slots and the flag of a filter; the status is tested before
    /// the result is read; the handle of the new list goes to the slot of the
    /// frame that every exit releases through R19 (the rule of the handle).
    fn list_transform(
        &mut self,
        defined: Option<&'f ValueId>,
        list: &ValueId,
        callback: &ValueId,
        filter: bool,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let list = self.box_slot(self.boxed_operand(list, position)?, "list.a.", position)?;
        let callback = self.box_slot(
            self.boxed_operand(callback, position)?,
            "list.callback.",
            position,
        )?;
        let out = self.entry_alloca(self.abi.value, "list.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.list_map,
                &[
                    self.ctx().into(),
                    list.into(),
                    callback.into(),
                    self.abi.i8.const_int(u64::from(filter), false).into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R38 returns the error 11 for a callback that is not callable, the
        // error 8 for a box that is no list, the code of an error of a call
        // of the callback, the error 13 over the limit of the language, the
        // error 15 on an exhausted heap and the error 14 on a target without
        // a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `dyn.call`: the callee box and the argument boxes in slots of the
    /// entry block, then R13, whose status is tested before the result is
    /// read; the handle the result box carries goes to the slot of the call
    /// through [`Self::take_returned_handle`], as after a `call` (C-1 of the
    /// review VERIFY-70): a global handle leaves nothing to take over and a
    /// handle a slot of the caller already holds is not stored twice. The
    /// slot is released on every exit through R19 (the rule of the handle),
    /// except the exit that returns the box with its handle to the caller
    /// (D-C10).
    fn dyn_call(
        &mut self,
        defined: Option<&'f ValueId>,
        callee: &ValueId,
        args: &[ValueId],
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let callee = self.box_slot(
            self.boxed_operand(callee, position)?,
            "call.callee.",
            position,
        )?;
        let args_ty = self.abi.value.array_type(args.len() as u32);
        let mut array = args_ty.const_zero();
        for (index, arg) in args.iter().enumerate() {
            let boxed = self.boxed_operand(arg, position)?;
            array = match self
                .builder
                .build_insert_value(array, boxed, index as u32, "")
                .map_err(|error| self.llvm(position, error))?
            {
                AggregateValueEnum::ArrayValue(array) => array,
                _ => unreachable!("an insertvalue on an array gives an array"),
            };
        }
        let argv = if args.is_empty() {
            self.abi.ptr.const_null()
        } else {
            let argv = self.entry_alloca(args_ty, "call.args.")?;
            self.builder
                .build_store(argv, array)
                .map_err(|error| self.llvm(position, error))?;
            argv
        };
        let out = self.entry_alloca(self.abi.value, "call.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dy_call,
                &[
                    self.ctx().into(),
                    callee.into(),
                    self.abi.i64.const_int(args.len() as u64, false).into(),
                    argv.into(),
                    self.abi.i64.const_zero().into(),
                    self.abi.ptr.const_null().into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R13 returns the error 11 for a callee that is not callable, the
        // error 12 for a wrong number of arguments, the error 5 over the
        // depth limit, and the code of an error the callee raised.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        self.take_returned_handle(defined, boxed, position)?;
        Ok(Val::Box(boxed))
    }

    /// `fn.closure @f, [%a, ...]`: the captured boxes in an array of the
    /// entry block, then R39 with the address of the descriptor of `@f`, the
    /// count and the address of the array; the status is tested before the
    /// result is read; the handle of the environment goes to the slot of the
    /// frame that every exit releases through R19 (the rule of the handle),
    /// except the exit that returns the function value with its handle to
    /// the caller (D-C10).
    fn fn_closure(
        &mut self,
        defined: Option<&'f ValueId>,
        callee: &FnName,
        captured: &[ValueId],
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let descriptor = self
            .descriptors
            .get(callee.as_str())
            .copied()
            .ok_or_else(|| {
                self.internal(
                    position,
                    format!(
                        "fn.closure names {callee}, which has no descriptor: the verifier admitted a \
                         function the lowering did not describe"
                    ),
                )
            })?;
        // R39 takes the address of the descriptor as a pointer, as the
        // runtime reads it (`const azro_fn_desc_t*`).
        let values_ty = self.abi.value.array_type(captured.len() as u32);
        let mut array = values_ty.const_zero();
        for (index, value) in captured.iter().enumerate() {
            let boxed = self.boxed_operand(value, position)?;
            array = match self
                .builder
                .build_insert_value(array, boxed, index as u32, "")
                .map_err(|error| self.llvm(position, error))?
            {
                AggregateValueEnum::ArrayValue(array) => array,
                _ => unreachable!("an insertvalue on an array gives an array"),
            };
        }
        let values = if captured.is_empty() {
            self.abi.ptr.const_null()
        } else {
            let values = self.entry_alloca(values_ty, "closure.values.")?;
            self.builder
                .build_store(values, array)
                .map_err(|error| self.llvm(position, error))?;
            values
        };
        let out = self.entry_alloca(self.abi.value, "closure.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.closure_new,
                &[
                    self.ctx().into(),
                    descriptor.into(),
                    self.abi.i64.const_int(captured.len() as u64, false).into(),
                    values.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R39 returns the error 7 for a box that is no element, the error 13
        // over the limit of the heap, the error 15 on an exhausted heap and
        // the error 14 on a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `closure.get %c, i`: the closure box in a slot of the entry block,
    /// then R40 with the index; the status is tested before the result is
    /// read; the handle a value that carries a reference brings back goes to
    /// the slot of the read, which every exit releases through R19 (the rule
    /// of the handle).
    fn closure_get(
        &mut self,
        defined: Option<&'f ValueId>,
        env: &ValueId,
        index: u32,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let closure =
            self.box_slot(self.boxed_operand(env, position)?, "closure.env.", position)?;
        let out = self.entry_alloca(self.abi.value, "closure.read.")?;
        let call = self
            .builder
            .build_call(
                self.abi.closure_get,
                &[
                    self.ctx().into(),
                    closure.into(),
                    self.abi.i64.const_int(u64::from(index), false).into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R40 returns the error 7 for a box that is no closure or an index
        // out of range, and the error 14 on a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `class.new @K, [%b]` (AZ-0158): R46 with the address of the static
    /// class descriptor of `@K` and, when the form names a base, the base box
    /// in a slot of the entry block (a null pointer otherwise); the status is
    /// tested before the result is read; the handle of the class object goes
    /// to the slot of the frame that every exit releases through R19 (the
    /// rule of the handle), unless a module-level binding registers it.
    fn class_new(
        &mut self,
        defined: Option<&'f ValueId>,
        class: &ClassName,
        base: Option<&ValueId>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let descriptor = self
            .class_descriptors
            .get(class.as_str())
            .copied()
            .ok_or_else(|| {
                self.internal(
                    position,
                    format!(
                        "class.new names {class}, which has no class descriptor: the verifier admitted \
                         a class the lowering did not describe"
                    ),
                )
            })?;
        let base = match base {
            Some(base) => {
                self.box_slot(self.boxed_operand(base, position)?, "class.base.", position)?
            }
            None => self.abi.ptr.const_null(),
        };
        let out = self.entry_alloca(self.abi.value, "class.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.class_new,
                &[
                    self.ctx().into(),
                    descriptor.into(),
                    base.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R46 returns the error 7 for a base that is no class box, the error
        // 15 on an exhausted heap and the error 14 on a target without a
        // managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// The argument boxes of a form in an array of the entry block: the
    /// address of the array, or a null pointer when there is no argument.
    fn argument_array(
        &mut self,
        args: &[ValueId],
        prefix: &str,
        position: &str,
    ) -> Result<PointerValue<'ctx>, LoweringError> {
        let args_ty = self.abi.value.array_type(args.len() as u32);
        let mut array = args_ty.const_zero();
        for (index, arg) in args.iter().enumerate() {
            let boxed = self.boxed_operand(arg, position)?;
            array = match self
                .builder
                .build_insert_value(array, boxed, index as u32, "")
                .map_err(|error| self.llvm(position, error))?
            {
                AggregateValueEnum::ArrayValue(array) => array,
                _ => unreachable!("an insertvalue on an array gives an array"),
            };
        }
        if args.is_empty() {
            return Ok(self.abi.ptr.const_null());
        }
        let argv = self.entry_alloca(args_ty, prefix)?;
        self.builder
            .build_store(argv, array)
            .map_err(|error| self.llvm(position, error))?;
        Ok(argv)
    }

    /// The address and the byte length of the private constant of `name`,
    /// an attribute or a method name the services R48 to R50 receive.
    fn name_bytes(
        &self,
        name: &str,
        position: &str,
    ) -> Result<(PointerValue<'ctx>, IntValue<'ctx>), LoweringError> {
        let pointer = self.strings.get(name).copied().ok_or_else(|| {
            self.internal(
                position,
                format!("the name {name:?} has no constant: the lowering did not collect it"),
            )
        })?;
        Ok((pointer, self.abi.i64.const_int(name.len() as u64, false)))
    }

    /// `instance.new %c, [%a, ...]`: R47 with the class box and the argument
    /// boxes in slots of the entry block; the status is tested before the
    /// result is read; the handle of the instance goes to the slot of the
    /// frame that every exit releases through R19 (the rule of the handle).
    fn instance_new(
        &mut self,
        defined: Option<&'f ValueId>,
        class: &ValueId,
        args: &[ValueId],
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let class = self.box_slot(
            self.boxed_operand(class, position)?,
            "instance.class.",
            position,
        )?;
        let argv = self.argument_array(args, "instance.args.", position)?;
        let out = self.entry_alloca(self.abi.value, "instance.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.instance_new,
                &[
                    self.ctx().into(),
                    class.into(),
                    self.abi.i64.const_int(args.len() as u64, false).into(),
                    argv.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R47 returns the error 11 for a box that is no class, the error 12
        // for a wrong number of arguments, the code of an error of the
        // constructor, the error 15 on an exhausted heap and the error 14 on
        // a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(|error| self.llvm(position, error))?
            .into_int_value();
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `instance.get %p, "f"`: R48 with the instance box in a slot of the
    /// entry block and the address and the length of the name; the status is
    /// tested before the result is read; the handle a value that carries a
    /// reference brings back goes to the slot of the read, which every exit
    /// releases through R19 (the rule of the handle).
    ///
    /// An object of a kind the IR does not state (AZ-0158; the pattern of a
    /// subscript, AZ-0099, TYPES-19): the lowering dispatches on the kind
    /// byte of the box. A dict is read by its key through R30, as `d.f` is on
    /// a dict the translation knows; every other kind takes R48, which raises
    /// the error 19 with the name of the kind.
    fn instance_get(
        &mut self,
        defined: Option<&'f ValueId>,
        instance: &ValueId,
        attribute: &str,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        if self.stated_kind(instance).is_none() {
            let boxed = self.boxed_operand(instance, position)?;
            let merge = self.entry_alloca(self.abi.value, "attr.out.")?;
            let dict_block = self.block("attr.dict");
            let instance_block = self.block("attr.instance");
            let join = self.block("attr.join");
            self.builder
                .build_conditional_branch(
                    self.kind_is(boxed, Kind::Dict, position)?,
                    dict_block,
                    instance_block,
                )
                .map_err(|error| self.llvm(position, error))?;
            // The dict branch: the name as the key.
            self.builder.position_at_end(dict_block);
            let key = self.box_value(self.string_constant(attribute), position)?;
            let read = self.dict_read(defined, boxed, key, name, position)?;
            self.store_box(merge, read, position)?;
            self.jump(join, position)?;
            // Every other kind: the service of the instances.
            self.builder.position_at_end(instance_block);
            let read = self.instance_read(defined, boxed, attribute, name, position)?;
            self.store_box(merge, read, position)?;
            self.jump(join, position)?;
            self.builder.position_at_end(join);
            return Ok(Val::Box(
                self.builder
                    .build_load(self.abi.value, merge, name)
                    .map_err(|error| self.llvm(position, error))?
                    .into_struct_value(),
            ));
        }
        let boxed = self.boxed_operand(instance, position)?;
        self.instance_read(defined, boxed, attribute, name, position)
    }

    /// R48 on an instance box given as a value: the read of the field or of
    /// the method, with its handle in the slot of the result.
    fn instance_read(
        &mut self,
        defined: Option<&'f ValueId>,
        instance: StructValue<'ctx>,
        attribute: &str,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let instance = self.box_slot(instance, "instance.a.", position)?;
        let (pointer, len) = self.name_bytes(attribute, position)?;
        let out = self.entry_alloca(self.abi.value, "instance.read.")?;
        let call = self
            .builder
            .build_call(
                self.abi.instance_get,
                &[
                    self.ctx().into(),
                    instance.into(),
                    pointer.into(),
                    len.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R48 returns the error 19 for a missing attribute, the error 7 for
        // a box that is no live instance and the error 14 on a target
        // without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// `instance.set %p, "f", %v`: R49 with the instance box and the value
    /// box in slots of the entry block and the address and the length of the
    /// name; the status is tested before the next instruction.
    fn instance_set(
        &mut self,
        instance: &ValueId,
        attribute: &str,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let instance = self.box_slot(
            self.boxed_operand(instance, position)?,
            "instance.a.",
            position,
        )?;
        let (pointer, len) = self.name_bytes(attribute, position)?;
        let value = self.box_slot(
            self.boxed_operand(value, position)?,
            "instance.value.",
            position,
        )?;
        let call = self
            .builder
            .build_call(
                self.abi.instance_set,
                &[
                    self.ctx().into(),
                    instance.into(),
                    pointer.into(),
                    len.into(),
                    value.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R49 returns the error 19 for a name outside the shape of the
        // class, the error 8 for a box that is no instance and the error 14
        // on a target without a managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// `instance.call %p, "m", [%a, ...]`: R50 with the instance box and the
    /// argument boxes in slots of the entry block and the address and the
    /// length of the method name; the status is tested before the result is
    /// read; the handle the result box carries goes to the slot of the call
    /// through [`Self::take_returned_handle`], as after a `dyn.call`.
    fn instance_call(
        &mut self,
        defined: Option<&'f ValueId>,
        instance: &ValueId,
        method: &str,
        args: &[ValueId],
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let instance = self.box_slot(
            self.boxed_operand(instance, position)?,
            "instance.a.",
            position,
        )?;
        let (pointer, len) = self.name_bytes(method, position)?;
        let argv = self.argument_array(args, "instance.args.", position)?;
        let out = self.entry_alloca(self.abi.value, "instance.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.instance_call,
                &[
                    self.ctx().into(),
                    instance.into(),
                    pointer.into(),
                    len.into(),
                    self.abi.i64.const_int(args.len() as u64, false).into(),
                    argv.into(),
                    out.into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        // R50 returns the error 19 for a name that is no method, the errors
        // of R13 and of the method, and the error 14 on a target without a
        // managed heap.
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        self.take_returned_handle(defined, boxed, position)?;
        Ok(Val::Box(boxed))
    }

    /// Whether the kind byte of `boxed` is `expected` (3.3).
    fn kind_is(
        &self,
        boxed: StructValue<'ctx>,
        expected: Kind,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let meta = self
            .builder
            .build_extract_value(boxed, 0, "")
            .map_err(build)?
            .into_int_value();
        let kind = self
            .builder
            .build_and(meta, self.abi.i64.const_int(0xff, false), "")
            .map_err(build)?;
        self.builder
            .build_int_compare(
                IntPredicate::EQ,
                kind,
                self.abi.i64.const_int(abi::kind_code(expected), false),
                "",
            )
            .map_err(build)
    }

    /// The managed kind the IR states for the box `operand` (AZ-0099,
    /// TYPES-19; `azro_ir::kinds::produced_kind`): `Some` when the
    /// instruction that defines it in this function is `list.new` or
    /// `dict.new`, `None` for every other box. Only the stated kind skips
    /// the dispatch: an annotation of the source is no fact of the IR.
    fn stated_kind(&self, operand: &ValueId) -> Option<Kind> {
        self.ir
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .find(|instruction| instruction.result.as_ref() == Some(operand))
            .and_then(|instruction| azro_ir::kinds::produced_kind(&instruction.op))
    }

    /// The key of a dict service as a box: a box as it is; an `int` the
    /// lowering knows is boxed as `AZVK_INT` for the dict branch of a
    /// dispatch on a `list.get` or a `list.set` whose object is a dict.
    fn key_box(
        &mut self,
        key: &ValueId,
        position: &str,
    ) -> Result<StructValue<'ctx>, LoweringError> {
        if self.ty(key)? != Type::Int {
            return self.boxed_operand(key, position);
        }
        match self.value(key)? {
            Val::Int(int) => self.box_value(Val::Int(int), position),
            _ => Err(self.internal(
                position,
                format!("operand {key} is not an int where the verifier typed it int"),
            )),
        }
    }

    /// A fresh block of the function.
    fn block(&mut self, prefix: &str) -> BasicBlock<'ctx> {
        self.context
            .append_basic_block(self.value, &self.fresh_name(prefix))
    }

    /// Whether the box is of a kind the interpreter indexes with an `int`:
    /// a list, or a string in either of its boxes (`AZVK_STR_STATIC`, a
    /// literal that crossed a boundary; `AZVK_STR`, a concatenation). The
    /// list service then reads the index: it refuses a key of another kind
    /// by name, as the interpreter's `as_int` does.
    fn int_indexed(
        &self,
        boxed: StructValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let list_or_static = self
            .builder
            .build_or(
                // A tuple box is indexed as a list box is (AZ-0159).
                self.builder
                    .build_or(
                        self.kind_is(boxed, Kind::List, position)?,
                        self.kind_is(boxed, Kind::Tuple, position)?,
                        "",
                    )
                    .map_err(build)?,
                self.kind_is(boxed, Kind::StrStatic, position)?,
                "",
            )
            .map_err(build)?;
        self.builder
            .build_or(
                list_or_static,
                self.kind_is(boxed, Kind::Str, position)?,
                "",
            )
            .map_err(build)
    }

    /// The branch of a dispatch that refuses the subscript: R37 on the box
    /// in a slot, `store` naming the text; the error edge follows.
    fn refuse_subscript(
        &mut self,
        boxed: StructValue<'ctx>,
        store: bool,
        position: &str,
    ) -> Result<(), LoweringError> {
        let slot = self.box_slot(boxed, "sub.a.", position)?;
        let call = self
            .builder
            .build_call(
                self.abi.not_indexable,
                &[
                    self.ctx().into(),
                    slot.into(),
                    self.abi.i8.const_int(u64::from(store), false).into(),
                ],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    /// A read by a subscript whose object is a box of a kind the IR does not
    /// state (AZ-0099, TYPES-19; the decision (333)): a dispatch on the kind
    /// byte of the box, as `do_index` of the retired interpreter reads the
    /// object. `AZVK_DICT` takes the dict service with the key as a box;
    /// a list or a string takes the list service with the index read as an
    /// `int` (R16 refuses another kind of key by name); a character of a
    /// string is outside the subset, so the list service refuses the string
    /// box by name; every other kind raises `<type> does not support
    /// indexing` through R37. The result of each branch goes to one slot of
    /// the entry block, read at the join; the handle of the result goes to
    /// the slot of the instruction in the branch that defines it.
    fn subscript_read(
        &mut self,
        defined: Option<&'f ValueId>,
        object: &ValueId,
        key: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        match self.stated_kind(object) {
            Some(Kind::Dict) => return self.dict_get(defined, object, key, name, position),
            Some(Kind::List) => return self.list_get(defined, object, key, name, position),
            // A tuple box is read through R25 as a list box is (AZ-0159).
            Some(Kind::Tuple) => return self.list_get(defined, object, key, name, position),
            Some(_) | None => {}
        }
        let boxed = self.boxed_operand(object, position)?;
        let merge = self.entry_alloca(self.abi.value, "sub.out.")?;
        let dict_block = self.block("sub.dict");
        let other_block = self.block("sub.other");
        let list_block = self.block("sub.list");
        let none_block = self.block("sub.none");
        let join = self.block("sub.join");
        self.builder
            .build_conditional_branch(
                self.kind_is(boxed, Kind::Dict, position)?,
                dict_block,
                other_block,
            )
            .map_err(|error| self.llvm(position, error))?;
        // The dict branch.
        self.builder.position_at_end(dict_block);
        let dict_key = self.key_box(key, position)?;
        let read = self.dict_read(defined, boxed, dict_key, name, position)?;
        self.store_box(merge, read, position)?;
        self.jump(join, position)?;
        // The other kinds: a list or a string takes the index as an `int`.
        self.builder.position_at_end(other_block);
        self.builder
            .build_conditional_branch(self.int_indexed(boxed, position)?, list_block, none_block)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(list_block);
        let read = self.list_get(defined, object, key, name, position)?;
        self.store_box(merge, read, position)?;
        self.jump(join, position)?;
        // The kinds the language does not index.
        self.builder.position_at_end(none_block);
        self.builder
            .build_store(merge, self.none_box())
            .map_err(|error| self.llvm(position, error))?;
        self.refuse_subscript(boxed, false, position)?;
        self.jump(join, position)?;
        self.builder.position_at_end(join);
        Ok(Val::Box(
            self.builder
                .build_load(self.abi.value, merge, name)
                .map_err(|error| self.llvm(position, error))?
                .into_struct_value(),
        ))
    }

    /// A store by a subscript whose object is a box of a kind the IR does not
    /// state: the dispatch of [`Self::subscript_read`] on R31, R26 and R37,
    /// with the text of the item assignment.
    fn subscript_write(
        &mut self,
        object: &ValueId,
        key: &ValueId,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        match self.stated_kind(object) {
            Some(Kind::Dict) => return self.dict_set(object, key, value, position),
            Some(Kind::List) => return self.list_set(object, key, value, position),
            Some(_) | None => {}
        }
        let boxed = self.boxed_operand(object, position)?;
        let dict_block = self.block("sub.dict");
        let other_block = self.block("sub.other");
        let list_block = self.block("sub.list");
        let none_block = self.block("sub.none");
        let join = self.block("sub.join");
        self.builder
            .build_conditional_branch(
                self.kind_is(boxed, Kind::Dict, position)?,
                dict_block,
                other_block,
            )
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(dict_block);
        let dict_key = self.key_box(key, position)?;
        self.dict_write(boxed, dict_key, value, position)?;
        self.jump(join, position)?;
        self.builder.position_at_end(other_block);
        self.builder
            .build_conditional_branch(self.int_indexed(boxed, position)?, list_block, none_block)
            .map_err(|error| self.llvm(position, error))?;
        self.builder.position_at_end(list_block);
        self.list_set(object, key, value, position)?;
        self.jump(join, position)?;
        self.builder.position_at_end(none_block);
        self.refuse_subscript(boxed, true, position)?;
        self.jump(join, position)?;
        self.builder.position_at_end(join);
        Ok(())
    }

    fn jump(&mut self, to: BasicBlock<'ctx>, position: &str) -> Result<(), LoweringError> {
        self.builder
            .build_unconditional_branch(to)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// A box read by a branch of a dispatch, stored to the slot the join
    /// reads.
    fn store_box(
        &mut self,
        slot: PointerValue<'ctx>,
        value: Val<'ctx>,
        position: &str,
    ) -> Result<(), LoweringError> {
        let Val::Box(boxed) = value else {
            return Err(self.internal(position, "a subscript read did not give a box"));
        };
        self.builder
            .build_store(slot, boxed)
            .map_err(|error| self.llvm(position, error))?;
        Ok(())
    }

    /// R30 on a dict box and a key box given as values, with the handle of
    /// the result stored: the dict branch of a dispatch.
    fn dict_read(
        &mut self,
        defined: Option<&'f ValueId>,
        dict: StructValue<'ctx>,
        key: StructValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let slot = self.box_slot(dict, "dict.a.", position)?;
        let key = self.box_slot(key, "dict.k.", position)?;
        let out = self.entry_alloca(self.abi.value, "dict.out.")?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_get,
                &[self.ctx().into(), slot.into(), key.into(), out.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)?;
        let boxed = self
            .builder
            .build_load(self.abi.value, out, name)
            .map_err(|error| self.llvm(position, error))?
            .into_struct_value();
        let handle = self.carried_handle(boxed, position)?;
        self.store_handle(defined, handle, position)?;
        Ok(Val::Box(boxed))
    }

    /// R31 on a dict box and a key box given as values: the dict branch of
    /// a dispatch on a store.
    fn dict_write(
        &mut self,
        dict: StructValue<'ctx>,
        key: StructValue<'ctx>,
        value: &ValueId,
        position: &str,
    ) -> Result<(), LoweringError> {
        let slot = self.box_slot(dict, "dict.a.", position)?;
        let key = self.box_slot(key, "dict.k.", position)?;
        let value = self.box_slot(self.boxed_operand(value, position)?, "dict.v.", position)?;
        let call = self
            .builder
            .build_call(
                self.abi.dict_set,
                &[self.ctx().into(), slot.into(), key.into(), value.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        let status = self.status(call, position)?;
        self.branch_on_error(status, position)
    }

    fn lower_instruction(
        &mut self,
        instruction: &'f Instruction,
        position: &str,
    ) -> Result<(), LoweringError> {
        let result = instruction.result.as_ref();
        let name = result.map_or_else(String::new, |id| {
            format!("v{}", abi::escape_name(id.as_str()))
        });
        let ty = instruction.ty.clone();
        let define = |lowerer: &mut Self, value: Val<'ctx>| {
            if let Some(id) = result {
                lowerer.define(id, ty.clone().unwrap_or_else(|| value.own_type()), value);
            }
        };
        match &instruction.op {
            Op::ConstInt(number) => define(
                self,
                Val::Int(self.abi.i64.const_int(*number as u64, false)),
            ),
            Op::ConstBool(boolean) => define(
                self,
                Val::Bool(self.abi.i1.const_int(u64::from(*boolean), false)),
            ),
            Op::ConstStr(text) => {
                let value = self.string_constant(text.as_str());
                define(self, value);
            }
            // ABI 3.1: the constant is the `double` of the same value; LLVM
            // keeps its bits, also for a NaN or an infinity.
            Op::ConstFloat(number) => define(self, Val::Float(self.abi.f64.const_float(*number))),
            // The null value is the box `AZVK_NONE` (3.3), which R3 prints
            // as `null`.
            Op::ConstNone => {
                if let Some(id) = result {
                    self.define(id, Type::None, Val::Box(self.none_box()));
                }
            }
            Op::Box { operand } => {
                let value = self.value(operand)?;
                // A `str` that crossed a boundary and the null value are
                // their box already (ABI 3.3).
                let boxed = match value {
                    Val::Box(already) if matches!(self.ty(operand)?, Type::Str | Type::None) => {
                        already
                    }
                    other => self.box_value(other, position)?,
                };
                define(self, Val::Box(boxed));
            }
            // The concatenation of two strings (AZ-0099, slice 3): the one
            // `dyn.binop` the lowering builds, when the plan knows both
            // operands to be string boxes.
            Op::DynBinop {
                op: OperatorCode::Add,
                lhs,
                rhs,
            } if self.plan.strings.contains(lhs.as_str())
                && self.plan.strings.contains(rhs.as_str()) =>
            {
                let value = self.string_concat(result, lhs, rhs, &name, position)?;
                define(self, value);
            }
            // The two reads of the pending error (AZ-0157): the code is a load
            // at offset 0 of the thread state; the text is the managed string
            // R42 builds, which clears the slot.
            Op::ErrCode => {
                let slot = self.thread_field(abi::THREAD_PENDING_ERROR, position)?;
                let code = self
                    .builder
                    .build_load(self.abi.i32, slot, &name)
                    .map_err(|error| self.llvm(position, error))?
                    .into_int_value();
                let code = self
                    .builder
                    .build_int_s_extend(code, self.abi.i64, &name)
                    .map_err(|error| self.llvm(position, error))?;
                define(self, Val::Int(code));
            }
            Op::ErrTake => {
                let value = self.err_take(result, &name, position)?;
                define(self, value);
            }
            // The text of a value (AZ-0161): the managed string R51 builds.
            Op::ValueText { operand } => {
                let value = self.value_text(result, operand, &name, position)?;
                define(self, value);
            }
            // The services of a string (AZ-0164): R52 to R55.
            Op::StrGet { string, index } => {
                let value = self.string_service(
                    result,
                    self.abi.str_get,
                    string,
                    std::slice::from_ref(index),
                    "str.get.out.",
                    position,
                )?;
                define(self, value);
            }
            Op::StrSlice {
                string,
                start,
                stop,
                step,
            } => {
                let value = self.string_service(
                    result,
                    self.abi.str_slice,
                    string,
                    &[start.clone(), stop.clone(), step.clone()],
                    "str.slice.out.",
                    position,
                )?;
                define(self, value);
            }
            Op::StrLen { string } => {
                let value = self.str_len(string, &name, position)?;
                define(self, value);
            }
            Op::StrRepeat { string, count } => {
                let value = self.string_service(
                    result,
                    self.abi.str_repeat,
                    string,
                    std::slice::from_ref(count),
                    "str.repeat.out.",
                    position,
                )?;
                define(self, value);
            }
            // The methods of a string (AZ-0171): R60 to R62.
            Op::StrUpper { string } => {
                let value = self.boxed_service(
                    result,
                    string,
                    "str.upper",
                    Some(self.abi.str_upper),
                    position,
                )?;
                define(self, value);
            }
            Op::StrSplit { string, separator } => {
                let value = self.split_service(result, string, separator, position)?;
                define(self, value);
            }
            Op::StrFind { string, needle } => {
                let value = self.str_find(string, needle, &name, position)?;
                define(self, value);
            }
            // The code point of the first scalar value (AZ-0325): R63.
            Op::StrOrd { string } => {
                let value = self.str_ord(string, &name, position)?;
                define(self, value);
            }
            // The string of a code point and the hexadecimal of an int
            // (AZ-0342): R64 and R65, a managed string whose handle the
            // function releases.
            Op::IntChr { operand } => {
                let value =
                    self.boxed_service(result, operand, "int.chr", self.abi.int_chr, position)?;
                define(self, value);
            }
            Op::IntHex { operand } => {
                let value =
                    self.boxed_service(result, operand, "int.hex", self.abi.int_hex, position)?;
                define(self, value);
            }
            // The conversions of the built-ins (AZ-0165): R56 to R59.
            Op::DictKeys { dict } => {
                let value =
                    self.boxed_service(result, dict, "dict.keys", self.abi.dict_keys, position)?;
                define(self, value);
            }
            Op::TypeName { operand } => {
                let value =
                    self.boxed_service(result, operand, "type.name", self.abi.type_name, position)?;
                define(self, value);
            }
            Op::StrParseInt { operand } => {
                let value = self.parsed_box(result, operand, self.abi.str_parse_int, position)?;
                define(self, value);
            }
            Op::StrParseFloat { operand } => {
                let value = self.parsed_box(result, operand, self.abi.str_parse_float, position)?;
                define(self, value);
            }
            // The list forms (AZ-0099, slice 4b): the calls of R23 to R27.
            // A function value (AZ-0066): the constant box of the descriptor.
            Op::FnRef { callee } => {
                let value = self.fn_ref(callee, position)?;
                define(self, value);
            }
            Op::ListMap { list, callback } => {
                let value = self.list_transform(result, list, callback, false, &name, position)?;
                define(self, value);
            }
            Op::ListFilter { list, callback } => {
                let value = self.list_transform(result, list, callback, true, &name, position)?;
                define(self, value);
            }
            // The closure forms (AZ-0066, slice 2): R39 and R40.
            Op::FnClosure { callee, captured } => {
                let value = self.fn_closure(result, callee, captured, &name, position)?;
                define(self, value);
            }
            Op::ClosureGet { env, index } => {
                let value = self.closure_get(result, env, *index, &name, position)?;
                define(self, value);
            }
            Op::ListNew { elements } => {
                let value = self.list_new(result, elements, self.abi.list_new, &name, position)?;
                define(self, value);
            }
            // The creation of a tuple (AZ-0159): R45 on the path of `list.new`.
            Op::TupleNew { elements } => {
                let value = self.list_new(result, elements, self.abi.tuple_new, &name, position)?;
                define(self, value);
            }
            Op::ListLen { list } => {
                let value = self.list_len(list, &name, position)?;
                define(self, value);
            }
            // The list and the dict forms: a stated kind takes its service
            // alone; a box of a kind the IR does not state is dispatched on
            // its kind byte (AZ-0099, TYPES-19).
            Op::ListGet { list, index } => {
                let value = self.subscript_read(result, list, index, &name, position)?;
                define(self, value);
            }
            Op::ListSet { list, index, value } => {
                self.subscript_write(list, index, value, position)?;
            }
            Op::ListAppend { list, value } => self.list_append(list, value, position)?,
            // The dict forms (AZ-0099, slice 4d): the calls of R28 to R32.
            Op::DictNew { keys, values } => {
                let value = self.dict_new(result, keys, values, &name, position)?;
                define(self, value);
            }
            Op::DictLen { dict } => {
                let value = self.dict_len(dict, &name, position)?;
                define(self, value);
            }
            Op::DictGet { dict, key } => {
                let value = self.subscript_read(result, dict, key, &name, position)?;
                define(self, value);
            }
            Op::DictSet { dict, key, value } => {
                self.subscript_write(dict, key, value, position)?;
            }
            Op::DictHas { dict, key } => {
                let value = self.dict_has(dict, key, &name, position)?;
                define(self, value);
            }
            // The class forms (AZ-0158): the calls of R46 to R50.
            Op::ClassNew { class, base } => {
                let value = self.class_new(result, class, base.as_ref(), &name, position)?;
                define(self, value);
            }
            Op::InstanceNew { class, args } => {
                let value = self.instance_new(result, class, args, &name, position)?;
                define(self, value);
            }
            Op::InstanceGet {
                instance,
                name: attribute,
            } => {
                let value = self.instance_get(result, instance, attribute, &name, position)?;
                define(self, value);
            }
            Op::InstanceSet {
                instance,
                name: attribute,
                value,
            } => {
                self.instance_set(instance, attribute, value, position)?;
            }
            Op::InstanceCall {
                instance,
                name: method,
                args,
            } => {
                let value = self.instance_call(result, instance, method, args, &name, position)?;
                define(self, value);
            }
            // The comparison codes of `dyn.binop` on two boxes (AZ-0099,
            // slice 4e): R33 to R36, by the code and by what the plan knows
            // of the second operand.
            Op::DynBinop { op, lhs, rhs } if op.is_comparison() => {
                if matches!(
                    op,
                    OperatorCode::Lt | OperatorCode::Le | OperatorCode::Gt | OperatorCode::Ge
                ) {
                    return Err(unsupported(
                        position,
                        instruction_text(instruction),
                        "an order of two boxes (`<`, `<=`, `>` or `>=`) is outside the slice",
                    ));
                }
                let value = self.box_comparison(*op, lhs, rhs, &name, position)?;
                define(self, value);
            }
            // The arithmetic codes of `dyn.binop` on two boxes (AZ-0354): one
            // call of R12, which decides by the kinds at run time; the
            // lowering tests no kind. A `+` on two boxes the plan proves
            // string boxes is the concatenation R18 (D2 of the plan of the
            // dynamic values, B-77); any other code on two boxes is one call
            // of R12, which concatenates two strings through R18 (B-74).
            Op::DynBinop { op, lhs, rhs } => {
                let concatenation = matches!(op, OperatorCode::Add)
                    && self.plan.strings.contains(lhs.as_str())
                    && self.plan.strings.contains(rhs.as_str());
                let value = if concatenation {
                    self.string_concat(result, lhs, rhs, &name, position)?
                } else {
                    self.dynamic_binop(result, *op, lhs, rhs, &name, position)?
                };
                define(self, value);
            }
            // A module-level binding (AZ-0149): the module body stores it, a
            // function reads it.
            Op::StoreBox { slot, operand } => {
                self.store_module_binding(slot.as_str(), operand, position)?;
            }
            Op::LoadGlobal { slot } => {
                let value = self.load_module_binding(slot.as_str(), &name, position)?;
                define(self, value);
            }
            // `kind.test`: the kind byte of the box against the stated kind
            // (3.3); the sum of a list dispatches an element on it (AZ-0121,
            // slice 2). Raises nothing.
            Op::KindTest { operand, kind } => {
                let boxed = self.boxed_operand(operand, position)?;
                let answer = self.kind_is(boxed, *kind, position)?;
                define(self, Val::Bool(answer));
            }
            // A load of a slot of a local: outside the slice.
            Op::LoadLocal { .. } => {
                return Err(unsupported(
                    position,
                    instruction_text(instruction),
                    "slots, dynamic operations and box tests are outside the slice",
                ));
            }
            // `dyn.truthy` on a box (AZ-0360): one call of R15, whose byte is
            // the `bool` of the condition.
            Op::DynTruthy { operand } => {
                let truth = self.dynamic_truthy(operand, &name, position)?;
                define(self, truth);
            }
            // `dyn.unop` on a box (AZ-0360): one call of R11 with the code of
            // the operator; the result is the box R11 wrote, which carries no
            // handle (an `int`, a `float` or a `bool`).
            Op::DynUnop { op, operand } => {
                let value = self.dynamic_unop(*op, operand, &name, position)?;
                define(self, value);
            }
            // A call through a function value (AZ-0066, slice 1): R13.
            Op::DynCall {
                callee,
                args,
                kwargs,
            } => {
                if !kwargs.is_empty() {
                    return Err(unsupported(
                        position,
                        instruction_text(instruction),
                        "a call through a value with keyword arguments is outside the slice: the \
                         translation refuses it first",
                    ));
                }
                let value = self.dyn_call(result, callee, args, &name, position)?;
                define(self, value);
            }
            // `unbox` of an element read from a list to an `int`, a `float`
            // or a `bool` (AZ-0099, slice 4c).
            Op::Unbox { operand } => {
                let value = self.unboxed(operand, instruction.ty.as_ref(), position)?;
                define(self, value);
            }
            Op::Truthy { operand } => {
                let truth = match self.value(operand)? {
                    truth @ Val::Bool(_) => truth,
                    Val::Int(int) => Val::Bool(
                        self.builder
                            .build_int_compare(
                                IntPredicate::NE,
                                int,
                                self.abi.i64.const_zero(),
                                &name,
                            )
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    Val::Box(_) => {
                        return Err(unsupported(
                            position,
                            instruction_text(instruction),
                            "truthiness of a box goes through dyn.truthy, outside the slice",
                        ));
                    }
                    // The truthiness of a `str` is `len != 0`: an empty
                    // string is false (AZ-0213, the decision (571)). A `str`
                    // constant held in the function is the borrowed pair
                    // (ABI 3.2). Any other `str` is its box (ABI 3.3): the
                    // translation reads its length through `str.len`, a
                    // raising row, which `truthy` is not.
                    Val::Str { len, .. } => Val::Bool(
                        self.builder
                            .build_int_compare(
                                IntPredicate::NE,
                                len,
                                self.abi.i64.const_zero(),
                                &name,
                            )
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    Val::Float(_) => {
                        return Err(unsupported(
                            position,
                            instruction_text(instruction),
                            "truthiness of a float is outside the slice",
                        ));
                    }
                    Val::Slot(_) | Val::Ptr(_) => {
                        return Err(unsupported(
                            position,
                            instruction_text(instruction),
                            "an owner or a reference of the explicit memory domain has no truthiness",
                        ));
                    }
                };
                define(self, truth);
            }
            Op::Unary { op, operand } => match (op, self.value(operand)?) {
                (UnaryOp::INeg, Val::Int(int)) => define(
                    self,
                    Val::Int(
                        self.builder
                            .build_int_sub(self.abi.i64.const_zero(), int, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                ),
                (UnaryOp::BNot, Val::Int(int)) => define(
                    self,
                    Val::Int(
                        self.builder
                            .build_xor(int, self.abi.i64.const_all_ones(), &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                ),
                (UnaryOp::I2F, Val::Int(int)) => {
                    let converted = self.to_float(int, &name, position)?;
                    define(self, Val::Float(converted))
                }
                // The unary `-` of a float (slice R1d): `fneg` flips the sign
                // bit, as the interpreter's `-f` does.
                (UnaryOp::FNeg, Val::Float(float)) => define(
                    self,
                    Val::Float(
                        self.builder
                            .build_float_neg(float, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                ),
                // The square root of the language, `math.sqrt(x)`
                // (AZ-0121): the intrinsic `llvm.sqrt.f64`, IEEE 754, never
                // a service of the runtime. The translation converted an
                // `int` argument with `i2f` before.
                (UnaryOp::FSqrt, Val::Float(float)) => {
                    let call = self
                        .builder
                        .build_call(self.abi.sqrt, &[float.into()], &name)
                        .map_err(|error| self.llvm(position, error))?;
                    define(self, Val::Float(self.float_of_call(call, position)?))
                }
                (op, _) => {
                    return Err(unsupported(
                        position,
                        format!("{op} of {}", self.ty(operand)?),
                        "this unary operation is outside the slice",
                    ));
                }
            },
            Op::Binary { op, lhs, rhs } => {
                let l = self.value(lhs)?;
                let r = self.value(rhs)?;
                let value = match (op, l, r) {
                    (BinaryOp::IAdd, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_int_add(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::ISub, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_int_sub(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::IMul, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_int_mul(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BAnd, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_and(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BOr, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_or(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BXor, Val::Int(l), Val::Int(r)) => Val::Int(
                        self.builder
                            .build_xor(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BAnd, Val::Bool(l), Val::Bool(r)) => Val::Bool(
                        self.builder
                            .build_and(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BOr, Val::Bool(l), Val::Bool(r)) => Val::Bool(
                        self.builder
                            .build_or(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BXor, Val::Bool(l), Val::Bool(r)) => Val::Bool(
                        self.builder
                            .build_xor(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::BEq, Val::Bool(l), Val::Bool(r)) => {
                        self.compare(IntPredicate::EQ, l, r, &name, position)?
                    }
                    (BinaryOp::BNe, Val::Bool(l), Val::Bool(r)) => {
                        self.compare(IntPredicate::NE, l, r, &name, position)?
                    }
                    (BinaryOp::IEq, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::EQ, l, r, &name, position)?
                    }
                    (BinaryOp::INe, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::NE, l, r, &name, position)?
                    }
                    (BinaryOp::ILt, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::SLT, l, r, &name, position)?
                    }
                    (BinaryOp::ILe, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::SLE, l, r, &name, position)?
                    }
                    (BinaryOp::IGt, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::SGT, l, r, &name, position)?
                    }
                    (BinaryOp::IGe, Val::Int(l), Val::Int(r)) => {
                        self.compare(IntPredicate::SGE, l, r, &name, position)?
                    }
                    (BinaryOp::IFloorDiv, Val::Int(l), Val::Int(r)) => {
                        self.integer_service(self.abi.floor_div, l, r, &name, position)?
                    }
                    (BinaryOp::IMod, Val::Int(l), Val::Int(r)) => {
                        self.integer_service(self.abi.rem, l, r, &name, position)?
                    }
                    // The true division of two ints: a zero divisor raises
                    // `division by zero` (R7), then the two `sitofp` and the
                    // `fdiv` of the interpreter's `a as f64 / b as f64`.
                    (BinaryOp::ITrueDiv, Val::Int(l), Val::Int(r)) => {
                        let zero = self
                            .builder
                            .build_int_compare(IntPredicate::EQ, r, self.abi.i64.const_zero(), "")
                            .map_err(|error| self.llvm(position, error))?;
                        self.branch_on_condition(zero, ErrorCode::DivByZero, position)?;
                        let left = self.to_float(l, "", position)?;
                        let right = self.to_float(r, "", position)?;
                        Val::Float(
                            self.builder
                                .build_float_div(left, right, &name)
                                .map_err(|error| self.llvm(position, error))?,
                        )
                    }
                    // The division of two floats: `b == 0.0` raises.
                    (BinaryOp::FDiv, Val::Float(l), Val::Float(r)) => {
                        self.float_division(r, ErrorCode::DivByZero, position)?;
                        Val::Float(
                            self.builder
                                .build_float_div(l, r, &name)
                                .map_err(|error| self.llvm(position, error))?,
                        )
                    }
                    // The modulo of the interpreter: `a - b * floor(a / b)`,
                    // and `b == 0.0` raises `modulo by zero`.
                    (BinaryOp::FMod, Val::Float(l), Val::Float(r)) => {
                        self.float_division(r, ErrorCode::ModByZero, position)?;
                        let quotient = self
                            .builder
                            .build_float_div(l, r, "")
                            .map_err(|error| self.llvm(position, error))?;
                        let call = self
                            .builder
                            .build_call(self.abi.floor, &[quotient.into()], "")
                            .map_err(|error| self.llvm(position, error))?;
                        let floored = self.float_of_call(call, position)?;
                        let product = self
                            .builder
                            .build_float_mul(r, floored, "")
                            .map_err(|error| self.llvm(position, error))?;
                        Val::Float(
                            self.builder
                                .build_float_sub(l, product, &name)
                                .map_err(|error| self.llvm(position, error))?,
                        )
                    }
                    // Slice R1d: the float arithmetic on `double`s, no flag.
                    (BinaryOp::FAdd, Val::Float(l), Val::Float(r)) => Val::Float(
                        self.builder
                            .build_float_add(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::FSub, Val::Float(l), Val::Float(r)) => Val::Float(
                        self.builder
                            .build_float_sub(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    (BinaryOp::FMul, Val::Float(l), Val::Float(r)) => Val::Float(
                        self.builder
                            .build_float_mul(l, r, &name)
                            .map_err(|error| self.llvm(position, error))?,
                    ),
                    // The power of the interpreter, `a.powf(b)`: the intrinsic
                    // `llvm.pow.f64`, never a service of the runtime.
                    (BinaryOp::FPow, Val::Float(l), Val::Float(r)) => {
                        let call = self
                            .builder
                            .build_call(self.abi.pow, &[l.into(), r.into()], &name)
                            .map_err(|error| self.llvm(position, error))?;
                        Val::Float(self.float_of_call(call, position)?)
                    }
                    // The floor division of the interpreter: `b == 0.0` raises
                    // `division by zero`, then `floor(a / b)`.
                    (BinaryOp::FFloorDiv, Val::Float(l), Val::Float(r)) => {
                        self.float_division(r, ErrorCode::DivByZero, position)?;
                        let quotient = self
                            .builder
                            .build_float_div(l, r, "")
                            .map_err(|error| self.llvm(position, error))?;
                        let call = self
                            .builder
                            .build_call(self.abi.floor, &[quotient.into()], &name)
                            .map_err(|error| self.llvm(position, error))?;
                        Val::Float(self.float_of_call(call, position)?)
                    }
                    // The IEEE comparisons: an ordered predicate is false on a
                    // NaN; `!=` is `une`, true on a NaN (`!(a == b)`).
                    (BinaryOp::FEq, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::OEQ, l, r, &name, position)?
                    }
                    (BinaryOp::FNe, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::UNE, l, r, &name, position)?
                    }
                    (BinaryOp::FLt, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::OLT, l, r, &name, position)?
                    }
                    (BinaryOp::FLe, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::OLE, l, r, &name, position)?
                    }
                    (BinaryOp::FGt, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::OGT, l, r, &name, position)?
                    }
                    (BinaryOp::FGe, Val::Float(l), Val::Float(r)) => {
                        self.float_compare(FloatPredicate::OGE, l, r, &name, position)?
                    }
                    // Slice R1e, and AZ-0140 for a built string: the six
                    // comparisons on two `str` operands are the order of the
                    // bytes, inline for two static strings and the order R22
                    // returns for a built operand, compared with 0.
                    (BinaryOp::SEq, _, _) => {
                        self.string_compare(IntPredicate::EQ, lhs, rhs, &name, position)?
                    }
                    (BinaryOp::SNe, _, _) => {
                        self.string_compare(IntPredicate::NE, lhs, rhs, &name, position)?
                    }
                    (BinaryOp::SLt, _, _) => {
                        self.string_compare(IntPredicate::SLT, lhs, rhs, &name, position)?
                    }
                    (BinaryOp::SLe, _, _) => {
                        self.string_compare(IntPredicate::SLE, lhs, rhs, &name, position)?
                    }
                    (BinaryOp::SGt, _, _) => {
                        self.string_compare(IntPredicate::SGT, lhs, rhs, &name, position)?
                    }
                    (BinaryOp::SGe, _, _) => {
                        self.string_compare(IntPredicate::SGE, lhs, rhs, &name, position)?
                    }
                    // `ipow` to an int (V10: a constant exponent of at least
                    // 0): the wrapping power by squaring. The written type
                    // decides: a union needs a box and is refused below.
                    (BinaryOp::IPow, Val::Int(l), Val::Int(r))
                        if instruction.ty.as_ref() == Some(&Type::Int) =>
                    {
                        let exponent = match r.get_sign_extended_constant() {
                            Some(exponent) if exponent >= 0 => exponent,
                            _ => {
                                return Err(unsupported(
                                    position,
                                    format!("ipow on {} and {}", self.ty(lhs)?, self.ty(rhs)?),
                                    "ipow to an int needs a constant exponent of at least 0 (V10)",
                                ));
                            }
                        };
                        Val::Int(self.integer_power(l, exponent, position)?)
                    }
                    // The shifts of the interpreter: wrapping to the left,
                    // arithmetic to the right. A count outside `0..=63`
                    // raises a value error whose detail R12 composes; the
                    // runtime of this slice does not implement it, so the
                    // count is decided here and must be a constant.
                    (op @ (BinaryOp::IShl | BinaryOp::IShr), Val::Int(l), Val::Int(r)) => {
                        // A negative count reads as a large unsigned value.
                        match r.get_zero_extended_constant() {
                            Some(count) if count <= 63 => {}
                            _ => {
                                return Err(unsupported(
                                    position,
                                    format!("{op} on {} and {}", self.ty(lhs)?, self.ty(rhs)?),
                                    SHIFT_COUNT,
                                ));
                            }
                        }
                        if matches!(op, BinaryOp::IShl) {
                            Val::Int(
                                self.builder
                                    .build_left_shift(l, r, &name)
                                    .map_err(|error| self.llvm(position, error))?,
                            )
                        } else {
                            Val::Int(
                                self.builder
                                    .build_right_shift(l, r, true, &name)
                                    .map_err(|error| self.llvm(position, error))?,
                            )
                        }
                    }
                    (op, _, _) => {
                        return Err(unsupported(
                            position,
                            format!("{op} on {} and {}", self.ty(lhs)?, self.ty(rhs)?),
                            "this binary operation is outside the slice",
                        ));
                    }
                };
                define(self, value);
            }
            Op::Call {
                callee,
                args,
                catch,
            } => {
                let callee_value = self.functions.get(callee.as_str()).ok_or_else(|| {
                    self.internal(
                        position,
                        format!("call names {callee}, which is not a function of the module"),
                    )
                })?;
                let mut arguments: Vec<inkwell::values::BasicMetadataValueEnum<'ctx>> =
                    vec![self.ctx().into()];
                let parameters = callee_value.get_type().get_param_types();
                let callee_ir = self
                    .module
                    .functions
                    .iter()
                    .find(|function| function.name == *callee);
                for (index, arg) in args.iter().enumerate() {
                    self.crosses_no_boundary(arg, position)?;
                    // The contract of a `str` parameter (AZ-0140): a `dynamic`
                    // argument is admitted only when the plan of this function
                    // proves it a string box on every edge. The verifier refuses
                    // it first with the reason of the analysis; this is the
                    // second guard, should the row reach the lowering.
                    if let Some(param) = callee_ir.and_then(|function| function.params.get(index))
                        && param.ty == Type::Str
                        && self.ty(arg)? == Type::Dynamic
                        && !self.plan.is_string_box(arg)
                    {
                        return Err(unsupported(
                            position,
                            format!("argument {arg} of the call of @{callee}"),
                            UNPROVED_STRING_ARGUMENT,
                        ));
                    }
                    // A box given to a scalar parameter of the callee
                    // (AZ-0066, TYPES-23): R16 checks its kind at the call
                    // site and the payload is read, as the dynamic entry of
                    // the callee binds a scalar parameter; a box of another
                    // kind stops the program with the type error of R16.
                    let lowered = self.value(arg)?;
                    let lowered = match callee_ir.and_then(|function| function.params.get(index)) {
                        Some(param) if matches!(param.ty, Type::Int | Type::Float | Type::Bool) => {
                            match lowered {
                                Val::Box(boxed) => {
                                    self.checked_unbox(boxed, &param.ty, position)?
                                }
                                other => other,
                            }
                        }
                        _ => lowered,
                    };
                    let value =
                        self.argument_value(lowered, parameters.get(index + 1), position)?;
                    arguments.push(value.into());
                }
                let call = self
                    .builder
                    .build_call(*callee_value, &arguments, &name)
                    .map_err(|error| self.llvm(position, error))?;
                // A call can always fail while recursion is possible (5.4).
                if let Some(target) = catch {
                    self.branch_on_error_to_target(target.as_str(), position)?;
                } else {
                    self.branch_on_pending_error(position)?;
                }
                let callee_result = instruction
                    .ty
                    .clone()
                    .expect("call writes its result type; R1");
                // D-C10 (AZ-0099, slice 4c): a returned box takes the release
                // of the handle it carries over to this function. A result of
                // several possible types arrives as a box too (VERIFY-49, F4).
                let is_box = matches!(
                    callee_result,
                    Type::Dynamic | Type::Union(_) | Type::Function
                );
                // A result of type `str` that may be a built string (AZ-0140,
                // rule 7) brings a handle back as a box does.
                let built_str = callee_result == Type::Str
                    && result.is_some_and(|defined| self.plan.built.contains(defined.as_str()));
                let lowered = match (callee_result, call.try_as_basic_value()) {
                    // A function that returns nothing gives the null value.
                    (Type::None, ValueKind::Instruction(_)) => Some(Val::Box(self.none_box())),
                    (Type::Int, ValueKind::Basic(BasicValueEnum::IntValue(int))) => {
                        Some(Val::Int(int))
                    }
                    (Type::Float, ValueKind::Basic(BasicValueEnum::FloatValue(float))) => {
                        Some(Val::Float(float))
                    }
                    (Type::Bool, ValueKind::Basic(BasicValueEnum::IntValue(byte))) => {
                        Some(Val::Bool(
                            self.builder
                                .build_int_compare(
                                    IntPredicate::NE,
                                    byte,
                                    self.abi.i8.const_zero(),
                                    "",
                                )
                                .map_err(|error| self.llvm(position, error))?,
                        ))
                    }
                    // A `str` result arrives as its box (ABI 3.3).
                    (
                        Type::Dynamic | Type::Union(_) | Type::Function | Type::Str,
                        ValueKind::Basic(BasicValueEnum::StructValue(struct_)),
                    ) => Some(Val::Box(struct_)),
                    _ => unreachable!("a call returns the type of its declaration"),
                };
                if (is_box || built_str)
                    && let Some(Val::Box(boxed)) = lowered
                {
                    let defined = result.expect("a call writes its result; R1");
                    self.take_returned_handle(Some(defined), boxed, position)?;
                }
                if let Some(value) = lowered {
                    define(self, value);
                }
            }
            Op::Print { operand } => {
                let boxed = match self.value(operand)? {
                    Val::Box(struct_) => struct_,
                    _ => {
                        return Err(unsupported(
                            position,
                            instruction_text(instruction),
                            "print takes a box; box the value first",
                        ));
                    }
                };
                // The box is stored to a stack slot of the entry block so that
                // its address can be passed (4.3, 4.10).
                let slot = self.entry_alloca(self.abi.value, "print.slot.")?;
                self.builder
                    .build_store(slot, boxed)
                    .map_err(|error| self.llvm(position, error))?;
                let call = self
                    .builder
                    .build_call(self.abi.print_value, &[self.ctx().into(), slot.into()], "")
                    .map_err(|error| self.llvm(position, error))?;
                // R3 returns AZ_ERR_OUTPUT on a failing standard output: the
                // error edge enters the block of error handling, whose ladder
                // releases the owners held across the print (AZ-0145).
                let status = self.status(call, position)?;
                self.branch_on_error(status, position)?;
            }
            // The explicit memory domain (AZ-0145, section 2.3). R20
            // allocates the block and writes its address into the slot of the
            // owner local, its `out` argument, on `AZ_OK` alone: one slot per
            // owner local (A2), filled by every allocation into it. The status
            // is tested, then the value is stored into the block. The layout
            // is the one of the element type: 8 bytes, aligned as written.
            Op::MemBlockAlloc { value, align } => {
                let slot = result
                    .map(|id| self.owner_slot(id, position))
                    .transpose()?
                    .ok_or_else(|| self.internal(position, "mem.block.alloc defines no value"))?;
                let written = ty.clone().expect("V11: the result type is written");
                let Type::Own {
                    align: written_align,
                    ..
                } = &written
                else {
                    return Err(self.internal(
                        position,
                        "mem.block.alloc writes a type other than own<T, A>",
                    ));
                };
                if *written_align != *align {
                    return Err(self.internal(
                        position,
                        "mem.block.alloc aligns otherwise than its result type says",
                    ));
                }
                // The value is a scalar of 8 bytes (V11: the type of the
                // element); a pointer is opaque in LLVM, so the store through
                // the address takes its type from the value.
                let stored = match self.value(value)? {
                    Val::Int(int) => BasicValueEnum::IntValue(int),
                    Val::Float(float) => BasicValueEnum::FloatValue(float),
                    _ => {
                        return Err(self.internal(
                            position,
                            "the value of an explicit block is not a scalar of 8 bytes",
                        ));
                    }
                };
                let size = self.abi.i64.const_int(abi::ELEMENT_SIZE as u64, false);
                let alignment = self.abi.i64.const_int(u64::from(*align), false);
                let allocator = self.abi.i32.const_int(abi::HOST_ALLOCATOR as u64, true);
                let call = self
                    .builder
                    .build_call(
                        self.abi.mem_alloc,
                        &[
                            self.ctx().into(),
                            slot.into(),
                            size.into(),
                            alignment.into(),
                            allocator.into(),
                        ],
                        "",
                    )
                    .map_err(|error| self.llvm(position, error))?;
                // R20 returns its status: the error 13, the error 15 on an
                // exhausted host memory, the error 14; the error edge follows
                // into the block of error handling, whose ladder releases the
                // owners held across the allocation. The old value of the
                // owner was released above (the assignment release, before
                // this instruction) and cleared its drop flag, so the ladder
                // does not release it again (AZ-0145).
                let status = self.status(call, position)?;
                self.branch_on_error(status, position)?;
                let address = self
                    .builder
                    .build_load(self.abi.ptr, slot, "mem.block")
                    .map_err(|error| self.llvm(position, error))?
                    .into_pointer_value();
                self.builder
                    .build_store(address, stored)
                    .map_err(|error| self.llvm(position, error))?;
                if let Some(id) = result {
                    self.define(id, written, Val::Slot(slot));
                }
            }
            // The reference is the address in the slot of the owner; no
            // service is called.
            Op::MemBlockBorrow { owner } => {
                let slot = self.owner_slot(owner, position)?;
                let address = self
                    .builder
                    .build_load(self.abi.ptr, slot, &name)
                    .map_err(|error| self.llvm(position, error))?
                    .into_pointer_value();
                define(self, Val::Ptr(address));
            }
            // A load through the slot of an owner or through a reference: a
            // plain load through a pointer an explicit service wrote.
            Op::MemBlockRead { pointer } => {
                let address = match self.value(pointer)? {
                    Val::Slot(slot) => self
                        .builder
                        .build_load(self.abi.ptr, slot, "")
                        .map_err(|error| self.llvm(position, error))?
                        .into_pointer_value(),
                    Val::Ptr(address) => address,
                    _ => {
                        return Err(self.internal(
                            position,
                            format!("operand {pointer} is not an owner or a reference"),
                        ));
                    }
                };
                let ty = instruction
                    .ty
                    .clone()
                    .expect("V11: the result type is written");
                let lowered = match ty {
                    Type::Int => Val::Int(
                        self.builder
                            .build_load(self.abi.i64, address, &name)
                            .map_err(|error| self.llvm(position, error))?
                            .into_int_value(),
                    ),
                    Type::Float => Val::Float(
                        self.builder
                            .build_load(self.abi.f64, address, &name)
                            .map_err(|error| self.llvm(position, error))?
                            .into_float_value(),
                    ),
                    _ => {
                        return Err(unsupported(
                            position,
                            instruction_text(instruction),
                            "the element type of an explicit block is int or float in this slice",
                        ));
                    }
                };
                define(self, lowered);
            }
            // The explicit `release(o)`: R21 on the address in the slot. The
            // service returns nothing; nothing is tested after the call.
            Op::MemBlockRelease { owner } => {
                let slot = self.owner_slot(owner, position)?;
                // The flags of the owner are cleared by the flag stores of
                // the plan after the statement (the tables list the clear at
                // the position of the release).
                let leaf = Leaf {
                    owner: slot,
                    flag: None,
                    clears: Vec::new(),
                    size: abi::ELEMENT_SIZE,
                    align: i64::from(azro_ir::BLOCK_ALIGN),
                };
                let context = self.release_context();
                block::lower_release(
                    self.context,
                    self.builder,
                    self.value,
                    &context,
                    leaf,
                    Mode::Always,
                    "explicit.",
                )
                .map_err(|error| LoweringError::Llvm {
                    position: position.to_owned(),
                    message: error.to_string(),
                })?;
            }
        }
        Ok(())
    }

    fn compare(
        &mut self,
        predicate: IntPredicate,
        lhs: IntValue<'ctx>,
        rhs: IntValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        Ok(Val::Bool(
            self.builder
                .build_int_compare(predicate, lhs, rhs, name)
                .map_err(|error| self.llvm(position, error))?,
        ))
    }

    /// The test of a float divisor (`fdiv`, `ffloor_div`, `fmod`): `fcmp oeq`
    /// with zero, which a negative zero satisfies and a NaN does not, as
    /// `== 0.0` in the interpreter; a zero divisor takes an edge of its own
    /// that raises `code` through R7 and makes the error return.
    fn float_division(
        &mut self,
        divisor: FloatValue<'ctx>,
        code: ErrorCode,
        position: &str,
    ) -> Result<(), LoweringError> {
        let zero = self
            .builder
            .build_float_compare(FloatPredicate::OEQ, divisor, self.abi.f64.const_zero(), "")
            .map_err(|error| self.llvm(position, error))?;
        self.branch_on_condition(zero, code, position)
    }

    /// `feq`, `fne`, `flt`, `fle`, `fgt` or `fge` on two `double`s: the
    /// predicate is the ordered one the row names (slice R1d).
    fn float_compare(
        &mut self,
        predicate: FloatPredicate,
        lhs: FloatValue<'ctx>,
        rhs: FloatValue<'ctx>,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        Ok(Val::Bool(
            self.builder
                .build_float_compare(predicate, lhs, rhs, name)
                .map_err(|error| self.llvm(position, error))?,
        ))
    }

    /// `ipow` to an `int`: the wrapping power of the interpreter
    /// (`wrapping_pow_i64`), by squaring, every product wrapping. The
    /// exponent is a constant of at least 0 (V10), so the loop ends: the
    /// header holds the running result, the factor and the exponent that
    /// remains; the body multiplies the result by the factor when the lowest
    /// bit of the exponent is set, halves the exponent and squares the
    /// factor. An exponent of 0 is 1 without a loop.
    fn integer_power(
        &mut self,
        base: IntValue<'ctx>,
        exponent: i64,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let i64 = self.abi.i64;
        let one = i64.const_int(1, false);
        if exponent == 0 {
            return Ok(one);
        }
        let from = self
            .builder
            .get_insert_block()
            .expect("a block is being lowered");
        // The names first: the closure below holds `self` shared.
        let names = [
            self.fresh_name("pow.head."),
            self.fresh_name("pow.body."),
            self.fresh_name("pow.exit."),
            self.fresh_name("pow.result."),
            self.fresh_name("pow.factor."),
            self.fresh_name("pow.exponent."),
        ];
        let build = |error: BuilderError| self.llvm(position, error);
        let head = self.context.append_basic_block(self.value, &names[0]);
        let body = self.context.append_basic_block(self.value, &names[1]);
        let exit = self.context.append_basic_block(self.value, &names[2]);
        self.builder
            .build_unconditional_branch(head)
            .map_err(build)?;
        self.builder.position_at_end(head);
        let result = self.builder.build_phi(i64, &names[3]).map_err(build)?;
        let factor = self.builder.build_phi(i64, &names[4]).map_err(build)?;
        let remaining = self.builder.build_phi(i64, &names[5]).map_err(build)?;
        result.add_incoming(&[(&one, from)]);
        factor.add_incoming(&[(&base, from)]);
        remaining.add_incoming(&[(&i64.const_int(exponent as u64, false), from)]);
        let exponent_left = remaining.as_basic_value().into_int_value();
        let more = self
            .builder
            .build_int_compare(
                IntPredicate::NE,
                exponent_left,
                i64.const_zero(),
                "pow.more",
            )
            .map_err(build)?;
        self.builder
            .build_conditional_branch(more, body, exit)
            .map_err(build)?;
        self.builder.position_at_end(body);
        let current = result.as_basic_value().into_int_value();
        let squared_base = factor.as_basic_value().into_int_value();
        let lowest = self
            .builder
            .build_and(exponent_left, one, "pow.lowest")
            .map_err(build)?;
        let set = self
            .builder
            .build_int_compare(IntPredicate::NE, lowest, i64.const_zero(), "pow.set")
            .map_err(build)?;
        let product = self
            .builder
            .build_int_mul(current, squared_base, "pow.product")
            .map_err(build)?;
        let result_next = self
            .builder
            .build_select(set, product, current, "pow.result.next")
            .map_err(build)?
            .into_int_value();
        let halved = self
            .builder
            .build_right_shift(exponent_left, one, false, "pow.halved")
            .map_err(build)?;
        let squared = self
            .builder
            .build_int_mul(squared_base, squared_base, "pow.squared")
            .map_err(build)?;
        self.builder
            .build_unconditional_branch(head)
            .map_err(build)?;
        result.add_incoming(&[(&result_next, body)]);
        factor.add_incoming(&[(&squared, body)]);
        remaining.add_incoming(&[(&halved, body)]);
        self.builder.position_at_end(exit);
        Ok(result.as_basic_value().into_int_value())
    }

    /// `seq sne slt sle sgt sge` on two `str` operands (slice R1e): the
    /// lexicographic order of their UTF-8 bytes, `-1`, 0 or 1, as R17 defines
    /// it (a prefix is less than its extension), compared with 0. The rows
    /// raise nothing: no error edge and no test after anything.
    ///
    /// The verifier admits each operand as `str` or `dynamic` (AZ-0140): a
    /// `str` value is a static string, the borrowed pair of a literal or the
    /// box `AZVK_STR_STATIC` of a value that crossed an edge; a `dynamic` is
    /// a box the producer asserts to be a string box, static or managed. The
    /// path follows the types, which is what keeps the lowering sound for
    /// every module the verifier admits.
    ///
    /// Two static strings compare inline, with no service (ABI 3.4; decision
    /// (142) of the Director): `<`, `<=`, `>` and `>=` through
    /// [`Self::static_order`], which builds the order R17 returns from the
    /// byte lengths and `memcmp`, then one `icmp` against 0; `==` and `!=`
    /// through [`Self::static_equality`], which compares the lengths first
    /// and reads the bytes only when they are equal. R17 stays the reference
    /// semantics of the order and the service of an operand the lowering
    /// cannot prove static; a `str` operand is always a static string here,
    /// so this lowering no longer calls it.
    ///
    /// With a `dynamic` operand the lowering compares no byte and no length
    /// itself (M7): the two boxes, a literal taking its box `AZVK_STR_STATIC`,
    /// go to slots of the frame and R22, `azro_str_cmp`, receives their
    /// addresses, as R18 receives its operands. The service reads a managed
    /// string through its handle at the call, so a pause that moved the
    /// objects before it changes nothing, answers with the order of R17, and
    /// refuses a box of another kind with the code of a type error; the
    /// operation is again that order compared with 0, one `icmp`. No
    /// pre-check precedes the call (decision (143) of the Director).
    fn string_compare(
        &mut self,
        predicate: IntPredicate,
        lhs: &ValueId,
        rhs: &ValueId,
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        // Two `str` operands compare inline when both are static: a `str`
        // that may be a built string (AZ-0140, rule 7) is the box its caller
        // passed, whose payload is a handle and not an address (M7).
        let both_static = self.ty(lhs)? == Type::Str
            && self.ty(rhs)? == Type::Str
            && !self.plan.built.contains(lhs.as_str())
            && !self.plan.built.contains(rhs.as_str());
        if !both_static {
            let order = self.boxes_order(lhs, rhs, position)?;
            return self.compare(predicate, order, self.abi.i64.const_zero(), name, position);
        }
        let (left, left_len) = self.str_parts(self.value(lhs)?, position)?;
        let (right, right_len) = self.str_parts(self.value(rhs)?, position)?;
        match predicate {
            IntPredicate::EQ | IntPredicate::NE => self.static_equality(
                predicate,
                (left, left_len),
                (right, right_len),
                name,
                position,
            ),
            IntPredicate::SLT | IntPredicate::SLE | IntPredicate::SGT | IntPredicate::SGE => {
                let order = self.static_order(left, left_len, right, right_len, position)?;
                self.compare(predicate, order, self.abi.i64.const_zero(), name, position)
            }
            _ => Err(self.internal(
                position,
                "a comparison of two strings carries a predicate that is not one of the six",
            )),
        }
    }

    /// The lexicographic order of two static strings as R17 defines it,
    /// `-1`, 0 or 1 in an `i64`, built inline (ABI 3.4): `memcmp` on the
    /// shorter of the two byte lengths, whose sign is the order of the bytes
    /// where they differ, and otherwise the order of the lengths, since a
    /// proper prefix is less than its extension.
    fn static_order(
        &self,
        left: PointerValue<'ctx>,
        left_len: IntValue<'ctx>,
        right: PointerValue<'ctx>,
        right_len: IntValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let i64 = self.abi.i64;
        let zero = i64.const_zero();
        let one = i64.const_int(1, false);
        let minus_one = i64.const_int(u64::MAX, false);
        let build = |error: BuilderError| self.llvm(position, error);
        let left_shorter = self
            .builder
            .build_int_compare(IntPredicate::SLT, left_len, right_len, "str.len.lt")
            .map_err(build)?;
        let left_longer = self
            .builder
            .build_int_compare(IntPredicate::SGT, left_len, right_len, "str.len.gt")
            .map_err(build)?;
        // The shorter length: the bytes the two strings both have.
        let shorter = self
            .builder
            .build_select(left_shorter, left_len, right_len, "str.shorter")
            .map_err(build)?
            .into_int_value();
        let bytes = self.memcmp(left, right, shorter, position)?;
        let bytes_less = self
            .builder
            .build_int_compare(
                IntPredicate::SLT,
                bytes,
                self.abi.i32.const_zero(),
                "str.bytes.lt",
            )
            .map_err(build)?;
        let bytes_greater = self
            .builder
            .build_int_compare(
                IntPredicate::SGT,
                bytes,
                self.abi.i32.const_zero(),
                "str.bytes.gt",
            )
            .map_err(build)?;
        // The order of the lengths: -1, 0 or 1 as the left one is shorter,
        // equal or longer.
        let longer = self
            .builder
            .build_select(left_longer, one, zero, "str.len.longer")
            .map_err(build)?
            .into_int_value();
        let lengths_order = self
            .builder
            .build_select(left_shorter, minus_one, longer, "str.len.order")
            .map_err(build)?
            .into_int_value();
        // The order: that of the bytes where they differ, of the lengths
        // where they do not.
        let greater = self
            .builder
            .build_select(bytes_greater, one, lengths_order, "str.order.greater")
            .map_err(build)?
            .into_int_value();
        let order = self
            .builder
            .build_select(bytes_less, minus_one, greater, "str.order")
            .map_err(build)?;
        Ok(order.into_int_value())
    }

    /// `==` or `!=` on two static strings, inline (ABI 3.4): the byte lengths
    /// are compared first, and the bytes are read, with `memcmp` on their
    /// common length, only when the lengths are equal, since two byte
    /// sequences of different lengths are never equal. The comparison takes
    /// an edge of its own, to the block of the bytes or to the end block,
    /// where a `phi` holds the answer: the predicate applied to the result
    /// of `memcmp` against 0 when the lengths are equal, and otherwise the
    /// value for two strings of different lengths, `false` for `==` and
    /// `true` for `!=`.
    fn static_equality(
        &mut self,
        predicate: IntPredicate,
        left: (PointerValue<'ctx>, IntValue<'ctx>),
        right: (PointerValue<'ctx>, IntValue<'ctx>),
        name: &str,
        position: &str,
    ) -> Result<Val<'ctx>, LoweringError> {
        let (left, left_len) = left;
        let (right, right_len) = right;
        // The names first: the closure below holds `self` shared.
        let bytes_block_name = self.fresh_name("str.bytes.");
        let end_block_name = self.fresh_name("str.end.");
        let from = self
            .builder
            .get_insert_block()
            .expect("a block is being lowered");
        let build = |error: BuilderError| self.llvm(position, error);
        let bytes_block = self
            .context
            .append_basic_block(self.value, &bytes_block_name);
        let end_block = self.context.append_basic_block(self.value, &end_block_name);
        let same_len = self
            .builder
            .build_int_compare(IntPredicate::EQ, left_len, right_len, "str.len.eq")
            .map_err(build)?;
        self.builder
            .build_conditional_branch(same_len, bytes_block, end_block)
            .map_err(build)?;
        self.builder.position_at_end(bytes_block);
        // The lengths are equal: either is the common length.
        let bytes = self.memcmp(left, right, left_len, position)?;
        let same_bytes = self
            .builder
            .build_int_compare(predicate, bytes, self.abi.i32.const_zero(), "str.bytes.cmp")
            .map_err(build)?;
        self.builder
            .build_unconditional_branch(end_block)
            .map_err(build)?;
        self.builder.position_at_end(end_block);
        let answer = self.builder.build_phi(self.abi.i1, name).map_err(build)?;
        // Lengths that differ decide: the two strings are not equal.
        let unequal = self
            .abi
            .i1
            .const_int(u64::from(matches!(predicate, IntPredicate::NE)), false);
        answer.add_incoming(&[(&unequal, from), (&same_bytes, bytes_block)]);
        Ok(Val::Bool(answer.as_basic_value().into_int_value()))
    }

    /// `memcmp` on the first `len` bytes of two static strings: an `i32`
    /// that is negative, zero or positive as the first pair of bytes that
    /// differs, both read as unsigned, is less, equal or greater in `left`.
    /// A length of 0 reads nothing and gives 0.
    fn memcmp(
        &self,
        left: PointerValue<'ctx>,
        right: PointerValue<'ctx>,
        len: IntValue<'ctx>,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let call = self
            .builder
            .build_call(
                self.abi.memcmp,
                &[left.into(), right.into(), len.into()],
                "str.bytes",
            )
            .map_err(|error| self.llvm(position, error))?;
        match call.try_as_basic_value() {
            ValueKind::Basic(BasicValueEnum::IntValue(result)) => Ok(result),
            _ => Err(self.internal(position, "memcmp did not return its i32 result")),
        }
    }

    /// The order of two string boxes through R22 (AZ-0140): each operand as
    /// the box R18 admits (a literal boxed, a value that is a box already),
    /// stored to a slot of the entry block so that its address can be passed
    /// (4.3); the service answers with the order of the bytes, reading a
    /// managed operand through its handle.
    fn boxes_order(
        &mut self,
        lhs: &ValueId,
        rhs: &ValueId,
        position: &str,
    ) -> Result<IntValue<'ctx>, LoweringError> {
        let left = self.string_box(lhs, position)?;
        let right = self.string_box(rhs, position)?;
        let left_slot = self.entry_alloca(self.abi.value, "cmp.a.")?;
        let right_slot = self.entry_alloca(self.abi.value, "cmp.b.")?;
        self.builder
            .build_store(left_slot, left)
            .map_err(|error| self.llvm(position, error))?;
        self.builder
            .build_store(right_slot, right)
            .map_err(|error| self.llvm(position, error))?;
        let call = self
            .builder
            .build_call(
                self.abi.str_cmp_boxes,
                &[self.ctx().into(), left_slot.into(), right_slot.into()],
                "",
            )
            .map_err(|error| self.llvm(position, error))?;
        match call.try_as_basic_value() {
            ValueKind::Basic(BasicValueEnum::IntValue(order)) => Ok(order),
            _ => Err(self.internal(position, "azro_str_cmp did not return its i64 order")),
        }
    }

    /// The borrowed pair of a `str` operand (ABI 3.2): the address of its
    /// first byte and its byte length. A literal holds them; a `str` that
    /// crossed a block edge or a function boundary is the box
    /// `AZVK_STR_STATIC` (ABI 3.3), read here without a kind test: the
    /// verifier gave the operand the type `str`, and [`Self::string_compare`]
    /// admits this path for an operand the plan does not mark as possibly
    /// built, so only a static box carries it here (AZ-0140). The length is
    /// above the kind byte in `meta`, the address in `payload`.
    fn str_parts(
        &self,
        operand: Val<'ctx>,
        position: &str,
    ) -> Result<(PointerValue<'ctx>, IntValue<'ctx>), LoweringError> {
        let build = |error: BuilderError| self.llvm(position, error);
        let Val::Box(boxed) = operand else {
            return match operand {
                Val::Str { data, len } => Ok((data, len)),
                _ => Err(self.internal(
                    position,
                    "an operand is not a str where the verifier admitted str",
                )),
            };
        };
        let meta = self
            .builder
            .build_extract_value(boxed, 0, "")
            .map_err(build)?
            .into_int_value();
        let len = self
            .builder
            .build_right_shift(
                meta,
                self.abi.i64.const_int(abi::STR_STATIC_LEN_SHIFT, false),
                false,
                "",
            )
            .map_err(build)?;
        let address = self
            .builder
            .build_extract_value(boxed, 1, "")
            .map_err(build)?
            .into_int_value();
        let data = self
            .builder
            .build_int_to_ptr(
                address,
                self.context.ptr_type(inkwell::AddressSpace::default()),
                "",
            )
            .map_err(build)?;
        Ok((data, len))
    }

    fn lower_terminator(
        &mut self,
        terminator: &'f Terminator,
        position: &str,
        label: &str,
    ) -> Result<(), LoweringError> {
        let predecessor = self
            .builder
            .get_insert_block()
            .expect("a block is being lowered");
        match terminator {
            Terminator::Jump { target, args, .. } => {
                self.add_incoming(target, args, predecessor, position)?;
                self.builder
                    .build_unconditional_branch(self.blocks[target.as_str()])
                    .map_err(|error| self.llvm(position, error))?;
            }
            Terminator::Br {
                cond,
                then_edge,
                else_edge,
                ..
            } => {
                let condition = self.bool_value(cond, position)?;
                self.add_incoming(&then_edge.target, &then_edge.args, predecessor, position)?;
                self.add_incoming(&else_edge.target, &else_edge.args, predecessor, position)?;
                self.builder
                    .build_conditional_branch(
                        condition,
                        self.blocks[then_edge.target.as_str()],
                        self.blocks[else_edge.target.as_str()],
                    )
                    .map_err(|error| self.llvm(position, error))?;
            }
            Terminator::Ret {
                value: Some(value), ..
            } => {
                self.crosses_no_boundary(value, position)?;
                let lowered = self.value(value)?;
                // The dynamic entry returns the result as a box (4.1).
                let returned = if self.shape == Shape::Dynamic {
                    self.dynamic_result(lowered, position)?
                } else {
                    self.result_value(lowered, position)?
                };
                // D-C10 (AZ-0099, slice 4c): the box that leaves takes the
                // release of the handle it carries over to the caller, so the
                // slots its value may hold stay in place at this exit alone
                // when they hold that handle; the other ones are released
                // (AZ-0140, C1 of the review VERIFY-64). The error return
                // releases everything (A10).
                let transferred = self.sources(value);
                let certain = transferred.len() == 1 && self.carries_own_handle(value);
                let emptied = self.emptied_slots()?;
                self.return_value(Some(returned), position, &transferred, certain, &emptied)?;
            }
            Terminator::Ret { value: None, .. } => {
                let emptied = self.emptied_slots()?;
                if self.shape == Shape::Dynamic {
                    // RET-2: the end of a body without a value gives `null`.
                    let null = BasicValueEnum::StructValue(self.none_box());
                    self.return_value(Some(null), position, &BTreeSet::new(), true, &emptied)?
                } else {
                    self.return_value(None, position, &BTreeSet::new(), true, &emptied)?
                }
            }
            Terminator::RetErr => self.raising_terminator_return(position, "ret_err", label)?,
            Terminator::Raise { code, .. } => {
                let code_value = self.abi.i32.const_int(abi::error_code(*code) as u64, true);
                self.builder
                    .build_call(self.abi.raise, &[self.ctx().into(), code_value.into()], "")
                    .map_err(|error| self.llvm(position, error))?;
                self.raising_terminator_return(position, "raise", label)?
            }
            // `raise.err %c, %e` calls R43, `raise.value %v` calls R44 (AZ-0157):
            // the service stores the error, then the error edge follows.
            Terminator::RaiseErr { code, text, .. } => {
                let (Val::Int(code), Val::Box(text)) = (self.value(code)?, self.value(text)?)
                else {
                    return Err(self.internal(position, "raise.err takes an int and a box"));
                };
                let code = self
                    .builder
                    .build_int_truncate(code, self.abi.i32, "code")
                    .map_err(|error| self.llvm(position, error))?;
                let slot = self.entry_alloca(self.abi.value, "raise.err.text.")?;
                self.builder
                    .build_store(slot, text)
                    .map_err(|error| self.llvm(position, error))?;
                let service = self
                    .abi
                    .err_restore
                    .ok_or_else(|| self.internal(position, "R43 is not declared"))?;
                self.builder
                    .build_call(service, &[self.ctx().into(), code.into(), slot.into()], "")
                    .map_err(|error| self.llvm(position, error))?;
                self.raising_terminator_return(position, "raise.err", label)?
            }
            Terminator::RaiseValue { value, .. } => {
                let Val::Box(value) = self.value(value)? else {
                    return Err(self.internal(position, "raise.value takes a box"));
                };
                let slot = self.entry_alloca(self.abi.value, "raise.value.")?;
                self.builder
                    .build_store(slot, value)
                    .map_err(|error| self.llvm(position, error))?;
                let service = self
                    .abi
                    .err_raise_value
                    .ok_or_else(|| self.internal(position, "R44 is not declared"))?;
                self.builder
                    .build_call(service, &[self.ctx().into(), slot.into()], "")
                    .map_err(|error| self.llvm(position, error))?;
                self.raising_terminator_return(position, "raise.value", label)?
            }
            // `raise.type O %l, %r` calls R10 (AZ-0343): the type error of an
            // operation the compiler proved invalid for the kinds of its two
            // operand boxes, with the text of the retired interpreter. Both
            // boxes are stored to slots of the entry block so that their
            // addresses can be passed (4.3), as the concatenation stores its
            // operands; the operator travels as its code of 6.1. R10 never
            // returns `AZ_OK` (6.3: it always raises), so the status needs no
            // test against `AZ_OK`: the error return follows the call, as it
            // follows the `raise` of a code, and releases every handle the
            // function registered (rule M5). A unary operator passes no
            // right operand: a null pointer.
            Terminator::RaiseType { op, lhs, rhs, .. } => {
                let Val::Box(left) = self.value(lhs)? else {
                    return Err(self.internal(position, "raise.type takes a box"));
                };
                let right = match rhs {
                    Some(rhs) => {
                        let Val::Box(right) = self.value(rhs)? else {
                            return Err(self.internal(position, "raise.type takes two boxes"));
                        };
                        Some(right)
                    }
                    None => None,
                };
                let left_slot = self.box_slot(left, "raise.type.l.", position)?;
                let code = self.abi.i32.const_int(abi::operator_code(*op) as u64, true);
                let mut arguments: Vec<inkwell::values::BasicMetadataValueEnum<'ctx>> =
                    vec![self.ctx().into(), code.into(), left_slot.into()];
                match right {
                    Some(right) => {
                        let right_slot = self.box_slot(right, "raise.type.r.", position)?;
                        arguments.push(right_slot.into());
                    }
                    None => arguments.push(self.abi.ptr.const_null().into()),
                }
                let service = self
                    .abi
                    .err_type
                    .ok_or_else(|| self.internal(position, "R10 is not declared"))?;
                self.builder
                    .build_call(service, &arguments, "")
                    .map_err(|error| self.llvm(position, error))?;
                self.raising_terminator_return(position, "raise.type", label)?
            }
            Terminator::RaiseUndefined { .. } => {
                return Err(unsupported(
                    position,
                    terminator_text(terminator),
                    "R14 is not part of the minimal runtime of this slice",
                ));
            }
        }
        Ok(())
    }
}

/// The lowering of a function with an owner parameter, on the real prologue
/// (AZ-0147). No translated program has an owner parameter today: the
/// verifier (V12) and the ABI of a boundary refuse one before the lowering,
/// so the function is built in LLVM by hand and the lowering is driven
/// through `lower`; the day a parameter of `own<T, A>` is admitted at a
/// boundary, an integration test lowers a module instead.
#[cfg(all(test, feature = "llvm23-1"))]
mod owner_parameter_tests {
    use super::*;
    use crate::release_plan::{PlanFlag, PlanOwner, ReleasesAt};

    /// The line of `text` that holds `needle`.
    fn line(text: &str, needle: &str) -> usize {
        text.lines()
            .position(|line| line.contains(needle))
            .unwrap_or_else(|| panic!("no line holds {needle:?}:\n{text}"))
    }

    /// The name of the pointer operand of the line, after its last `ptr `.
    fn slot(text: &str, line: usize) -> &str {
        text.lines()
            .nth(line)
            .and_then(|line| line.trim().rsplit_once("ptr "))
            .map_or("", |(_, slot)| slot.trim_end_matches(','))
    }

    /// The lowered text of `fn f(p: own<int, 8>)` for a plan whose only drop
    /// flag carries `id`: it is set on entry and the exit releases `p` under
    /// it.
    fn lowered_with_flag(id: usize) -> String {
        let context = Context::create();
        let module = context.create_module("owner_parameter");
        let abi = Abi::declare(&context, &module);
        let builder = context.create_builder();
        // `fn f(p: own<int, 8>)`: the body releases nothing, the exit does.
        let ir = Function {
            name: azro_ir::FnName::from("f"),
            params: vec![azro_ir::Param {
                name: ValueId::from("p"),
                ty: Type::Own {
                    element: Box::new(Type::Int),
                    align: 8,
                },
            }],
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::Ret {
                    value: None,
                    loc: azro_ir::SourceLoc::new(3, 1),
                },
            }],
        };
        // The context pointer, then the parameter: the address of its block,
        // as R20 returns it. The parameters bind at index 1 (`lower_parameters`).
        let value = module.add_function(
            "f",
            Abi::fn_type(&abi.void, &[abi.ptr.into(), abi.ptr.into()], None),
            None,
        );
        value
            .get_nth_param(1)
            .expect("the parameter follows the context")
            .set_name("p");
        let functions = HashMap::new();
        let strings = HashMap::new();
        // The plan of the analysis of a parameter dead on every path but the
        // exit: its only flag is set on entry and the exit releases it
        // under that flag.
        let plan = ReleasePlan {
            owners: vec![PlanOwner {
                name: "p".to_owned(),
                element: Type::Int,
                align: 8,
                values: vec![ValueId::from("p")],
            }],
            flags: vec![PlanFlag {
                id,
                owner: "p".to_owned(),
            }],
            on_entry: vec![id],
            exits: vec![ReleasesAt {
                point: IrPoint {
                    block: "entry".to_owned(),
                    index: 0,
                },
                entries: vec![ReleaseEntry {
                    owner: "p".to_owned(),
                    element: Type::Int,
                    align: 8,
                    mode: Mode::IfFlag(id),
                    clears: vec![id],
                }],
            }],
            ..ReleasePlan::default()
        };
        // The module lowered holds the function alone; it lowers no call, so
        // the signatures of the module are never read.
        let ir_module = IrModule {
            classes: Vec::new(),
            name: "owner_parameter".to_owned(),
            slots: Vec::new(),
            functions: vec![ir.clone()],
        };
        let descriptors = HashMap::new();
        FunctionLowerer {
            context: &context,
            builder: &builder,
            abi: &abi,
            functions: &functions,
            strings: &strings,
            globals: &HashMap::new(),
            global_handles: &HashMap::new(),
            module: &ir_module,
            ir: &ir,
            value,
            prologue: None,
            values: HashMap::new(),
            types: HashMap::new(),
            blocks: HashMap::new(),
            phis: HashMap::new(),
            reachable: reachable_blocks(&ir),
            err_block: None,
            old_depth: None,
            entry_term: None,
            fresh: 0,
            plan: abi::string_plan(&ir),
            handle_slots: Vec::new(),
            handle_of: HashMap::new(),
            store_releases: None,
            binding_releases: None,
            temporary_releases: None,
            last_use_releases: None,
            release_plan: Some(plan),
            owner_slots: HashMap::new(),
            owner_of_value: HashMap::new(),
            flag_slots: Vec::new(),
            flag_of_id: HashMap::new(),
            shape: Shape::Static,
            descriptors: &descriptors,
            class_descriptors: &HashMap::new(),
        }
        .lower()
        .expect("the function lowers");
        let text = module.print_to_string().to_string();
        // The store of `1` follows the zero store of the same flag and
        // precedes the terminator of the prologue.
        let zero = line(&text, "store i8 0, ptr %flag.");
        let one = line(&text, "store i8 1, ptr %flag.");
        assert_eq!(slot(&text, zero), slot(&text, one), "{text}");
        assert!(zero < one, "{text}");
        assert!(one < line(&text, "br i1 %depth_over"), "{text}");
        // The incoming block is the first instruction of `body`.
        let body = line(&text, "body:");
        let store = line(&text, "store ptr %p, ptr %owner.");
        assert_eq!(store, body + 1, "{text}");
        // The release of the exit loads that slot, under the flag.
        let guard = line(&text, "load i8, ptr %flag.");
        let load = line(&text, "load ptr, ptr %owner.");
        let release = line(&text, "call void @azro_mem_block_release");
        assert!(store < guard && guard < load && load < release, "{text}");
        assert_eq!(slot(&text, store), slot(&text, load), "{text}");
        assert_eq!(slot(&text, one), slot(&text, guard), "{text}");
        text
    }

    #[test]
    fn an_owner_parameter_fills_its_slot_and_its_flag_is_set_on_entry() {
        // The analysis numbers its flags from 0 today; an id that is not the
        // index of the slot of its flag (AZ-0147, F3) must name that slot.
        for id in [0, 3] {
            lowered_with_flag(id);
        }
    }
}

/// The plan and the lowering agree on the blocks that lower (AZ-0145,
/// slice 2): the ladder of a function lies in its `err` block, which the
/// lowering creates when a reachable block raises and the plan admits when
/// the same predicate says so.
#[cfg(all(test, feature = "llvm23-1"))]
mod reachable_tests {
    use super::*;

    /// `fn f()` whose `entry` block holds `ops`, with an `err` block.
    fn function(ops: Vec<Op>) -> Function {
        Function {
            name: azro_ir::FnName::from("f"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![
                Block {
                    label: Label::from("entry"),
                    params: Vec::new(),
                    instrs: ops
                        .into_iter()
                        .map(|op| Instruction {
                            result: None,
                            ty: None,
                            op,
                            loc: azro_ir::SourceLoc::new(1, 1),
                        })
                        .collect(),
                    term: Terminator::Ret {
                        value: None,
                        loc: azro_ir::SourceLoc::new(2, 1),
                    },
                },
                Block {
                    label: Label::from("err"),
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: Terminator::RetErr,
                },
            ],
        }
    }

    #[test]
    fn the_plan_and_the_lowering_lower_the_same_error_block() {
        let value = ValueId::from("v");
        let raising = [
            function(vec![Op::Call {
                callee: azro_ir::FnName::from("g"),
                args: Vec::new(),
                catch: None,
            }]),
            function(vec![Op::MemBlockAlloc {
                value: value.clone(),
                align: 8,
            }]),
            function(vec![Op::Print {
                operand: value.clone(),
            }]),
            function(vec![Op::Binary {
                op: BinaryOp::IShl,
                lhs: value.clone(),
                rhs: value.clone(),
            }]),
        ];
        for function in &raising {
            let op = &function.blocks[0].instrs[0].op;
            assert!(reachable_blocks(function).contains("err"), "{op:?}");
            assert!(release_plan::reachable(function).contains("err"), "{op:?}");
        }
        let plain = function(vec![Op::ConstInt(1)]);
        assert!(!reachable_blocks(&plain).contains("err"));
        assert!(!release_plan::reachable(&plain).contains("err"));
    }
}
