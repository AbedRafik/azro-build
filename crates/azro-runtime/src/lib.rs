//! azro-runtime: the minimal runtime of the first AOT slice (AZ-0023).
//!
//! It implements the Runtime ABI version 1 of `docs/architecture/RUNTIME_ABI.md`
//! (AZ-0017) for the slice-0 subset the backend lowers: the thread state of
//! 5.2, the box of 3.3, the lifecycle services R1 and R2, the output services
//! R3 and R4, the integer services R5 and R6, the error path R7, R8 and R9,
//! and the process entry of 6.5. R10, the type error of an operation on two
//! operand boxes, is implemented since the dynamic concatenation (AZ-0343):
//! the string arm of its kind test concatenates through R18 and the other
//! arm raises the text of the retired interpreter through R10. R11 to R15
//! are not implemented: the lowering of this slice emits no call to them,
//! and a generated object that references one fails to link with an
//! undefined symbol. R16, the annotation check,
//! is implemented with the list (AZ-0099, slice 4b): the lowering calls it
//! before a read of a list by an index it cannot prove an `int`, so that the
//! recorded text `type error: expected int, got float` comes from the one
//! service that composes it. A compiled program prints an error of run time
//! as the retired interpreter did: one line on stderr, `error: <kind>: <text>`,
//! then the status 1 (R8; the decision (266) of the Director). R17, the
//! comparison of two static strings, is a service of the design (slice R1e):
//! 6.2 lists its prototype and 6.3 describes it. R18 and R19 are the services
//! of the managed string (AZ-0099, slice 3): the concatenation of two string
//! values, each a static string or a managed one, which builds the result on
//! the managed heap and roots it in a handle; and the release of a handle,
//! which generated code calls on every exit of a function (rule M5). R3
//! prints a managed string through its handle (rule M7). R22 compares two
//! string boxes, a static or a managed one each, through the same contract as
//! R17 (AZ-0140). R23 to R27 are the services of the list (AZ-0099, slice
//! 4b): a list built from element boxes on the managed heap behind a rooted
//! handle, its length, the read and the write of an element and the append,
//! which may grow the list; the read of a reference element roots it in a new
//! handle for the frame that called (the rule of the handle). R3 prints a
//! list as the retired interpreter did.
//!
//! R46 to R50 are the services of the class (AZ-0158; the decisions (448)
//! to (457)): a class is a managed object over a static class descriptor
//! ([`AzroClassDesc`]), created by R46 and held by a box of kind `AZVK_CLASS`
//! (11); an instance is a managed object laid out as the environment of a
//! closure over the reference of its class object and one element slot per
//! field, created by R47, which runs the constructor `__init__` through the
//! body of R13 with the instance as its first argument. R48 reads a field or
//! the function value of a method, R49 stores a field through the barrier,
//! and R50 calls a method through the body of R13. A missing attribute is
//! the new code 19 `AZ_ERR_ATTRIBUTE`, with the text of the retired
//! interpreter. R3 prints an instance as `<K instance>` and a class as
//! `<class K>`; R35 refuses an instance operand under `==` with the
//! interpreter's type error; R13 refuses a class box as not callable.
//!
//! R3 and R44 spell a value through one function, [`value_text`]: the print
//! writes its text and one line, and the `raise` of a value (R44) stores it
//! after `type error: `, so a value of any kind is raised in the words the
//! language prints it (AZ-0157). R51 builds the text of a value as a managed
//! string box, on the same spelling: the part of an interpolated string the
//! translation does not know to be a string (AZ-0161).
//!
//! Every `extern "C"` symbol is a service of 6.2 with its exact C name; no
//! Rust type crosses the boundary (7). R1 to R17 create no managed object;
//! the managed heap lives in [`heap`], which R1 starts, R2 stops, R18 is
//! the first service to allocate from and R23 and R27 allocate from too.
//!
//! R20 and R21 are the services of the explicit domain (decision D-05,
//! AZ-0145 slice 1): the allocation and the release of a block of host
//! memory, never of the managed heap. The Rust services of the domain live
//! in [`explicit`]; these two alone cross the boundary of generated code.

mod conversions;
mod dict_keys;
pub mod explicit;
pub mod heap;
mod start_trace;
mod strings;
pub use strings::{
    azro_str_find, azro_str_get, azro_str_len, azro_str_ord, azro_str_repeat, azro_str_slice,
    azro_str_split, azro_str_upper,
};

pub use conversions::{
    azro_int_chr, azro_int_hex, azro_str_parse_float, azro_str_parse_int, azro_type_name,
};
pub use dict_keys::azro_dict_keys;

use std::ffi::c_void;
use std::io::Write;
use std::ptr::NonNull;

use azro_diagnostics::RuntimeError;
use explicit::rooted::{ManagedRef, RootStructure, Rooted};
use heap::HeapError;

/// Major number of the ABI (`azro_abi_version_1 >> 16`), section 7.
pub const ABI_MAJOR_VERSION: i32 = 1;
/// Minor number of the ABI (`azro_abi_version_1 & 0xffff`), section 7. The
/// services R46 to R50 and the code 19 of the class (AZ-0158) are additions:
/// the marker takes a minor version (the decision (456)). The services R56
/// to R59 (AZ-0165) are additions too: the marker takes a second one, the
/// services R52 to R55 of a string (AZ-0164; the decisions (495) and (521)) a
/// third, and the methods of a string R60 to R62 (AZ-0171; the decision
/// (542)) a fourth, the code point of a string R63 (AZ-0325) a fifth, the
/// string of a code point and the hexadecimal of an int R64 and R65 (AZ-0342)
/// a sixth, and the type error of two operand boxes R10 (AZ-0343) a seventh,
/// and the dynamic binary operation R12 (AZ-0354) an eighth, and the dynamic
/// unary operation R11 and the truthiness of a box R15 (AZ-0360) a ninth, and
/// the number of collections R66 a tenth.
pub const ABI_MINOR_VERSION: i32 = 10;
/// `(major << 16) | minor`: the value of `azro_abi_version_1` and the
/// argument of R1.
pub const ABI_VERSION_1: i32 = (ABI_MAJOR_VERSION << 16) | ABI_MINOR_VERSION;

/// The version marker of section 7: `extern const int32_t azro_abi_version_1`.
#[allow(non_upper_case_globals)]
#[unsafe(no_mangle)]
pub static azro_abi_version_1: i32 = ABI_VERSION_1;

/// Box kinds of 3.3 that slice 0 produces or guards against.
pub mod kind {
    /// `AZVK_INVALID`: the all-zero box; never a value.
    pub const INVALID: u8 = 0;
    /// `AZVK_INT`.
    pub const INT: u8 = 1;
    /// `AZVK_FLOAT`.
    pub const FLOAT: u8 = 2;
    /// `AZVK_BOOL`.
    pub const BOOL: u8 = 3;
    /// `AZVK_STR_STATIC`.
    pub const STR_STATIC: u8 = 4;
    /// `AZVK_NONE`.
    pub const NONE: u8 = 5;
    /// `AZVK_FUNCTION`.
    pub const FUNCTION: u8 = 9;
    /// `AZVK_NATIVE_FUNCTION`.
    pub const NATIVE_FUNCTION: u8 = 10;
    /// `AZVK_REF` (3.3): a rooted handle (section 8, rule M1). Slice 0
    /// produces none; the `rooted<T>` wrapper of the explicit domain carries
    /// this kind.
    pub const REF: u8 = 16;
    /// `AZVK_LIST` (3.3): a rooted handle to a managed list, in `payload`,
    /// with nothing above the kind byte in `meta` (the box carries no
    /// length: D-C2). R23 produces it (AZ-0099, slice 4b), R3 prints it
    /// through its handle, R24 to R27 read and change the list through it,
    /// and R19 releases its handle on every exit of the function that built
    /// it. The number is also the kind of the list container, an object of
    /// the managed heap ([`heap`]).
    pub const LIST: u8 = 6;
    /// `AZVK_DICT` (3.3): a rooted handle to a managed dict. No box of this
    /// kind is produced; the number is reserved for the dict container, an
    /// object of the managed heap ([`heap`]), whose layout the heap defines.
    pub const DICT: u8 = 7;
    /// `AZVK_TUPLE` (3.3): a rooted handle to a managed tuple, in `payload`,
    /// with nothing above the kind byte. R45 produces it (AZ-0159), R24, R25
    /// and R33 read it as they read a list, R3 prints it through its handle,
    /// R35 refuses it with a type error, and R19 releases its handle on every
    /// exit of the function that built it. The number is also the kind of the
    /// tuple container, an object of the managed heap ([`heap`]) with the
    /// layout of a list container (the decision (440)).
    pub const TUPLE: u8 = 8;
    /// The kind of the storage object of a list: an internal kind of the
    /// managed heap ([`heap::object`]), which no box carries. The capacity is
    /// in the data bits of its header word.
    pub const LIST_STORAGE: u8 = 24;
    /// The kind of the storage object of a dict: an internal kind of the
    /// managed heap ([`heap::object`]), which no box carries. The capacity is
    /// in the data bits of its header word.
    pub const DICT_STORAGE: u8 = 25;
    /// The kind of the environment of a closure (AZ-0066, slice 2): an
    /// internal kind of the managed heap, which no box carries. A function
    /// box flagged [`FUNCTION_CLOSURE`] carries a handle to it. The count of
    /// its captured values is in the data bits of its header word.
    pub const ENVIRONMENT: u8 = 26;
    /// The flag of a function box that is a closure (AZ-0066, slice 2; ABI
    /// 3.3: bits 8 to 63 of `meta` are kind-specific): bit 8 of `meta`. The
    /// `payload` of such a box is a rooted handle to the environment object
    /// ([`ENVIRONMENT`]) of the closure, not the address of a descriptor; the
    /// environment names the static descriptor of the lifted function.
    pub const FUNCTION_CLOSURE: u64 = 1 << 8;
    /// `AZVK_STR` (3.3): a rooted handle to a managed string, in `payload`,
    /// and its byte length above the kind byte, in bits 8 to 63 of `meta`
    /// (as the box `AZVK_STR_STATIC` carries it). R18 produces it (the
    /// concatenation of two strings), R3 prints it, R18 concatenates it
    /// again, R22 compares it and R19 releases its handle on every exit of
    /// the function that built it; the string itself is an object of the
    /// managed heap ([`heap`]).
    pub const STR: u8 = 17;
    /// `AZVK_CLASS` (3.3): a rooted handle to a class object of the managed
    /// heap (AZ-0158; the decision (448)), in `payload`, with bits 8 to 63 of
    /// `meta` zero. R46 produces it, R47 reads the class it names to build an
    /// instance, and a module-level binding holds it through a global handle
    /// as it holds a list (AZ-0149). R13 refuses it as `` `class` is not
    /// callable ``. The number is also the kind of the class object, which
    /// names a static class descriptor ([`AzroClassDesc`]).
    pub const CLASS: u8 = 11;
    /// `AZVK_INSTANCE` (3.3): a rooted handle to an instance of the managed
    /// heap (AZ-0158), in `payload`, with bits 8 to 63 of `meta` zero. R47
    /// produces it, R48, R49 and R50 read and change it through the handle,
    /// R3 prints it as `<K instance>`, and R19 releases the handle of a frame
    /// on every exit. The number is also the kind of the instance object,
    /// whose layout is that of the environment of a closure over the
    /// reference of its class object and one element slot per field.
    pub const INSTANCE: u8 = 12;
}

/// Error codes of 6.1.
/// The operator codes of 6.1, `AZOP_*`: the `op` of R10 to R12, in the
/// numbering of the ABI's table (the variants of `BinOp` and `UnaryOp` of the
/// language, the comparisons after the arithmetic).
pub mod op {
    /// 1: `+`.
    pub const ADD: i32 = 1;
    /// 2: `-`.
    pub const SUB: i32 = 2;
    /// 3: `*`.
    pub const MUL: i32 = 3;
    /// 4: `/`.
    pub const DIV: i32 = 4;
    /// 5: `//`.
    pub const FLOORDIV: i32 = 5;
    /// 6: `%`.
    pub const MOD: i32 = 6;
    /// 7: `**`.
    pub const POW: i32 = 7;
    /// 8: `==`.
    pub const EQ: i32 = 8;
    /// 9: `!=`.
    pub const NE: i32 = 9;
    /// 10: `<`.
    pub const LT: i32 = 10;
    /// 11: `<=`.
    pub const LE: i32 = 11;
    /// 12: `>`.
    pub const GT: i32 = 12;
    /// 13: `>=`.
    pub const GE: i32 = 13;
    /// 14: `&`.
    pub const BITAND: i32 = 14;
    /// 15: `|`.
    pub const BITOR: i32 = 15;
    /// 16: `^`.
    pub const BITXOR: i32 = 16;
    /// 17: `<<`.
    pub const SHL: i32 = 17;
    /// 18: `>>`.
    pub const SHR: i32 = 18;
    /// 19: `in`.
    pub const IN: i32 = 19;
    /// 20: `not in`.
    pub const NOT_IN: i32 = 20;
    /// 21: `is`.
    pub const IS: i32 = 21;
    /// 22: `is not`.
    pub const IS_NOT: i32 = 22;
    /// 23: unary `-`.
    pub const NEG: i32 = 23;
    /// 24: `not`.
    pub const NOT: i32 = 24;
    /// 25: `~`.
    pub const BITNOT: i32 = 25;
}

pub mod err {
    /// `AZ_OK`: the status of a successful service.
    pub const OK: i32 = 0;
    /// 1: `arithmetic error: division by zero`.
    pub const DIV_BY_ZERO: i32 = 1;
    /// 2: `arithmetic error: integer division overflow`.
    pub const INT_DIV_OVERFLOW: i32 = 2;
    /// 3: `arithmetic error: modulo by zero`.
    pub const MOD_BY_ZERO: i32 = 3;
    /// 4: `arithmetic error: integer modulo overflow`.
    pub const INT_MOD_OVERFLOW: i32 = 4;
    /// 5: `stack overflow: max depth <max>`.
    pub const STACK_OVERFLOW: i32 = 5;
    /// 6: `operation failed: failed writing to stdout: <message>`.
    pub const OUTPUT: i32 = 6;
    /// 7: `internal error: <detail>`.
    pub const INTERNAL: i32 = 7;
    /// 8: `type error: <detail>` (6.1). R16 records it for the index of a
    /// list that is not an `int`, and R22 for a box of a kind that is not a
    /// string, a call the lowering never emits (the plan admits string boxes
    /// alone): both through the display of the diagnostic, with its kind, as
    /// the retired interpreter printed it (the decision (266) of the
    /// Director).
    pub const TYPE: i32 = 8;
    /// 9: `value error: <detail>` (6.1). R35 records it for a comparison
    /// of two values nested deeper than the limit of the heap, where the
    /// walk of their containers would not end (AZ-0099, slice 4e).
    pub const VALUE: i32 = 9;
    /// 10: ``name `<name>` is not defined `` (6.1): the read of a
    /// module-level binding before the module body stores it (AZ-0149). R41
    /// raises it with the name of the binding; R7, which receives a code
    /// alone, composes no text for it.
    pub const UNDEFINED_NAME: i32 = 10;
    /// 13: `size limit exceeded: <limit>` (6.1). R18 raises it for a string
    /// longer than 10,000,000 characters (3.2); the explicit domain raises it
    /// for a size that overflows.
    pub const SIZE_LIMIT: i32 = 13;
    /// 14: `unsupported in slice 0: <detail>` (6.1); the managed heap raises
    /// it on a target that has no collector, with the text `unsupported on
    /// this target: <detail>`.
    pub const UNSUPPORTED: i32 = 14;
    /// 15: `memory error: out of memory`: the managed heap cannot hold a
    /// request; a request larger than the heap is refused before any
    /// collection, any other after the collection the heap ran for it.
    pub const OUT_OF_MEMORY: i32 = 15;
    /// 16: `configuration error: <detail>` (6.1; decision (116) of the
    /// Director): an error of the start that comes from the environment of
    /// the program. R1 ends the process with it for a value of
    /// `AZRO_HEAP_BYTES` outside its contract ([`heap::HeapSizeError`]); no
    /// thread state carries the code, since no state exists yet.
    pub const CONFIG: i32 = 16;
    /// 17: `index out of range: <index>, length <len>` (6.1; decision (157)
    /// of the Director, AZ-0099 slice 4b): the index as written, negative or
    /// not, and the length of the list. Raised by R25 and R26 when the index
    /// names no element of the list; the text is that of the retired
    /// interpreter.
    pub const INDEX: i32 = 17;
    /// 18: ``key not found: `<key>` `` (6.1; decision (157)): raised by the
    /// service that reads a dict by a key (R30, the slice 4d of AZ-0099);
    /// the code and its text exist since the slice 4b.
    pub const KEY: i32 = 18;
    /// 11: `` `<type>` is not callable `` (6.1): R13 for a callee box that is
    /// no function, and R38 for a callback that is no function, raised before
    /// any element is read (AZ-0066, slice 1).
    pub const NOT_CALLABLE: i32 = 11;
    /// 12: `wrong number of arguments: expected <p>, got <n>` (6.1): R13
    /// when the arguments of a call through a value do not match the
    /// parameters of the function (AZ-0066, slice 1), and R47 when a class
    /// without `__init__` receives an argument.
    pub const WRONG_ARG_COUNT: i32 = 12;
    /// 19: ``attribute `<name>` not found on `<class or kind>` `` (6.1; the
    /// decision (450), AZ-0158): raised by R48 for a name that is neither an
    /// assigned field nor a method of the class of the instance, by R49 for
    /// a name outside the shape of the class and by R50 for a name that is no
    /// method; on a box of another kind the text names the kind. The text is
    /// that of the retired interpreter.
    pub const ATTRIBUTE: i32 = 19;
}

/// The default `max_call_depth` (5.2): 1000 nested calls.
pub const DEFAULT_MAX_CALL_DEPTH: u64 = 1000;
/// The stack of the program thread (Q11): 64 MiB, as the CLI gives the
/// interpreter thread.
#[cfg(not(test))]
const PROGRAM_STACK_BYTES: usize = 64 * 1024 * 1024;
/// The text of R8 is cut at this many characters, as the CLI cuts its errors.
const ERROR_TEXT_MAX_CHARS: usize = 4096;

/// The 16-byte box of 3.3: the kind in bits 0 to 7 of `meta`, the kind's
/// data in the rest of `meta` and in `payload`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AzroValue {
    /// The kind byte and its kind-specific bits.
    pub meta: u64,
    /// The payload fixed by the kind.
    pub payload: u64,
}

impl AzroValue {
    /// The kind byte of the box.
    pub const fn kind(&self) -> u8 {
        self.meta as u8
    }
}

/// `azro_kwarg_t` of 4.4, by its size and alignment only.
#[repr(C)]
pub struct AzroKwarg {
    /// The name of the parameter, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
    /// The value passed.
    pub value: AzroValue,
}

/// `azro_param_t` of 4.4, by its size and alignment only.
#[repr(C)]
pub struct AzroParam {
    /// The name of the parameter, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
    /// 1 when the parameter has a default.
    pub has_default: u8,
    /// Zero.
    pub reserved: [u8; 7],
}

/// The dynamic entry of 4.1, as a plain address.
pub type AzroEntry = unsafe extern "C" fn(
    *mut AzroThread,
    u64,
    *const AzroValue,
    u64,
    *const AzroKwarg,
) -> AzroValue;

/// `azro_fn_desc_t` of 4.4: a static function descriptor.
#[repr(C)]
pub struct AzroFnDesc {
    /// The name of the function, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
    /// The number of declared parameters.
    pub param_count: u64,
    /// The parameters, in source order; null when there are none.
    pub params: *const AzroParam,
    /// The dynamic entry, or an entry of the runtime.
    pub entry: Option<AzroEntry>,
    /// Zero in version 1.
    pub env: *mut c_void,
}

/// `azro_class_field_t`: the name of one field of a class, in static storage.
#[repr(C)]
pub struct AzroClassField {
    /// The name of the field, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
}

/// `azro_class_method_t`: one method of a class, by name and by the static
/// descriptor of its function.
#[repr(C)]
pub struct AzroClassMethod {
    /// The name of the method, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
    /// The static descriptor of the function of the method (4.4): its first
    /// parameter receives the instance.
    pub descriptor: *const AzroFnDesc,
}

/// `azro_class_desc_t`: a static class descriptor, emitted by the lowering
/// into the executable for each class of the module (AZ-0158). A class object
/// of the managed heap names one ([`kind::CLASS`]), and the services R47 to
/// R50 read the fields and the methods of a class here. The fields are in
/// shape order: the slot of a field keeps its index in every subclass. The
/// method table is flat: the methods of the class replace those of its base
/// of the same name, and the others follow, so no service walks a chain.
#[repr(C)]
pub struct AzroClassDesc {
    /// The name of the class, in static storage.
    pub name: *const u8,
    /// Its byte length.
    pub name_len: u64,
    /// The number of fields of the class.
    pub field_count: u64,
    /// The fields, in shape order; null when there are none.
    pub fields: *const AzroClassField,
    /// The number of methods of the class, those of its base included.
    pub method_count: u64,
    /// The methods; null when there are none.
    pub methods: *const AzroClassMethod,
}

/// The thread state of 5.2, layout fixed for major version 1: the three
/// fields generated code reads or writes at offsets 0, 8 and 16, then the
/// detail of the pending error, which generated code never reads (M6).
#[repr(C)]
pub struct AzroThread {
    /// Offset 0: an `AZ_ERR_*` code, or 0 when no error is pending.
    pub pending_error: i32,
    /// Offset 4: zero.
    pub reserved: u32,
    /// Offset 8: generated function bodies active on this thread.
    pub call_depth: u64,
    /// Offset 16: the limit, 1000 by default.
    pub max_call_depth: u64,
    /// Beyond offset 24: the text R8 prints for the pending error.
    text: String,
    /// Appended after the text (M6: the thread state grows at the end): the
    /// root structure the `rooted<T>` handles name and the collector scans.
    roots: RootStructure,
    /// Appended after the roots (M6): the mutator context of the managed heap,
    /// once R1 has bound this thread; `None` before, on a target that has no
    /// heap, and again once [`AzroThread::take_mutator`] took it at R2.
    #[cfg(all(unix, feature = "managed-heap"))]
    mutator: Option<Box<heap::MutatorContext>>,
    /// Set when [`AzroThread::take_mutator`] took the context: the state was
    /// unbound, the ABI invalidates it at R2, and a rebinding is refused by
    /// name (AZ-0206).
    #[cfg(all(unix, feature = "managed-heap"))]
    unbound: bool,
}

impl AzroThread {
    /// A thread state with `pending_error` 0, `call_depth` 0 and the default
    /// limit: what R1 hands out.
    #[must_use]
    pub fn new(max_call_depth: u64) -> Self {
        Self {
            pending_error: 0,
            reserved: 0,
            call_depth: 0,
            max_call_depth,
            text: String::new(),
            roots: RootStructure::new(),
            #[cfg(all(unix, feature = "managed-heap"))]
            mutator: None,
            #[cfg(all(unix, feature = "managed-heap"))]
            unbound: false,
        }
    }

    /// The root structure of this thread (M1, M6): the slots the handles of
    /// kind `AZVK_REF` name, for the scan of the collector.
    #[must_use]
    pub fn roots(&self) -> &RootStructure {
        &self.roots
    }

    /// The root structure of this thread, for the services of the explicit
    /// domain.
    pub fn roots_mut(&mut self) -> &mut RootStructure {
        &mut self.roots
    }

    /// Installs the mutator context of the managed heap on this thread, when
    /// the heap binds it.
    #[cfg(all(unix, feature = "managed-heap"))]
    pub(crate) fn set_mutator(&mut self, mutator: Box<heap::MutatorContext>) {
        self.mutator = Some(mutator);
    }

    /// Takes the mutator context off this state, as [`heap::unbind`] does
    /// (AZ-0206): the one place the context leaves the state. From then on the
    /// state serves nothing, and a rebinding is refused by name: the ABI
    /// invalidates a thread state at R2. `None` when the state holds no
    /// context, and then nothing is marked: the unbinding of a state that was
    /// never bound leaves it as it is.
    #[cfg(all(unix, feature = "managed-heap"))]
    pub(crate) fn take_mutator(&mut self) -> Option<Box<heap::MutatorContext>> {
        let taken = self.mutator.take();
        self.unbound |= taken.is_some();
        taken
    }

    /// Whether this state was unbound (AZ-0206).
    #[cfg(all(unix, feature = "managed-heap"))]
    pub(crate) fn was_unbound(&self) -> bool {
        self.unbound
    }

    /// The mutator context of this thread, while it is bound to the heap.
    #[cfg(all(unix, feature = "managed-heap"))]
    pub(crate) fn mutator_mut(&mut self) -> Option<&mut heap::MutatorContext> {
        self.mutator.as_deref_mut()
    }
}

impl Drop for AzroThread {
    /// A bound state that is dropped without its R2 unbinds itself (AZ-0205):
    /// its buffers reach the collector before its context is freed, and its
    /// entry is marked, so that it holds no pause. R2 unbinds before the drop
    /// and finds nothing here. Without this, the marking at the end of the
    /// thread (the drop of `HELD` in `heap/state.rs`) would let the next pause
    /// proceed without the remembered-set entries of the dropped state, which
    /// are flushed only with its context.
    fn drop(&mut self) {
        heap::unbind(self);
    }
}

unsafe extern "C" {
    /// The one export of the generated object (4.2, 6.5): `void azro_program_main(ptr)`.
    fn azro_program_main(ctx: *mut c_void);
}

/// The text of an error detail (6.1): `internal error: <detail>`.
fn internal(detail: std::fmt::Arguments<'_>) -> String {
    format!("internal error: {detail}")
}

/// Stores the code and the text R8 prints, and returns the code (6.1: a
/// failing service stores its code, then returns it).
fn set_error(ctx: *mut AzroThread, code: i32, text: String) -> i32 {
    unsafe {
        (*ctx).pending_error = code;
        (*ctx).text = text;
    }
    code
}

/// The arithmetic texts of codes 1 to 4, from the interpreter's messages.
fn arithmetic(code: i32) -> String {
    let msg = match code {
        err::DIV_BY_ZERO => "division by zero",
        err::INT_DIV_OVERFLOW => "integer division overflow",
        err::MOD_BY_ZERO => "modulo by zero",
        err::INT_MOD_OVERFLOW => "integer modulo overflow",
        _ => "unknown arithmetic error",
    };
    RuntimeError::ArithmeticError { msg: msg.into() }.to_string()
}

/// The text R8 prints for a code R7 may raise (codes 1 to 7, 6.1), or `None`
/// when the code is unknown to R7 (codes 8 to 16 and anything else: their
/// detail is composed only by the service that raises them).
fn raised_text(code: i32, max_call_depth: u64) -> Option<String> {
    Some(match code {
        err::DIV_BY_ZERO | err::INT_DIV_OVERFLOW | err::MOD_BY_ZERO | err::INT_MOD_OVERFLOW => {
            arithmetic(code)
        }
        err::STACK_OVERFLOW => RuntimeError::StackOverflow {
            max: max_call_depth as usize,
        }
        .to_string(),
        err::OUTPUT => RuntimeError::OperationFailed {
            msg: "failed writing to stdout: raised by generated code".into(),
        }
        .to_string(),
        err::INTERNAL => internal(format_args!("raised by generated code")),
        _ => return None,
    })
}

/// The sanitising of the command line (cli:53-54, `sanitize_terminal_text`):
/// control characters and the bidirectional marks are dropped.
fn sanitize_terminal_text(value: &str, max_chars: usize) -> String {
    value
        .chars()
        .filter(|character| {
            !character.is_control()
                && !matches!(
                    *character,
                    '\u{061c}'
                        | '\u{200e}'
                        | '\u{200f}'
                        | '\u{202a}'
                        | '\u{202b}'
                        | '\u{202c}'
                        | '\u{202d}'
                        | '\u{202e}'
                        | '\u{2066}'
                        | '\u{2067}'
                        | '\u{2068}'
                        | '\u{2069}'
                        | '\u{feff}'
                )
        })
        .take(max_chars)
        .collect()
}

/// A line to stderr in plain text, as R8 and R1 write theirs: no printing
/// macro, the result ignored.
fn write_stderr_line(line: &str) {
    let mut stderr = std::io::stderr();
    let _ = stderr.write_all(line.as_bytes());
    let _ = stderr.flush();
}

/// The exit path of a runtime failure: one line `error: azro runtime:
/// <detail>`, status 1 (R1, 4.2).
fn runtime_fatal(detail: std::fmt::Arguments<'_>) -> ! {
    write_stderr_line(&format!("error: azro runtime: {detail}\n"));
    let _ = std::io::stdout().flush();
    std::process::exit(1);
}

/// The text of the code 16, `AZ_ERR_CONFIG` (6.1): `configuration error:
/// <detail>`, as R8 prints a pending code.
fn configuration(detail: std::fmt::Arguments<'_>) -> String {
    format!("configuration error: {detail}")
}

/// The exit path of an error of the configuration at the start (R1, code 16):
/// one line `error: configuration error: <detail>`, the line of that code,
/// and the status 16, which is the code itself: no thread state exists to
/// carry it.
fn configuration_fatal(detail: std::fmt::Arguments<'_>) -> ! {
    write_stderr_line(&format!("error: {}\n", configuration(detail)));
    let _ = std::io::stdout().flush();
    std::process::exit(err::CONFIG);
}

/// The quotient and remainder of floor division, as the interpreter computes
/// them (interp:938-946); `None` for a zero divisor or the smallest `i64`
/// with -1.
fn floor_div_rem_i64(dividend: i64, divisor: i64) -> Option<(i64, i64)> {
    let quotient = dividend.checked_div(divisor)?;
    let remainder = dividend.checked_rem(divisor)?;
    if remainder != 0 && (remainder < 0) != (divisor < 0) {
        Some((quotient.checked_sub(1)?, remainder.checked_add(divisor)?))
    } else {
        Some((quotient, remainder))
    }
}

/// The text of a value, as the interpreter's `print` formats it (PRN-3,
/// interp:174-193).
pub(crate) fn format_box(value: &AzroValue) -> Result<Vec<u8>, String> {
    let kind = value.kind();
    if kind == kind::INT {
        return Ok((value.payload as i64).to_string().into_bytes());
    }
    if kind == kind::FLOAT {
        let number = f64::from_bits(value.payload);
        let text = if number.is_nan() {
            "nan".to_owned()
        } else if number.is_infinite() {
            format!("{}inf", if number < 0.0 { "-" } else { "" })
        } else if number.fract() == 0.0 {
            format!("{number:.1}")
        } else {
            format!("{number}")
        };
        return Ok(text.into_bytes());
    }
    if kind == kind::BOOL {
        return match value.payload {
            0 => Ok(b"false".to_vec()),
            1 => Ok(b"true".to_vec()),
            other => Err(format!("bool box with payload {other}")),
        };
    }
    if kind == kind::NONE {
        return Ok(b"null".to_vec());
    }
    if kind == kind::STR_STATIC {
        let len = (value.meta >> 8) as usize;
        // SAFETY: the bytes of a slice-0 string live in the executable's
        // static storage for the whole process (3.2) and are borrowed here.
        let bytes = unsafe { std::slice::from_raw_parts(value.payload as *const u8, len) };
        return Ok(bytes.to_vec());
    }
    if kind == kind::FUNCTION || kind == kind::NATIVE_FUNCTION {
        // A null payload names no descriptor (as R13 refuses a function box
        // whose descriptor is null): read as a pointer it would be a wild
        // read, so the box is refused here by its kind.
        if value.payload == 0 {
            return Err(format!("function box with kind {kind} names no descriptor"));
        }
        // SAFETY: the payload is the address of a static descriptor (4.4).
        let (name, len) = unsafe {
            let descriptor = &*(value.payload as *const AzroFnDesc);
            (descriptor.name, descriptor.name_len as usize)
        };
        if name.is_null() {
            return Err(format!("function box with kind {kind} has no name"));
        }
        // SAFETY: the name lives in static storage for the whole process (4.3).
        let name = unsafe { std::slice::from_raw_parts(name, len) };
        let prefix = if kind == kind::FUNCTION {
            "<function "
        } else {
            "<builtin function "
        };
        return Ok(format!("{prefix}{}>", String::from_utf8_lossy(name)).into_bytes());
    }
    Err(format!("invalid box kind {kind}"))
}

/// Writes bytes to stdout and flushes; on a write error, the pending text of
/// code 6 (decision 6).
fn write_stdout(ctx: *mut AzroThread, bytes: &[u8]) -> i32 {
    let mut stdout = std::io::stdout();
    let result = stdout.write_all(bytes).and_then(|()| stdout.flush());
    match result {
        Ok(()) => err::OK,
        Err(error) => set_error(
            ctx,
            err::OUTPUT,
            RuntimeError::OperationFailed {
                msg: format!("failed writing to stdout: {error}"),
            }
            .to_string(),
        ),
    }
}

/// Runs a service body so that a Rust panic does not cross the service (4.2):
/// the panic is caught, recorded as `AZ_ERR_INTERNAL` and returned.
fn guarded(ctx: *mut AzroThread, service: &str, body: impl FnOnce() -> i32) -> i32 {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)) {
        Ok(status) => status,
        Err(_) => panicked(ctx, service),
    }
}

/// Records, as code 7 with the name of `service`, a panic caught in it (4.2).
fn panicked(ctx: *mut AzroThread, service: &str) -> i32 {
    set_error(
        ctx,
        err::INTERNAL,
        internal(format_args!("panic in {service}")),
    )
}

/// R1: `azro_thread_t* azro_rt_init(int32_t abi_version)`.
///
/// A value of `AZRO_HEAP_BYTES` outside its contract ends the process with
/// the code 16, `AZ_ERR_CONFIG`: one line `error: configuration error:
/// <detail>` and the status 16, which is the code (no thread state exists
/// to carry it).
///
/// The managed heap of a process starts once (AZ-0179): a start after the
/// shutdown of the heap is refused at once by name, the refusal is recorded
/// in the thread state by [`start_heap`], and R1 ends the process with its
/// line naming it and the status 1.
///
/// # Safety
///
/// Called once per host thread before any other service; the returned pointer
/// stays valid until R2 on the same thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_init(abi_version: i32) -> *mut AzroThread {
    let major = abi_version >> 16;
    let minor = abi_version & 0xffff;
    if abi_version < 0 || major != ABI_MAJOR_VERSION || minor > ABI_MINOR_VERSION {
        runtime_fatal(format_args!(
            "unsupported ABI version {abi_version}; this runtime provides \
             {ABI_MAJOR_VERSION}.{ABI_MINOR_VERSION}"
        ));
    }
    #[cfg(unix)]
    // SAFETY: `signal` is a plain libc call with documented arguments.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
    // The size of the heap comes from the environment of the program, which
    // R1 alone reads (6.1), before the heap exists. A value outside the
    // contract ends the start here with the code 16, `AZ_ERR_CONFIG` (an
    // error of the configuration; decision (116)): one line that names the
    // variable and the value, and the status 16. The value is cut and
    // sanitised like the text of R8, since it is not the runtime's.
    let heap_bytes = match std::env::var_os(heap::HEAP_BYTES_ENV) {
        None => heap::DEFAULT_HEAP_BYTES,
        Some(value) => {
            let value = value.to_string_lossy();
            match heap::parse_heap_bytes(&value) {
                Ok(bytes) => bytes,
                Err(error) => configuration_fatal(format_args!(
                    "{}={}: {}",
                    heap::HEAP_BYTES_ENV,
                    sanitize_terminal_text(&value, 64),
                    error.text()
                )),
            }
        }
    };
    start_trace::mark("env parsed");
    // The state is boxed before the heap binds the thread: the collector
    // knows a mutator thread by the address of its state, which must not
    // move until R2.
    let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
    // On a target that has no collector the heap fails closed and the program
    // runs without it: the entries that need a heap refuse, the lifecycle
    // does not fail the start.
    if let Err(error) = start_heap(&mut ctx, heap_bytes)
        && error != heap::HeapError::UnsupportedTarget
    {
        runtime_fatal(format_args!(
            "cannot start the managed heap: {}",
            error.text()
        ));
    }
    Box::into_raw(ctx)
}

/// Starts the managed heap of `heap_bytes` and binds the thread of `ctx` to
/// it, as R1 does. A refusal is recorded in the thread state, as every failing
/// entry of the heap records its code and text (6.1): a start after the
/// shutdown is refused at once by name, and the thread state carries that
/// error, not the generic answer of the binding that used to follow a start
/// answered `Ok` (AZ-0179). A target without a collector is not a refusal of
/// the start: its error is returned and recorded nowhere.
pub(crate) fn start_heap(ctx: &mut AzroThread, heap_bytes: usize) -> Result<(), heap::HeapError> {
    let outcome = heap::initialize(heap_bytes).and_then(|()| heap::bind(ctx));
    if let Err(error) = &outcome
        && !matches!(error, heap::HeapError::UnsupportedTarget)
    {
        set_error(ctx, error.code(), error.text());
    }
    outcome
}

/// R2: `void azro_rt_shutdown(azro_thread_t* ctx)`.
///
/// # Safety
///
/// `ctx` is a pointer R1 returned and is invalid after the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_shutdown(ctx: *mut AzroThread) {
    if ctx.is_null() {
        return;
    }
    let _ = std::io::stdout().flush();
    // The mutator ends before the workers stop, and the workers stop before
    // the state is freed: a worker may still reach a mutator until it exits.
    // SAFETY: `ctx` is the pointer R1 returned; it is used for the last time
    // by the two calls below.
    unsafe {
        heap::unbind(&mut *ctx);
        start_trace::mark("unbound");
        if let Err(error) = heap::shutdown() {
            runtime_fatal(format_args!(
                "cannot stop the managed heap: {}",
                error.text()
            ));
        }
        start_trace::mark("heap shutdown done");
        drop(Box::from_raw(ctx));
    }
}

/// R3: `azro_status_t azro_io_print_value(azro_thread_t* ctx, const azro_value_t* value)`.
///
/// Writes the value to stdout as the language prints it, through
/// [`value_text`], then one line (PRN-3). A box the runtime cannot spell is
/// `AZ_ERR_INTERNAL`: a box of a kind the language has no value of, or one
/// whose handle names no live object, because the compiler released a handle
/// it still prints or built the box itself (M7).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `value` points to a box
/// borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_io_print_value(ctx: *mut AzroThread, value: *const AzroValue) -> i32 {
    guarded(ctx, "azro_io_print_value", || {
        // SAFETY: `value` is borrowed, non-null and aligned for the call.
        let Some(box_) = (unsafe { value.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_io_print_value received an invalid box of kind 0"
                )),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime (the contract
        // of R3).
        match value_text(unsafe { &mut *ctx }, box_) {
            Ok(mut text) => {
                // PRN-3: print writes the value and a line, as the interpreter does.
                text.push(b'\n');
                write_stdout(ctx, &text)
            }
            Err(error) => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_io_print_value received {}",
                    unspellable(box_, &error)
                )),
            ),
        }
    })
}

/// The text of the box `value` as the language prints it, without the line:
/// the one spelling of a value, shared by the print (R3), the `raise` of a
/// value (R44) and every service that names a value in a text. A box of a
/// kind that carries a handle is read through the managed heap, by the
/// runtime alone (M7): a managed string by its bytes; a list, a dict or a
/// tuple as the retired interpreter formatted them, each element as a nested
/// value; a closure (a function box flagged [`kind::FUNCTION_CLOSURE`]) by
/// the name in the static descriptor its environment names; an instance as
/// `<K instance>` and a class as `<class K>`, `K` read from the static class
/// descriptor the class object names. Any other box is spelled by
/// [`format_box`]. [`reads_the_heap`] names the kinds that come to the heap.
///
/// Nothing here allocates on the managed heap and nothing collects (M2, M3):
/// the text is built in host memory, and a reference read through a handle
/// identifies its object for the whole call. The error is the refusal of the
/// heap for a handle it cannot read, which the heap records in the thread
/// state as every entry does, or the detail of a box no arm spells; the
/// service that called composes its own internal error from it through
/// [`unspellable`].
pub(crate) fn value_text(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    match value.kind() {
        kind::STR => heap::with_string_handle(ctx, value.payload, <[u8]>::to_vec),
        kind::LIST => format_list_box(ctx, value),
        kind::DICT => format_dict_box(ctx, value),
        kind::TUPLE => format_tuple_box(ctx, value),
        // A closure names its descriptor through its environment (AZ-0066,
        // slice 2): the handle of the box is read by the runtime alone (M7).
        kind::FUNCTION if value.meta & kind::FUNCTION_CLOSURE != 0 => closure_text(ctx, value),
        // An instance and a class are read through their handles too
        // (AZ-0158): the name of the class comes from the static descriptor
        // the class object names.
        kind::INSTANCE => format_instance_box(ctx, value),
        kind::CLASS => format_class_box(ctx, value),
        _ => format_box(value).map_err(HeapError::Runtime),
    }
}

/// Whether the text of the box `value` is read through the managed heap
/// ([`value_text`]): the kinds that carry a handle in `payload` ([`kind::STR`],
/// [`kind::LIST`], [`kind::DICT`], [`kind::TUPLE`], [`kind::INSTANCE`],
/// [`kind::CLASS`]), and a function box flagged as a closure, whose handle
/// names its environment. The text of any other box is its own two words.
fn reads_the_heap(value: &AzroValue) -> bool {
    matches!(
        value.kind(),
        kind::STR | kind::LIST | kind::DICT | kind::TUPLE | kind::INSTANCE | kind::CLASS
    ) || (value.kind() == kind::FUNCTION && value.meta & kind::FUNCTION_CLOSURE != 0)
}

/// The box `value` a service could not spell, in the words of the internal
/// error of that service (`<service> received <this>`): a box whose text is
/// read through the managed heap and could not be names its kind and the
/// text of the error, and a closure its name; a box of any other kind is
/// invalid and is named by its kind alone, as every service refuses a box
/// of a kind the language has no value of.
fn unspellable(value: &AzroValue, error: &HeapError) -> String {
    if !reads_the_heap(value) {
        return format!("an invalid box of kind {}", value.kind());
    }
    if value.kind() == kind::FUNCTION {
        return format!("a closure whose name cannot be read: {}", error.text());
    }
    format!(
        "a box of kind {} it cannot read: {}",
        value.kind(),
        error.text()
    )
}

/// The text of a closure, a function box flagged [`kind::FUNCTION_CLOSURE`]
/// (AZ-0066, slice 2): the name of the lifted function, read from the static
/// descriptor its environment names through the handle of the box. The text
/// is that of a function of the program (`<function <name>>`). A handle that
/// names no live environment is the refusal of the heap; an environment that
/// names no descriptor is a fault of the heap.
fn closure_text(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    closure_name(heap::environment_descriptor(ctx, value.payload)?)
}

/// The text of the lifted function whose static descriptor is at `address`,
/// read as a function box names one: `<function <name>>`. A zero address
/// names no descriptor, a fault of the heap; read as a pointer it would be
/// a wild read.
fn closure_name(address: u64) -> Result<Vec<u8>, HeapError> {
    if address == 0 {
        return Err(HeapError::Runtime(
            "an environment names no descriptor".to_owned(),
        ));
    }
    format_box(&AzroValue {
        meta: u64::from(kind::FUNCTION),
        payload: address,
    })
    .map_err(HeapError::Runtime)
}

/// Writes the name of the closure whose environment the reference
/// `reference` names, for a closure inside a container: the text
/// [`closure_name`] reads from the descriptor the environment names.
fn closure_of_environment(
    ctx: &mut AzroThread,
    reference: ManagedRef,
    out: &mut Vec<u8>,
) -> Result<(), HeapError> {
    let address = heap::environment_descriptor_of(ctx, reference)?;
    let text = closure_name(address)?;
    out.extend_from_slice(&text);
    Ok(())
}

/// The text of the list the handle of `value` names, without the line. A
/// handle that names no live list is the refusal of the heap.
fn format_list_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    let list = heap::list_of_handle(ctx, value.payload)?;
    let mut text = Vec::new();
    format_list(ctx, &list, &mut Vec::new(), 0, &mut text)?;
    Ok(text)
}

/// The text of the dict the handle of `value` names, without the line. A
/// handle that names no live dict is the refusal of the heap.
fn format_dict_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    let dict = heap::dict_of_handle(ctx, value.payload)?;
    let mut text = Vec::new();
    format_dict(ctx, &dict, &mut Vec::new(), 0, &mut text)?;
    Ok(text)
}

/// The text of the instance the handle of `value` names, without the line.
/// A handle that names no live instance is the refusal of the heap.
fn format_instance_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    let instance = heap::instance_of_handle(ctx, value.payload)?;
    format_instance(ctx, &instance)
}

/// The text of the instance `instance`, without the line: `<K instance>`,
/// where `K` is the name of the class the instance names from its class
/// word (AZ-0158). Nothing here collects, so the class reference read from
/// the instance stays valid for the call (M3). An instance that names no
/// class object, or a class object that names no descriptor, is the refusal
/// of the heap.
fn format_instance(
    ctx: &mut AzroThread,
    instance: &Rooted<heap::ManagedInstance>,
) -> Result<Vec<u8>, HeapError> {
    let class = heap::instance_class(ctx, instance)?;
    let descriptor = heap::class_descriptor_of(ctx, class)?;
    // SAFETY: a class object names a static class descriptor of the
    // executable, as the lowering emits one per class.
    let name = unsafe { class_name(descriptor) }?;
    Ok(format!("<{name} instance>").into_bytes())
}

/// The text of the class the handle of `value` names, without the line:
/// `<class K>` (AZ-0158). A handle that names no live class object is the
/// refusal of the heap.
fn format_class_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    let class = heap::class_of_handle(ctx, value.payload)?;
    let descriptor = heap::class_descriptor(ctx, &class)?;
    // SAFETY: a class object names a static class descriptor.
    let name = unsafe { class_name(descriptor) }?;
    Ok(format!("<class {name}>").into_bytes())
}

/// The name of the class the static class descriptor at `address` names, or
/// the fault of the heap that keeps it from being read.
///
/// # Safety
///
/// `address` is the address of a static class descriptor of the executable,
/// which lives for the whole process, or zero.
unsafe fn class_name(address: u64) -> Result<String, HeapError> {
    if address == 0 {
        return Err(HeapError::Runtime(
            "the class object names no descriptor".to_owned(),
        ));
    }
    // SAFETY: `address` names a static class descriptor, per the contract.
    let descriptor = unsafe { &*(address as *const AzroClassDesc) };
    if descriptor.name.is_null() {
        return Err(HeapError::Runtime(
            "the class descriptor has no name".to_owned(),
        ));
    }
    // SAFETY: the name lives in static storage for the whole process.
    let bytes =
        unsafe { std::slice::from_raw_parts(descriptor.name, descriptor.name_len as usize) };
    Ok(String::from_utf8_lossy(bytes).into_owned())
}

/// Reads the instance `reference` names, for the print of an instance inside
/// a container: `read` runs with a view on a temporary root of the instance,
/// which ends before the return. R3 collects nothing, so the reference stays
/// valid for the call (M2).
fn with_instance_reference<R>(
    ctx: &mut AzroThread,
    reference: ManagedRef,
    read: impl FnOnce(&mut AzroThread, &Rooted<heap::ManagedInstance>) -> R,
) -> Result<R, heap::HeapError> {
    let instance = Rooted::<heap::ManagedInstance>::register(ctx, reference);
    let read = read(ctx, &instance);
    let _ = instance.remove(ctx);
    Ok(read)
}

/// Writes the dict `dict` as the retired interpreter formatted it: `{` and
/// `}` around its entries joined by `, `, each a key and its value separated
/// by `: `, both formatted as nested values; a dict that is being formatted
/// already, because it contains itself, is `{...}`; a value nested deeper
/// than [`MAX_FORMAT_DEPTH`] is `<...>`. The entries follow the order of the
/// slots of the storage, which is deterministic for one dict; nothing here
/// collects, so a reference identifies its container for the whole call (M3).
/// A read the heap refuses ends the formatting with its error.
fn format_dict(
    ctx: &mut AzroThread,
    dict: &Rooted<heap::ManagedDict>,
    active: &mut Vec<u64>,
    depth: usize,
    out: &mut Vec<u8>,
) -> Result<(), HeapError> {
    if depth > MAX_FORMAT_DEPTH {
        out.extend_from_slice(b"<...>");
        return Ok(());
    }
    // The identity of the container is resolved as every service of a list
    // resolves its handle (AZ-0149; V-1 of the review VERIFY-66): a global
    // handle names a slot of the global root table, which `Rooted::load`
    // alone does not reach.
    let identity = heap::dict_reference(ctx, dict)?.bits();
    if active.contains(&identity) {
        out.extend_from_slice(b"{...}");
        return Ok(());
    }
    active.push(identity);
    let count = heap::dict_len(ctx, dict)?;
    out.push(b'{');
    let formatted = (0..count).try_for_each(|rank| {
        if rank > 0 {
            out.extend_from_slice(b", ");
        }
        let (key, value) = heap::dict_at(ctx, dict, rank)?;
        format_element(ctx, key, active, depth + 1, out)?;
        out.extend_from_slice(b": ");
        format_element(ctx, value, active, depth + 1, out)
    });
    out.push(b'}');
    active.pop();
    formatted
}

/// The text of the tuple the handle of `value` names, without the line. A
/// handle that names no live tuple is the refusal of the heap.
fn format_tuple_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Vec<u8>, HeapError> {
    let tuple = heap::list_of_handle(ctx, value.payload)?;
    let mut text = Vec::new();
    format_tuple(ctx, &tuple, &mut Vec::new(), 0, &mut text)?;
    Ok(text)
}

/// Writes the tuple `tuple` as the retired interpreter formatted it (AZ-0159):
/// `(` and `)` around its elements joined by `, `, each formatted as a nested
/// value; one element prints as `(item,)` and none as `()`; a tuple that is
/// being formatted already, because a container holds it twice on one path, is
/// `(...)`; a value nested deeper than [`MAX_FORMAT_DEPTH`] is `<...>`. A read
/// the heap refuses ends the formatting with its error.
fn format_tuple(
    ctx: &mut AzroThread,
    tuple: &Rooted<heap::ManagedList>,
    active: &mut Vec<u64>,
    depth: usize,
    out: &mut Vec<u8>,
) -> Result<(), HeapError> {
    if depth > MAX_FORMAT_DEPTH {
        out.extend_from_slice(b"<...>");
        return Ok(());
    }
    let identity = heap::list_reference(ctx, tuple)?.bits();
    if active.contains(&identity) {
        out.extend_from_slice(b"(...)");
        return Ok(());
    }
    active.push(identity);
    let count = heap::list_len(ctx, tuple)?;
    out.push(b'(');
    let formatted = (0..count).try_for_each(|index| {
        if index > 0 {
            out.extend_from_slice(b", ");
        }
        let element = heap::list_get(ctx, tuple, index)?;
        format_element(ctx, element, active, depth + 1, out)
    });
    if count == 1 {
        out.push(b',');
    }
    out.push(b')');
    active.pop();
    formatted
}

/// The depth above which the retired interpreter prints `<...>` for a value
/// inside a container.
const MAX_FORMAT_DEPTH: usize = 128;

/// Writes the list `list` as the retired interpreter formatted it: `[` and
/// `]` around its elements joined by `, `, each formatted as a nested value
/// (a string with the quotes and the escapes of its representation); a list
/// that is being formatted already, because it contains itself, is `[...]`;
/// a value nested deeper than [`MAX_FORMAT_DEPTH`] is `<...>`. `active`
/// holds the references of the containers being formatted: nothing here
/// collects, so a reference identifies its container for the whole call (M3).
/// A read the heap refuses ends the formatting with its error.
fn format_list(
    ctx: &mut AzroThread,
    list: &Rooted<heap::ManagedList>,
    active: &mut Vec<u64>,
    depth: usize,
    out: &mut Vec<u8>,
) -> Result<(), HeapError> {
    if depth > MAX_FORMAT_DEPTH {
        out.extend_from_slice(b"<...>");
        return Ok(());
    }
    let identity = heap::list_reference(ctx, list)?.bits();
    if active.contains(&identity) {
        out.extend_from_slice(b"[...]");
        return Ok(());
    }
    active.push(identity);
    let count = heap::list_len(ctx, list)?;
    out.push(b'[');
    let formatted = (0..count).try_for_each(|index| {
        if index > 0 {
            out.extend_from_slice(b", ");
        }
        let element = heap::list_get(ctx, list, index)?;
        format_element(ctx, element, active, depth + 1, out)
    });
    out.push(b']');
    active.pop();
    formatted
}

/// Writes one element of a list as a nested value: a managed string with the
/// quotes and the escapes of its representation, read through a temporary
/// root of its reference; a nested list, dict or tuple recursively; a
/// closure, a class or an instance as at the top level; any other element as
/// the text of its box, a static string with its representation. An element
/// of a kind that carries a handle and that no arm spells is a fault of the
/// heap; a read the heap refuses ends the formatting with its error.
fn format_element(
    ctx: &mut AzroThread,
    element: heap::Element,
    active: &mut Vec<u64>,
    depth: usize,
    out: &mut Vec<u8>,
) -> Result<(), HeapError> {
    if depth > MAX_FORMAT_DEPTH {
        out.extend_from_slice(b"<...>");
        return Ok(());
    }
    if element.reference.bits() != 0 {
        return match element.meta as u8 {
            kind::STR => heap::with_string_reference(ctx, element.reference, |bytes| {
                write_repr_string(bytes, out)
            }),
            kind::LIST => heap::with_list_reference(ctx, element.reference, |ctx, nested| {
                format_list(ctx, nested, active, depth, out)
            })
            .and_then(|formatted| formatted),
            kind::DICT => heap::with_dict_reference(ctx, element.reference, |ctx, nested| {
                format_dict(ctx, nested, active, depth, out)
            })
            .and_then(|formatted| formatted),
            // A tuple inside a container (AZ-0159): with its parentheses.
            kind::TUPLE => heap::with_list_reference(ctx, element.reference, |ctx, nested| {
                format_tuple(ctx, nested, active, depth, out)
            })
            .and_then(|formatted| formatted),
            // A closure (AZ-0066, slice 2): its name is read from the
            // static descriptor its environment names.
            kind::FUNCTION => closure_of_environment(ctx, element.reference, out),
            // A class or an instance (AZ-0158): the name of the class comes
            // from the static descriptor the class object names.
            kind::CLASS => {
                heap::class_descriptor_of(ctx, element.reference).and_then(|descriptor| {
                    // SAFETY: a class object names a static class descriptor.
                    let name = unsafe { class_name(descriptor) }?;
                    out.extend_from_slice(format!("<class {name}>").as_bytes());
                    Ok(())
                })
            }
            kind::INSTANCE => with_instance_reference(ctx, element.reference, |ctx, instance| {
                format_instance(ctx, instance).map(|text| out.extend_from_slice(&text))
            })
            .and_then(|formatted| formatted),
            other => Err(HeapError::Runtime(format!(
                "an element of kind {other} carries a handle"
            ))),
        };
    }
    let box_ = AzroValue {
        meta: element.meta,
        payload: element.payload,
    };
    if box_.kind() == kind::STR_STATIC {
        let len = (box_.meta >> 8) as usize;
        // SAFETY: the bytes of a static string live in the executable's
        // static storage for the whole process (3.2) and are borrowed here.
        let bytes = unsafe { std::slice::from_raw_parts(box_.payload as *const u8, len) };
        write_repr_string(bytes, out);
        return Ok(());
    }
    out.extend_from_slice(&format_box(&box_).map_err(HeapError::Runtime)?);
    Ok(())
}

/// Writes a string as the retired interpreter wrote it inside a container:
/// between single quotes, with `\`, `'`, the line and tabulation breaks and
/// the zero byte escaped, and every other control character as `\u{..}`.
fn write_repr_string(bytes: &[u8], out: &mut Vec<u8>) {
    out.push(b'\'');
    for character in String::from_utf8_lossy(bytes).chars() {
        match character {
            '\\' => out.extend_from_slice(b"\\\\"),
            '\'' => out.extend_from_slice(b"\\'"),
            '\n' => out.extend_from_slice(b"\\n"),
            '\r' => out.extend_from_slice(b"\\r"),
            '\t' => out.extend_from_slice(b"\\t"),
            '\0' => out.extend_from_slice(b"\\0"),
            character if character.is_control() => {
                out.extend_from_slice(format!("\\u{{{:x}}}", u32::from(character)).as_bytes());
            }
            character => {
                let mut buffer = [0u8; 4];
                out.extend_from_slice(character.encode_utf8(&mut buffer).as_bytes());
            }
        }
    }
    out.push(b'\'');
}

/// R4: `azro_status_t azro_io_write(azro_thread_t* ctx, const uint8_t* data, uint64_t len)`.
///
/// # Safety
///
/// `data` must stay valid for `len` bytes for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_io_write(ctx: *mut AzroThread, data: *const u8, len: u64) -> i32 {
    guarded(ctx, "azro_io_write", || {
        if data.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_io_write received a null pointer")),
            );
        }
        // SAFETY: `data` is borrowed for `len` bytes.
        let bytes = unsafe { std::slice::from_raw_parts(data, len as usize) };
        write_stdout(ctx, bytes)
    })
}

/// R5: `azro_status_t azro_num_floor_div_i64(azro_thread_t* ctx, int64_t dividend, int64_t divisor, int64_t* out)`.
///
/// # Safety
///
/// `out` is a caller-owned 8-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_num_floor_div_i64(
    ctx: *mut AzroThread,
    dividend: i64,
    divisor: i64,
    out: *mut i64,
) -> i32 {
    guarded(ctx, "azro_num_floor_div_i64", || {
        match floor_div_rem_i64(dividend, divisor) {
            Some((quotient, _)) => {
                // SAFETY: `out` is the caller's 8-byte slot.
                unsafe { *out = quotient };
                err::OK
            }
            None => {
                let code = if divisor == 0 {
                    err::DIV_BY_ZERO
                } else {
                    err::INT_DIV_OVERFLOW
                };
                set_error(ctx, code, arithmetic(code))
            }
        }
    })
}

/// R6: `azro_status_t azro_num_rem_i64(azro_thread_t* ctx, int64_t dividend, int64_t divisor, int64_t* out)`.
///
/// # Safety
///
/// `out` is a caller-owned 8-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_num_rem_i64(
    ctx: *mut AzroThread,
    dividend: i64,
    divisor: i64,
    out: *mut i64,
) -> i32 {
    guarded(ctx, "azro_num_rem_i64", || {
        match floor_div_rem_i64(dividend, divisor) {
            Some((_, remainder)) => {
                // SAFETY: `out` is the caller's 8-byte slot.
                unsafe { *out = remainder };
                err::OK
            }
            None => {
                let code = if divisor == 0 {
                    err::MOD_BY_ZERO
                } else {
                    err::INT_MOD_OVERFLOW
                };
                set_error(ctx, code, arithmetic(code))
            }
        }
    })
}

/// R7: `azro_status_t azro_err_raise(azro_thread_t* ctx, int32_t code)`.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_raise(ctx: *mut AzroThread, code: i32) -> i32 {
    guarded(ctx, "azro_err_raise", || {
        let max_call_depth = unsafe { (*ctx).max_call_depth };
        match raised_text(code, max_call_depth) {
            Some(text) => set_error(ctx, code, text),
            None => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("unknown error code {code}")),
            ),
        }
    })
}

/// R41: `azro_status_t azro_err_undefined_name(azro_thread_t* ctx, const uint8_t* name, uint64_t name_len)`.
///
/// The read of a module-level binding before the module body stores it
/// (AZ-0149; C-2 of the review VERIFY-70). The lowering calls it where it
/// would call R7 with the code 10: R7 receives a code alone and names no
/// binding. The service stores the code 10 with the line of the retired
/// interpreter, ``name `<name>` is not defined``, and returns the code. It
/// allocates nothing on the managed heap and never collects (M3); `name`
/// is borrowed for the call, and bytes that are not UTF-8 are replaced.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `name` points to
/// `name_len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_undefined_name(
    ctx: *mut AzroThread,
    name: *const u8,
    name_len: u64,
) -> i32 {
    guarded(ctx, "azro_err_undefined_name", || {
        let name = if name_len == 0 {
            String::new()
        } else {
            // SAFETY: `name` points to `name_len` readable bytes (the contract).
            let bytes = unsafe { std::slice::from_raw_parts(name, name_len as usize) };
            String::from_utf8_lossy(bytes).into_owned()
        };
        set_error(
            ctx,
            err::UNDEFINED_NAME,
            RuntimeError::UndefinedName { name }.to_string(),
        )
    })
}

/// R42: `azro_status_t azro_err_take(azro_thread_t* ctx, azro_value_t* out)`.
///
/// Hands the pending error to generated code and clears the slot: `*out`
/// receives the box `AZVK_STR` of a managed string holding the text of the
/// error, rooted in a new handle slot of the thread (built as R18 builds its
/// result, so R3 prints it, R18 concatenates it and R19 releases its handle).
/// The text is host memory that the entry copies into the new object, so the
/// collection the allocation may run moves nothing the entry holds. With no
/// error pending the service records `AZ_ERR_INTERNAL` and returns it; a
/// failed allocation records its own code (13, 14 or 15) in the slot already
/// cleared. On a target without a managed heap the service raises the error
/// 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `out` is a caller-owned
/// 16-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_take(ctx: *mut AzroThread, out: *mut AzroValue) -> i32 {
    guarded(ctx, "azro_err_take", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let state = unsafe { &mut *ctx };
        if state.pending_error == err::OK {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_take called without a pending error")),
            );
        }
        let text = std::mem::take(&mut state.text);
        state.pending_error = err::OK;
        match heap::new_string(state, text.as_bytes()) {
            Ok(string) => {
                // The byte length above the kind byte, as R18 writes it.
                let box_ = AzroValue {
                    meta: u64::from(kind::STR) | ((text.len() as u64) << 8),
                    payload: string.handle().bits(),
                };
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R43: `azro_status_t azro_err_restore(azro_thread_t* ctx, int32_t code, const azro_value_t* text)`.
///
/// Stores `code` and the bytes of the string box `*text` (a static or a
/// managed string, read through its handle when it is managed) as the pending
/// error, and returns the code: the re-raise of an error R42 took. The text
/// copied into host memory is the restored error's; nothing is allocated on
/// the managed heap and nothing collects (M3). The code 0, a null `text` and
/// a box of another kind are `AZ_ERR_INTERNAL`.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `text` points to a box
/// borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_restore(
    ctx: *mut AzroThread,
    code: i32,
    text: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_err_restore", || {
        if code == err::OK {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_restore received the code 0")),
            );
        }
        // SAFETY: `text` points to a box borrowed for the call.
        let operand = unsafe { string_operand(text) };
        let Some(operand) = operand else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_err_restore received a box that is not a string"
                )),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let read = match operand {
            heap::StringOperand::Static(bytes) => Ok(bytes.to_vec()),
            heap::StringOperand::Handle(handle) => {
                heap::with_string_handle(unsafe { &mut *ctx }, handle, <[u8]>::to_vec)
            }
        };
        match read {
            Ok(bytes) => set_error(ctx, code, String::from_utf8_lossy(&bytes).into_owned()),
            Err(_) => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_err_restore received a string it cannot read"
                )),
            ),
        }
    })
}

/// R44: `azro_status_t azro_err_raise_value(azro_thread_t* ctx, const azro_value_t* v)`.
///
/// The `raise` of a value: stores the code 8 and `type error: <v>`, where
/// `<v>` is the value as R3 prints it, through the one spelling of a value
/// ([`value_text`]), and returns the code. Every kind the language has a
/// value of is spelled: a managed string, a list, a dict, a tuple, a closure,
/// an instance and a class through their handles, and the other boxes by
/// their own words, so the `raise` of any value is the type error of the
/// retired interpreter. The text is built in host memory: nothing is
/// allocated on the managed heap and nothing collects (M3). A null `v` is
/// `AZ_ERR_INTERNAL`; so is a box no arm spells, a box of a kind the
/// language has no value of, and a box whose handle the heap refuses, both
/// named as R3 names them.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box borrowed
/// for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_raise_value(ctx: *mut AzroThread, v: *const AzroValue) -> i32 {
    guarded(ctx, "azro_err_raise_value", || {
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_raise_value received no box")),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        match value_text(unsafe { &mut *ctx }, value) {
            Ok(bytes) => {
                let msg = String::from_utf8_lossy(&bytes).into_owned();
                set_error(ctx, err::TYPE, RuntimeError::TypeError { msg }.to_string())
            }
            Err(error) => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_err_raise_value received {}",
                    unspellable(value, &error)
                )),
            ),
        }
    })
}

/// R51: `azro_status_t azro_value_text(azro_thread_t* ctx, const azro_value_t* v, azro_value_t* out)`.
///
/// The text of a value as the print spells it (AZ-0161): `*out` receives,
/// on `AZ_OK` alone, the box `AZVK_STR` of a new managed string holding the
/// text [`value_text`] spells for `v`, built as R18 builds its result. The
/// text is completed in host memory first (nothing collects meanwhile, M3),
/// its length in characters is tested against the limit of a string before
/// anything is allocated (the error 13), then one allocation roots the
/// string in a new handle the caller releases on every exit (R19). A null
/// `v` and a box no arm spells are `AZ_ERR_INTERNAL`, named as R3 names
/// them; an exhausted heap is the error 15 and a target without a managed
/// heap the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_value_text(
    ctx: *mut AzroThread,
    v: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_value_text", || {
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_value_text received no box")),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let text = match value_text(unsafe { &mut *ctx }, value) {
            Ok(text) => text,
            Err(error) => {
                return set_error(
                    ctx,
                    err::INTERNAL,
                    internal(format_args!(
                        "azro_value_text received {}",
                        unspellable(value, &error)
                    )),
                );
            }
        };
        // The limit is tested before any allocation: the characters of a
        // UTF-8 text are its bytes that do not continue a sequence.
        let characters = text.iter().filter(|byte| *byte & 0xC0 != 0x80).count();
        if characters > heap::STRING_CHAR_LIMIT {
            return set_error(
                ctx,
                err::SIZE_LIMIT,
                HeapError::SizeLimit {
                    limit: heap::STRING_CHAR_LIMIT,
                }
                .text(),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::new_string(unsafe { &mut *ctx }, &text) {
            Ok(string) => {
                let box_ = AzroValue {
                    meta: u64::from(kind::STR) | ((text.len() as u64) << 8),
                    payload: string.handle().bits(),
                };
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// The order of two byte strings as R17 defines it: the lexicographic order of
/// their bytes (the order of the code points of two valid UTF-8 strings), a
/// proper prefix being less than its extension; `-1`, 0 or 1. This is the
/// order of `str` values in the interpreter, with no allocation.
fn order_of_bytes(left: &[u8], right: &[u8]) -> i64 {
    match left.cmp(right) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

/// R17: `int64_t azro_str_cmp_static(azro_thread_t* ctx, const uint8_t* a, uint64_t a_len, const uint8_t* b, uint64_t b_len)`.
///
/// Compares two static strings (3.2) by their borrowed pair of address and
/// byte length and returns their lexicographic order, `-1` when `a` is less
/// than `b`, 0 when they are equal and 1 otherwise. The unit is the byte, so
/// for two valid UTF-8 strings it is also the order of the code points, and a
/// proper prefix is less than its extension. The service never fails: it
/// writes no error and leaves `pending_error` unchanged, so generated code
/// reads the order without a test (the row of the Typed IR raises nothing).
/// It reads `ctx` only in its catch (4.2): a panic that unwinds records code
/// 7 and gives the order 0, which the next failing step or the end of the
/// program reports. No operand the verifier admits panics; an invalid pair (a
/// null address, a length above `isize::MAX`) is an abort in a debug build,
/// as the stack overflow of 4.2 is, not a caught panic.
///
/// # Safety
///
/// `a` and `b` must be valid for `a_len` and `b_len` bytes for the duration
/// of the call; generated code passes the bytes of its static storage.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_cmp_static(
    ctx: *mut AzroThread,
    a: *const u8,
    a_len: u64,
    b: *const u8,
    b_len: u64,
) -> i64 {
    let order = || {
        // SAFETY: the bytes of a slice-0 string live in the executable's
        // static storage for the whole process (3.2); their address and
        // length are borrowed here and nothing is kept.
        let left = unsafe { std::slice::from_raw_parts(a, a_len as usize) };
        let right = unsafe { std::slice::from_raw_parts(b, b_len as usize) };
        order_of_bytes(left, right)
    };
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(order)) {
        Ok(order) => order,
        Err(_) => {
            panicked(ctx, "azro_str_cmp_static");
            0
        }
    }
}

/// The operand of R18 that the box `value` holds: a static string (kind
/// `AZVK_STR_STATIC`) by its borrowed bytes, or a managed string (kind
/// `AZVK_STR`) by its handle; `None` for any other box, which generated code
/// never passes to the concatenation.
///
/// # Safety
///
/// `value` must point to a box borrowed for the call whose `AZVK_STR_STATIC`
/// bytes outlive the process's generated code (ABI 3.2: static storage).
unsafe fn string_operand(value: *const AzroValue) -> Option<heap::StringOperand<'static>> {
    // SAFETY: the caller guarantees that `value` points to a box for the call.
    let value = unsafe { value.as_ref() }?;
    match value.kind() {
        kind::STR_STATIC => {
            let len = (value.meta >> 8) as usize;
            if len == 0 {
                return Some(heap::StringOperand::Static(&[]));
            }
            // SAFETY: the bytes of a static string live in the executable's
            // static storage for the whole process (3.2) and are borrowed.
            Some(heap::StringOperand::Static(unsafe {
                std::slice::from_raw_parts(value.payload as *const u8, len)
            }))
        }
        kind::STR => Some(heap::StringOperand::Handle(value.payload)),
        _ => None,
    }
}

/// R18: `azro_status_t azro_str_concat(azro_thread_t* ctx, const azro_value_t* a, const azro_value_t* b, azro_value_t* out)`.
///
/// Builds the string `a` followed by `b` on the managed heap and roots it in
/// a new handle slot of the thread: `*out` receives the box `AZVK_STR` whose
/// `payload` is the handle, written only on `AZ_OK`. Each operand is a box of
/// kind `AZVK_STR_STATIC` (its borrowed pair, 3.3) or of kind `AZVK_STR` (the
/// handle of a managed string); generated code never reads the bytes of a
/// managed operand itself (M7). The service may collect: the allocation runs
/// every collection MMTk can before it answers the error 15, and it reads its
/// managed operands through their handles again afterwards, since a pause
/// moves them (M1, M2). A result longer than 10,000,000 characters is the
/// error 13, tested before anything is allocated. Any other box is
/// `AZ_ERR_INTERNAL`: the compiler called the wrong service. On a target
/// without a managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `a` and `b` point to boxes
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_concat(
    ctx: *mut AzroThread,
    a: *const AzroValue,
    b: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_concat", || {
        // SAFETY: `a` and `b` point to boxes borrowed for the call.
        let (Some(a), Some(b)) = (unsafe { string_operand(a) }, unsafe { string_operand(b) })
        else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_str_concat received an operand that is not a string"
                )),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::concat(unsafe { &mut *ctx }, a, b) {
            Ok((string, len)) => {
                // The byte length above the kind byte of `meta`, as the box
                // `AZVK_STR_STATIC` carries it (3.3): written at no cost,
                // since the concatenation knows it, so a later pre-check or
                // `len` reads it from the box. The services read the length
                // of a managed string from its object, never from here.
                let box_ = AzroValue {
                    meta: u64::from(kind::STR) | ((len as u64) << 8),
                    payload: string.handle().bits(),
                };
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R19: `azro_status_t azro_rt_release_handle(azro_thread_t* ctx, uint64_t handle)`.
///
/// Ends the root the handle names: its slot leaves the root structure at the
/// call, so the object is reachable no longer from it. Generated code calls
/// it on every exit of a function that built a string (rule M5: the normal
/// return, an early `return` and the error edge release the same handles).
/// The handle that names no slot (zero) releases nothing and returns `AZ_OK`:
/// a branch that did not run leaves the slot of its frame empty. A handle
/// that names no live slot, because it was released or belongs to another
/// thread, is `AZ_ERR_INTERNAL`: a root is released exactly once. The service
/// allocates nothing and never collects. On a target without a managed heap
/// a handle other than zero raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime, that of the thread whose
/// root structure the handle names.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_release_handle(ctx: *mut AzroThread, handle: u64) -> i32 {
    guarded(ctx, "azro_rt_release_handle", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::release(unsafe { &mut *ctx }, handle) {
            Ok(()) => err::OK,
            Err(error) => error.code(),
        }
    })
}

/// Roots the value the handle `handle` names in a new slot of the global
/// root table (AZ-0149, the compiler side of the global root): the
/// registration of the value of a module-level binding by the module body.
/// `out` receives the bits of the global handle on `AZ_OK`; a value of a kind
/// that carries no handle, a handle that names no live slot and a thread
/// state that is not bound raise the error 7 and write nothing. The service
/// allocates nothing on the managed heap and never collects.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime, bound as a mutator, and
/// `out` is a valid, aligned and writable address of a `uint64_t`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_global_register(
    ctx: *mut AzroThread,
    handle: u64,
    out: *mut u64,
) -> i32 {
    guarded(ctx, "azro_rt_global_register", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::global_register(unsafe { &mut *ctx }, handle) {
            Ok(global) => {
                // SAFETY: `out` is a valid address of a `uint64_t` (the contract).
                unsafe { *out = global };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// Stores the value the handle `source` names into the global slot the global
/// handle `handle` names (AZ-0160): the assignment of a new value to a
/// module-level binding that owns a slot already, where `azro_rt_global_register`
/// gave a binding its first slot. `source` names a live slot of the root
/// structure of the calling thread or of the global table, and its object must
/// be of a kind that carries a handle; the source zero (`NO_HANDLE`) empties
/// the slot, the way a binding takes a value of a kind that carries no handle.
/// The value the slot held is rooted by it no longer, so a later pause reclaims
/// it unless another slot names it; the slot stays the binding's and the table
/// counts it still. The value is rooted in the slot of its thread before the
/// call and in the global slot after it, and nothing between can pause: the
/// service allocates nothing on the managed heap and never collects. A handle
/// that is not a global handle or names no live slot, a source of a kind that
/// carries no handle or that names no live slot, and a thread state that is
/// not bound raise the error 7 and change nothing.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime, bound as a mutator.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_global_store(
    ctx: *mut AzroThread,
    handle: u64,
    source: u64,
) -> i32 {
    guarded(ctx, "azro_rt_global_store", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::global_store(unsafe { &mut *ctx }, handle, source) {
            Ok(()) => err::OK,
            Err(error) => error.code(),
        }
    })
}

/// The name of a kind of box in the texts of the runtime: the type of the
/// value in lower case, as the annotation check of the ABI writes it. A kind
/// the runtime lays out under another number is named by that number.
pub(crate) fn kind_name(kind: u8) -> &'static str {
    match kind {
        kind::INT => "int",
        kind::FLOAT => "float",
        kind::BOOL => "bool",
        kind::STR_STATIC | kind::STR => "str",
        kind::NONE => "none",
        kind::LIST => "list",
        kind::DICT => "dict",
        kind::TUPLE => "tuple",
        kind::FUNCTION => "function",
        kind::NATIVE_FUNCTION => "builtin_function",
        11 => "class",
        12 => "instance",
        kind::REF => "ref",
        kind::INVALID => "invalid",
        other => match other {
            24 | 25 => "an internal kind of the heap",
            _ => "a kind the runtime does not name",
        },
    }
}

/// The names of the kinds `kinds` accepts, bit `k` being set for the kind
/// `k`, in ascending order joined by `or`: the `<types>` of the text of R16.
fn accepted_kinds(kinds: u32) -> String {
    (0..u32::BITS)
        .filter(|k| kinds & (1u32 << k) != 0)
        .map(|k| kind_name(k as u8))
        .collect::<Vec<_>>()
        .join(" or ")
}

/// R16: `azro_status_t azro_err_type_check(azro_thread_t* ctx, const azro_value_t* v, uint32_t kinds)`.
///
/// The annotation check. Bit number `k` of `kinds` is set for each kind of
/// box the annotation accepts. When the kind byte of `*v` is one of them the
/// service returns `AZ_OK` and leaves the thread state unchanged; otherwise
/// it stores the code 8 with the detail `expected <types>, got <type>`,
/// where `<types>` names the accepted kinds in ascending order joined by
/// `or` and `<type>` names the kind of the box, and returns the code. The
/// text is that of the conversion errors of the retired interpreter
/// (`expected int, got float`), a type error whose display writes the kind
/// before the message: the interpreter printed `error: type error: expected
/// int, got float` for a `float` index of a list, and R8 prints the same
/// line for a compiled program (the decision (266) of the Director). The
/// all-zero box `AZVK_INVALID` is `AZ_ERR_INTERNAL`. The service allocates
/// nothing and never collects (M3); `v` is borrowed for the call. The
/// lowering of the list (AZ-0099, slice 4b) calls it before R25 and R26 for
/// an index whose type it cannot prove an `int` (D-C6): the index of the
/// corpus case `list_index_type_error` fails here with the recorded text,
/// never inside the list services.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box
/// borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_type_check(
    ctx: *mut AzroThread,
    v: *const AzroValue,
    kinds: u32,
) -> i32 {
    guarded(ctx, "azro_err_type_check", || {
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_type_check received no box")),
            );
        };
        let kind = value.kind();
        if kind == kind::INVALID {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_err_type_check received an invalid box of kind 0"
                )),
            );
        }
        // A kind of number 32 or above cannot be accepted by a 32-bit mask.
        if u32::from(kind) < u32::BITS && kinds & (1u32 << kind) != 0 {
            return err::OK;
        }
        set_error(
            ctx,
            err::TYPE,
            RuntimeError::TypeError {
                msg: format!(
                    "expected {}, got {}",
                    accepted_kinds(kinds),
                    kind_name(kind)
                ),
            }
            .to_string(),
        )
    })
}

/// Whether a value of the language carries the kind `kind` (3.3): the kinds
/// R10 and R12 serve. The all-zero box, a reference of the explicit domain
/// and a kind of the heap no box carries are not.
fn carried_kind(kind: u8) -> bool {
    matches!(
        kind,
        kind::INT
            | kind::FLOAT
            | kind::BOOL
            | kind::STR_STATIC
            | kind::STR
            | kind::NONE
            | kind::LIST
            | kind::DICT
            | kind::TUPLE
            | kind::FUNCTION
            | kind::NATIVE_FUNCTION
            | kind::CLASS
            | kind::INSTANCE
    )
}

/// The name of the operator code `op` of 6.1, as the error texts of the
/// retired interpreter print it (`{:?}` of the variant: `Add`, `FloorDiv`,
/// `NotIn`, `Neg`); `None` for a code outside 1 to 25.
fn operator_name(op: i32) -> Option<&'static str> {
    Some(match op {
        op::ADD => "Add",
        op::SUB => "Sub",
        op::MUL => "Mul",
        op::DIV => "Div",
        op::FLOORDIV => "FloorDiv",
        op::MOD => "Mod",
        op::POW => "Pow",
        op::EQ => "Eq",
        op::NE => "Ne",
        op::LT => "Lt",
        op::LE => "Le",
        op::GT => "Gt",
        op::GE => "Ge",
        op::BITAND => "BitAnd",
        op::BITOR => "BitOr",
        op::BITXOR => "BitXor",
        op::SHL => "Shl",
        op::SHR => "Shr",
        op::IN => "In",
        op::NOT_IN => "NotIn",
        op::IS => "Is",
        op::IS_NOT => "IsNot",
        op::NEG => "Neg",
        op::NOT => "Not",
        op::BITNOT => "BitNot",
        _ => return None,
    })
}

/// The detail R10 composes for the binary operator `name` on the boxes `l`
/// and `r` (6.3, the table of R10): `None` when the retired interpreter
/// accepted the combination, which the compiler then lowers through another
/// service. The texts are those of its `apply_binop`.
fn binop_type_error(
    ctx: &mut AzroThread,
    op: i32,
    name: &str,
    l: &AzroValue,
    r: &AzroValue,
) -> Option<String> {
    let (lk, rk) = (l.kind(), r.kind());
    let is_str = |k: u8| matches!(k, kind::STR_STATIC | kind::STR);
    match op {
        op::IN | op::NOT_IN => {
            if is_str(rk) {
                // `'in <str>'` wants a string on the left.
                (!is_str(lk)).then(|| "'in <str>' requires str operand".to_owned())
            } else {
                Some(format!("cannot use 'in' on {}", type_name_of(ctx, r)))
            }
        }
        // `is` and `is not` compare every pair of values.
        op::IS | op::IS_NOT => None,
        _ => match (lk, rk) {
            (kind::STR_STATIC | kind::STR, kind::STR_STATIC | kind::STR) => {
                if op == op::ADD {
                    None
                } else {
                    Some(format!("unsupported operator on str: {name}"))
                }
            }
            // A string with a number: the repetition alone is accepted, with
            // an `int` count; the text is the row of `str` and `int` for a
            // `float` or a `bool` too.
            (kind::STR_STATIC | kind::STR, kind::INT | kind::FLOAT | kind::BOOL) => {
                if op == op::MUL && rk == kind::INT {
                    None
                } else {
                    Some(format!(
                        "unsupported operator on str and {}: {name}",
                        kind_name(rk)
                    ))
                }
            }
            (kind::INT | kind::FLOAT | kind::BOOL, kind::STR_STATIC | kind::STR) => {
                if op == op::MUL && lk == kind::INT {
                    None
                } else {
                    Some(format!(
                        "unsupported operator on {} and str: {name}",
                        kind_name(lk)
                    ))
                }
            }
            // Two numbers: the arithmetic and the comparisons are accepted;
            // the five operators a `float` does not take name the operands.
            (kind::INT | kind::FLOAT, kind::INT | kind::FLOAT) => {
                if matches!(op, op::BITAND | op::BITOR | op::BITXOR | op::SHL | op::SHR) {
                    let operands = match (lk, rk) {
                        (kind::FLOAT, kind::FLOAT) => "float",
                        (kind::INT, kind::FLOAT) => "int/float",
                        _ => "float/int",
                    };
                    Some(format!("unsupported operator on {operands}: {name}"))
                } else {
                    None
                }
            }
            // Two booleans compare and combine as booleans and take every
            // other operator as the integers 0 and 1.
            (kind::BOOL, kind::BOOL) => None,
            _ => Some(format!(
                "unsupported operand types for {name}: {} and {}",
                type_name_of(ctx, l),
                type_name_of(ctx, r)
            )),
        },
    }
}

/// The detail R10 composes for the unary operator `name` on the box `v`
/// (6.3): `None` when the retired interpreter accepted the combination.
fn unop_type_error(ctx: &mut AzroThread, op: i32, name: &str, v: &AzroValue) -> Option<String> {
    let accepted = match op {
        // `-`: an `int`, a `float` or a `bool` (`-1` or `0`).
        op::NEG => matches!(v.kind(), kind::INT | kind::FLOAT | kind::BOOL),
        // `~`: an `int`, or a `bool` as `!0` or `!1`.
        op::BITNOT => matches!(v.kind(), kind::INT | kind::BOOL),
        // `not` is the negation of the truth value, for any kind.
        op::NOT => true,
        _ => false,
    };
    (!accepted).then(|| format!("bad operand for unary {name}: {}", type_name_of(ctx, v)))
}

/// R10: `azro_status_t azro_err_type(azro_thread_t* ctx, int32_t op, const azro_value_t* l, const azro_value_t* r)`.
///
/// The type error of an operation the compiler proved invalid for the kinds
/// of its operands (6.3): generated code has evaluated both operands and
/// calls R10 instead of R11 or R12. The dynamic concatenation (AZ-0343)
/// calls it with `AZOP_ADD` on the arm of its kind test where the unproved
/// operand is not a string. The service stores the code 8 with the detail
/// the `apply_binop` or `apply_unaryop` of the retired interpreter composed
/// for the two values and the operator, and returns the code: it never
/// returns `AZ_OK`, so the caller takes its error return after the call
/// (5.4). The detail is the text after `type error: `, from the table of
/// R10: the kinds are named as the interpreter's `type_name` spelled them
/// (`int`, `float`, `bool`, `str`, `NoneType`, `function <name>`,
/// `builtin_function <name>`, the name of a class). For a unary operator
/// (23 to 25) `r` is a null pointer. A combination the interpreter accepted,
/// the all-zero box, a kind no value carries, a missing operand and a code
/// outside 1 to 25 are the error 7: the compiler called the wrong service.
/// The service allocates nothing and never collects (M3); `l` and `r` are
/// borrowed for the call.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `l` and `r` point to boxes
/// borrowed for the call, `r` being null for a unary operator.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_type(
    ctx: *mut AzroThread,
    op: i32,
    l: *const AzroValue,
    r: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_err_type", || {
        let invalid = |what: &str| {
            set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_type received {what}")),
            )
        };
        let Some(name) = operator_name(op) else {
            return invalid(&format!("the operator code {op}"));
        };
        // SAFETY: `l` points to a box borrowed for the call.
        let Some(left) = (unsafe { l.as_ref() }) else {
            return invalid("no left operand");
        };
        if !carried_kind(left.kind()) {
            return invalid(&format!("an operand of kind {}", left.kind()));
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        if (op::NEG..=op::BITNOT).contains(&op) {
            return match unop_type_error(thread, op, name, left) {
                Some(detail) => set_error(
                    ctx,
                    err::TYPE,
                    RuntimeError::TypeError { msg: detail }.to_string(),
                ),
                None => invalid(&format!("a {name} the language accepts")),
            };
        }
        // SAFETY: `r` points to a box borrowed for the call.
        let Some(right) = (unsafe { r.as_ref() }) else {
            return invalid("no right operand");
        };
        if !carried_kind(right.kind()) {
            return invalid(&format!("an operand of kind {}", right.kind()));
        }
        match binop_type_error(thread, op, name, left, right) {
            Some(detail) => set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError { msg: detail }.to_string(),
            ),
            None => invalid(&format!("a {name} the language accepts")),
        }
    })
}

/// Why R12 answered no value: the code 8 with the detail of the table of
/// R10, a code with its text, or a code another service recorded.
enum BinopFailure {
    /// `AZ_ERR_TYPE` with the detail of the table of R10.
    Type(String),
    /// A code and the text R8 prints for it.
    Code(i32, String),
    /// A code a service R12 called recorded: it stands as recorded.
    Recorded(i32),
}

/// The all-zero box: the slot a service writes on `AZ_OK` alone.
fn boxed_invalid() -> AzroValue {
    AzroValue {
        meta: 0,
        payload: 0,
    }
}

/// The box of an `int`, of a `float` or of a `bool` of the language.
fn int_box(value: i64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INT),
        payload: value as u64,
    }
}

/// The box of a `float`.
fn float_box(value: f64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::FLOAT),
        payload: value.to_bits(),
    }
}

/// The box of a `bool`.
fn bool_box(value: bool) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::BOOL),
        payload: u64::from(value),
    }
}

/// The power of an `int` base by an exponent of at least 0, by squaring,
/// every product wrapping: the `wrapping_pow_i64` of the interpreter.
fn wrapping_pow(base: i64, mut exponent: u64) -> i64 {
    let mut factor = base;
    let mut result = 1i64;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(factor);
        }
        exponent >>= 1;
        if exponent != 0 {
            factor = factor.wrapping_mul(factor);
        }
    }
    result
}

/// Reads the bytes of the two string boxes `a` and `b` (a static or a managed
/// one each) together for the call only (M2): the error of the heap when a
/// handle names no live string.
fn with_string_bytes<R>(
    ctx: &mut AzroThread,
    a: &AzroValue,
    b: &AzroValue,
    read: impl FnOnce(&[u8], &[u8]) -> R,
) -> Result<R, heap::HeapError> {
    // SAFETY: the caller checked that both boxes are of a kind of a string.
    let (Some(a), Some(b)) = (unsafe { string_operand(std::ptr::from_ref(a)) }, unsafe {
        string_operand(std::ptr::from_ref(b))
    }) else {
        unreachable!("a box of a kind of a string decodes");
    };
    match (a, b) {
        (heap::StringOperand::Static(x), heap::StringOperand::Static(y)) => Ok(read(x, y)),
        (heap::StringOperand::Handle(x), heap::StringOperand::Static(y)) => {
            heap::with_string_handle(ctx, x, |x| read(x, y))
        }
        (heap::StringOperand::Static(x), heap::StringOperand::Handle(y)) => {
            heap::with_string_handle(ctx, y, |y| read(x, y))
        }
        (heap::StringOperand::Handle(x), heap::StringOperand::Handle(y)) => {
            heap::with_two_string_handles(ctx, x, y, read)
        }
    }
}

/// Whether the comparison `op` holds for the order `order` of two values.
fn order_answers(op: i32, order: i64) -> bool {
    match op {
        op::EQ => order == 0,
        op::NE => order != 0,
        op::LT => order < 0,
        op::LE => order <= 0,
        op::GT => order > 0,
        _ => order >= 0,
    }
}

/// R12 on two `int`: the first row of its table (6.3). The caller routes the
/// five operators a `float` does not take and the membership elsewhere.
fn int_binop(op: i32, a: i64, b: i64) -> Result<AzroValue, BinopFailure> {
    let arithmetic_error = |code: i32| BinopFailure::Code(code, arithmetic(code));
    Ok(match op {
        op::ADD => int_box(a.wrapping_add(b)),
        op::SUB => int_box(a.wrapping_sub(b)),
        op::MUL => int_box(a.wrapping_mul(b)),
        // `/`: both operands become `f64` and the quotient is a `float`.
        op::DIV => {
            if b == 0 {
                return Err(arithmetic_error(err::DIV_BY_ZERO));
            }
            float_box(a as f64 / b as f64)
        }
        // `//` and `%`: as R5 and R6.
        op::FLOORDIV => match floor_div_rem_i64(a, b) {
            Some((quotient, _)) => int_box(quotient),
            None => {
                return Err(arithmetic_error(if b == 0 {
                    err::DIV_BY_ZERO
                } else {
                    err::INT_DIV_OVERFLOW
                }));
            }
        },
        op::MOD => match floor_div_rem_i64(a, b) {
            Some((_, remainder)) => int_box(remainder),
            None => {
                return Err(arithmetic_error(if b == 0 {
                    err::MOD_BY_ZERO
                } else {
                    err::INT_MOD_OVERFLOW
                }));
            }
        },
        // `**`: the wrapping power for an exponent of 0 or more.
        op::POW => {
            if b >= 0 {
                int_box(wrapping_pow(a, b as u64))
            } else {
                float_box((a as f64).powf(b as f64))
            }
        }
        op::BITAND => int_box(a & b),
        op::BITOR => int_box(a | b),
        op::BITXOR => int_box(a ^ b),
        // The shifts: a count outside 0 to 63 is the code 9 (3.4).
        op::SHL | op::SHR => {
            if !(0..=63).contains(&b) {
                return Err(BinopFailure::Code(
                    err::VALUE,
                    RuntimeError::ValueError {
                        msg: format!("shift count must be in 0..64, got {b}"),
                    }
                    .to_string(),
                ));
            }
            if op == op::SHL {
                int_box(a.wrapping_shl(b as u32))
            } else {
                int_box(a.wrapping_shr(b as u32))
            }
        }
        op::EQ => bool_box(a == b),
        op::NE => bool_box(a != b),
        op::LT => bool_box(a < b),
        op::LE => bool_box(a <= b),
        op::GT => bool_box(a > b),
        op::GE => bool_box(a >= b),
        _ => unreachable!("the caller routes the other operators"),
    })
}

/// R12 on two `f64`: a `float` beside a `float` or an `int` (6.3, the second
/// row; AR-8 to AR-10). The caller refuses the five operators a `float` does
/// not take.
fn float_binop(op: i32, a: f64, b: f64) -> Result<AzroValue, BinopFailure> {
    let arithmetic_error = |code: i32| BinopFailure::Code(code, arithmetic(code));
    Ok(match op {
        op::ADD => float_box(a + b),
        op::SUB => float_box(a - b),
        op::MUL => float_box(a * b),
        op::DIV => {
            if b == 0.0 {
                return Err(arithmetic_error(err::DIV_BY_ZERO));
            }
            float_box(a / b)
        }
        op::FLOORDIV => {
            if b == 0.0 {
                return Err(arithmetic_error(err::DIV_BY_ZERO));
            }
            float_box((a / b).floor())
        }
        // The modulo of the interpreter: `a - b * floor(a / b)`.
        op::MOD => {
            if b == 0.0 {
                return Err(arithmetic_error(err::MOD_BY_ZERO));
            }
            float_box(a - b * (a / b).floor())
        }
        op::POW => float_box(a.powf(b)),
        op::EQ => bool_box(a == b),
        op::NE => bool_box(a != b),
        op::LT => bool_box(a < b),
        op::LE => bool_box(a <= b),
        op::GT => bool_box(a > b),
        op::GE => bool_box(a >= b),
        _ => unreachable!("the caller refuses the other operators"),
    })
}

/// R12 on two boxes whose kinds a value of the language carries: the table
/// of 6.3, then the detail of the table of R10 for every other pair. `l`
/// and `r` are borrowed for the call; nothing here allocates (M3).
fn dynamic_binop(
    ctx: *mut AzroThread,
    op: i32,
    name: &str,
    l: &AzroValue,
    r: &AzroValue,
) -> Result<AzroValue, BinopFailure> {
    let type_error = |detail: String| BinopFailure::Type(detail);
    let unreadable = |error: heap::HeapError| {
        BinopFailure::Code(
            err::INTERNAL,
            internal(format_args!(
                "azro_dy_binop received a box of kind {} it cannot read: {}",
                kind::STR,
                error.text()
            )),
        )
    };
    // The detail of the table of R10 for a pair the interpreter refused.
    let refused = |thread: &mut AzroThread| match binop_type_error(thread, op, name, l, r) {
        Some(detail) => BinopFailure::Type(detail),
        None => BinopFailure::Code(
            err::INTERNAL,
            internal(format_args!(
                "azro_dy_binop received a {name} the language accepts"
            )),
        ),
    };
    // SAFETY: `ctx` is a live thread state of this runtime.
    let thread = unsafe { &mut *ctx };
    let (lk, rk) = (l.kind(), r.kind());
    let is_str = |k: u8| matches!(k, kind::STR_STATIC | kind::STR);
    let is_number = |k: u8| matches!(k, kind::INT | kind::FLOAT);
    let comparisons = matches!(op, op::EQ | op::NE | op::LT | op::LE | op::GT | op::GE);
    // `in` and `not in`: a string in a string; a list, a tuple or a dict on
    // the right is read by the service of its membership; any other right
    // operand and a left operand that is no string are refused.
    if matches!(op, op::IN | op::NOT_IN) {
        let found = if is_str(rk) {
            if !is_str(lk) {
                return Err(type_error("'in <str>' requires str operand".to_owned()));
            }
            with_string_bytes(thread, r, l, |text, part| {
                part.is_empty() || text.windows(part.len()).any(|window| window == part)
            })
            .map_err(unreadable)?
        } else if matches!(rk, kind::LIST | kind::TUPLE) {
            let mut byte = 0u8;
            // SAFETY: `ctx` is live; `r` and `l` are boxes borrowed for the
            // call; `byte` is a byte of this frame.
            let status = unsafe { azro_list_has(ctx, r, l, &mut byte) };
            if status != err::OK {
                return Err(BinopFailure::Recorded(status));
            }
            byte != 0
        } else if rk == kind::DICT {
            let mut byte = 0u8;
            // SAFETY: as above, through R32.
            let status = unsafe { azro_dict_has(ctx, r, l, &mut byte) };
            if status != err::OK {
                return Err(BinopFailure::Recorded(status));
            }
            byte != 0
        } else {
            return Err(type_error(format!(
                "cannot use 'in' on {}",
                type_name_of(thread, r)
            )));
        };
        return Ok(bool_box(found != (op == op::NOT_IN)));
    }
    // `is` and `is not` (X17). A box that carries a handle — a built string,
    // a list, a tuple, a dict, a class, an instance — is compared as R34
    // compares two boxes: the same object
    // through two handles that name one, another object otherwise, and never
    // the same as a box that carries no handle. The pairs without a handle
    // keep the rows of the table: two static strings by their bytes.
    if matches!(op, op::IS | op::IS_NOT) {
        let carries_handle = |value: &AzroValue| {
            matches!(
                value.kind(),
                kind::STR | kind::LIST | kind::TUPLE | kind::DICT | kind::CLASS | kind::INSTANCE
            )
        };
        let same = if carries_handle(l) || carries_handle(r) {
            let (a, b) = (element_of(ctx, l), element_of(ctx, r));
            match (a, b) {
                (Ok(a), Ok(b)) => heap::same_object(&a, &b)
                    .map_err(|error| BinopFailure::Recorded(record(ctx, error)))?,
                (Err(code), _) | (_, Err(code)) => return Err(BinopFailure::Recorded(code)),
            }
        } else {
            match (lk, rk) {
                (kind::NONE, kind::NONE) => true,
                (kind::INT, kind::INT) | (kind::BOOL, kind::BOOL) => l.payload == r.payload,
                (kind::FUNCTION, kind::FUNCTION) => l.payload == r.payload,
                _ if is_str(lk) && is_str(rk) => {
                    with_string_bytes(thread, l, r, order_of_bytes).map_err(unreadable)? == 0
                }
                _ => false,
            }
        };
        return Ok(bool_box(same != (op == op::IS_NOT)));
    }
    // Two strings: the comparisons by their bytes; `+` and `*` are the code
    // 14; any other operator names the string.
    if is_str(lk) && is_str(rk) {
        if comparisons {
            let order = with_string_bytes(thread, l, r, order_of_bytes).map_err(unreadable)?;
            return Ok(bool_box(order_answers(op, order)));
        }
        if op == op::ADD {
            // (B-74) Two strings concatenate through R18: a managed string
            // whose handle the caller releases through R19 (the plan of the
            // releases). R18 allocates and may collect (M3), as it does for
            // the concatenation the compiler proves.
            let mut out = boxed_invalid();
            // SAFETY: `ctx` is live; `l` and `r` are boxes borrowed for the
            // call; `out` is a 16-byte slot of this frame.
            let status = unsafe { azro_str_concat(ctx, l, r, &mut out) };
            if status != err::OK {
                return Err(BinopFailure::Recorded(status));
            }
            return Ok(out);
        }
        return Err(refused(thread));
    }
    // A string beside an `int`: the repetition goes through R55 (B-74), the
    // rest is the code 8.
    if (is_str(lk) && rk == kind::INT) || (lk == kind::INT && is_str(rk)) {
        if op == op::MUL {
            let (string, count) = if is_str(lk) {
                (l, r.payload as i64)
            } else {
                (r, l.payload as i64)
            };
            let mut out = boxed_invalid();
            // SAFETY: as above, through R55.
            let status = unsafe { azro_str_repeat(ctx, string, count, &mut out) };
            if status != err::OK {
                return Err(BinopFailure::Recorded(status));
            }
            return Ok(out);
        }
        return Err(refused(thread));
    }
    // Two `bool`: the equality and the three bitwise operators answer a
    // `bool`; every other operator takes them as the `int`s 0 and 1.
    if lk == kind::BOOL && rk == kind::BOOL {
        let (a, b) = (l.payload != 0, r.payload != 0);
        return Ok(match op {
            op::EQ => bool_box(a == b),
            op::NE => bool_box(a != b),
            op::BITAND => bool_box(a && b),
            op::BITOR => bool_box(a || b),
            op::BITXOR => bool_box(a ^ b),
            _ => {
                return dynamic_binop(
                    ctx,
                    op,
                    name,
                    &int_box(l.payload as i64),
                    &int_box(r.payload as i64),
                );
            }
        });
    }
    // Two numbers: two `int` keep their kind; a `float` beside either makes
    // the arithmetic one on `f64`, and the five operators a `float` does not
    // take are refused.
    if is_number(lk) && is_number(rk) {
        if lk == kind::INT && rk == kind::INT {
            return int_binop(op, l.payload as i64, r.payload as i64);
        }
        if matches!(op, op::BITAND | op::BITOR | op::BITXOR | op::SHL | op::SHR) {
            return Err(refused(thread));
        }
        let number = |value: &AzroValue| {
            if value.kind() == kind::INT {
                value.payload as i64 as f64
            } else {
                f64::from_bits(value.payload)
            }
        };
        return float_binop(op, number(l), number(r));
    }
    // Every other pair: the detail of the table of R10.
    Err(refused(thread))
}

/// R12: `azro_status_t azro_dy_binop(azro_thread_t* ctx, int32_t op, const azro_value_t* l, const azro_value_t* r, azro_value_t* out)`.
///
/// The dynamic binary operation (6.3; AZ-0354): the `apply_binop` of the
/// retired interpreter on the two boxes, for the operator code `op` of 6.1
/// (1 to 22). The translation emits a `dyn.binop` of an arithmetic code, of
/// `in` or of `not in` on two operands whose kinds it does not prove, with
/// no kind test of its own: this service decides at run time by the kinds
/// of the boxes. On `AZ_OK` the result box goes to `*out`: an `int`, a
/// `float` or a `bool`. The service allocates nothing on the managed heap
/// and never collects (M3); `l` and `r` are borrowed for the call.
///
/// The table of 6.3 row by row. Two `int`: `+`, `-` and `*` wrap; `/` is
/// the `float` of the true division and raises the code 1 for a zero
/// divisor; `//` and `%` are R5 and R6 (the codes 1 to 4); `**` gives the
/// wrapping `int` for an exponent of 0 or more and a `float` otherwise;
/// `&`, `|` and `^` are the integer operators; `<<` and `>>` raise the code
/// 9 outside 0 to 63. A `float` beside a `float` or an `int`: the arithmetic
/// on `f64` (AR-8 to AR-10: the code 1 for `/` and `//` and the code 3 for
/// `%` when the divisor is 0.0 or -0.0), the comparisons with the `int`
/// converted, and the code 8 for the five operators a `float` does not
/// take. Two `bool`: `==`, `!=`, `&`, `|` and `^` answer a `bool`, every
/// other operator takes them as the `int`s 0 and 1. Two strings: the six
/// comparisons by their bytes, the code 14 for `+`, the code 8 for any
/// other operator; a string beside an `int`: the code 14 for `*`, the code
/// 8 otherwise. `in` and `not in`: a string in a string is the membership of
/// R36. `is` and `is not`: true for two nulls, for two `int`, `bool` or
/// static `str` values of equal value and for two function boxes of the same
/// payload, false for every other pair (X17); a box that carries a handle
/// (a built string, a list, a tuple, a dict, a class, an instance) is
/// compared as R34 compares it: the same object through two handles that
/// name one, another object otherwise, never the same as a box that carries
/// none. Every other pair is the code
/// 8 with the detail of the table of R10 ([`binop_type_error`]): the one
/// spelling of the type errors of an operator.
///
/// The kinds the table does not name. A built string (`AZVK_STR`) is a
/// `str`. A list or a tuple on the right of `in` is read by R33 and a dict
/// by R32, the services the lowering calls directly when the translation
/// knows the kind: the `apply_binop` of the interpreter once the collections
/// existed. A class box or an instance, and the three collections under any
/// other operator, take the last row. The all-zero box, a kind no value
/// carries, a missing operand, a null `out` and a code outside 1 to 22 are
/// the error 7.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `l` and `r` point to boxes
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dy_binop(
    ctx: *mut AzroThread,
    op: i32,
    l: *const AzroValue,
    r: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dy_binop", || {
        let invalid = |what: &str| {
            set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dy_binop received {what}")),
            )
        };
        if out.is_null() {
            return invalid("a null out pointer");
        }
        let Some(name) = operator_name(op) else {
            return invalid(&format!("the operator code {op}"));
        };
        if op > op::IS_NOT {
            return invalid(&format!("the unary operator code {op}"));
        }
        // SAFETY: `l` and `r` point to boxes borrowed for the call.
        let (Some(left), Some(right)) = (unsafe { l.as_ref() }, unsafe { r.as_ref() }) else {
            return invalid("no operand");
        };
        for operand in [left, right] {
            if !carried_kind(operand.kind()) {
                return invalid(&format!("an operand of kind {}", operand.kind()));
            }
        }
        match dynamic_binop(ctx, op, name, left, right) {
            Ok(value) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = value };
                err::OK
            }
            Err(BinopFailure::Type(detail)) => set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError { msg: detail }.to_string(),
            ),
            Err(BinopFailure::Code(code, text)) => set_error(ctx, code, text),
            Err(BinopFailure::Recorded(code)) => code,
        }
    })
}

/// The truthiness of the box `v`, the `truthy` of the retired interpreter
/// (6.3, R15): a `bool` is itself; an `int` is truthy when not 0; a `float`
/// when not 0.0, so NaN is truthy; a string, static or built, when its byte
/// length, which the box carries above its kind byte (3.3), is not 0; the
/// null value never; a function, a native function, a class and an instance
/// always; a list, a tuple or a dict when not empty, its count read through
/// the handle of the box by the service of its length (R24, R29), whose code
/// is returned when the heap cannot read it.
fn truthy_of(ctx: *mut AzroThread, v: &AzroValue) -> Result<bool, i32> {
    Ok(match v.kind() {
        kind::BOOL | kind::INT => v.payload != 0,
        kind::FLOAT => f64::from_bits(v.payload) != 0.0,
        kind::STR_STATIC | kind::STR => v.meta >> 8 != 0,
        kind::NONE => false,
        kind::FUNCTION | kind::NATIVE_FUNCTION | kind::CLASS | kind::INSTANCE => true,
        kind::LIST | kind::TUPLE => {
            let mut len = 0u64;
            // SAFETY: `ctx` is a live thread state of this runtime; `v` is a
            // box borrowed for the call; `len` is an 8-byte slot of this frame.
            let status = unsafe { azro_list_len(ctx, std::ptr::from_ref(v), &mut len) };
            return if status == err::OK {
                Ok(len != 0)
            } else {
                Err(status)
            };
        }
        kind::DICT => {
            let mut len = 0u64;
            // SAFETY: as above, through R29.
            let status = unsafe { azro_dict_len(ctx, std::ptr::from_ref(v), &mut len) };
            return if status == err::OK {
                Ok(len != 0)
            } else {
                Err(status)
            };
        }
        _ => unreachable!("the caller refused the kinds no value carries"),
    })
}

/// R11: `azro_status_t azro_dy_unop(azro_thread_t* ctx, int32_t op, const azro_value_t* v, azro_value_t* out)`.
///
/// The dynamic unary operation (6.3; AZ-0360): the `apply_unaryop` of the
/// retired interpreter on the box `v`, for the operator code `op` of 6.1 (23
/// to 25). The translation emits a `dyn.unop` on an operand whose kind it
/// does not prove, with no kind test of its own: this service decides at run
/// time by the kind of the box. `AZOP_NEG` gives the `int` `-v`, wrapping, so
/// that the smallest `i64` stays the smallest; the `float` `-v`; or `-1` or
/// `0` for a `bool`. `AZOP_BITNOT` gives `!v` for an `int`, or `!0` or `!1`
/// for a `bool`. `AZOP_NOT` gives the negation of the answer of R15
/// ([`truthy_of`]), for any kind of value. Any other kind is `AZ_ERR_TYPE`
/// with `bad operand for unary <Op>: <type>`, the text R10 composes
/// ([`unop_type_error`]). On `AZ_OK` the result box goes to `*out`: an `int`,
/// a `float` or a `bool`, which carries no handle. The all-zero box, a kind
/// no value carries, a missing operand, a null `out` and a code outside 23
/// to 25 are `AZ_ERR_INTERNAL`. The service allocates nothing on the managed
/// heap and never collects (M3); `v` is borrowed for the call.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dy_unop(
    ctx: *mut AzroThread,
    op: i32,
    v: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dy_unop", || {
        let invalid = |what: &str| {
            set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dy_unop received {what}")),
            )
        };
        if out.is_null() {
            return invalid("a null out pointer");
        }
        if !(op::NEG..=op::BITNOT).contains(&op) {
            return invalid(&format!("the operator code {op}"));
        }
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return invalid("no operand");
        };
        if !carried_kind(value.kind()) {
            return invalid(&format!("an operand of kind {}", value.kind()));
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let name = operator_name(op).expect("a code of 23 to 25 has a name");
        if let Some(detail) = unop_type_error(thread, op, name, value) {
            return set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError { msg: detail }.to_string(),
            );
        }
        let result = match op {
            op::NEG => match value.kind() {
                kind::FLOAT => float_box(-f64::from_bits(value.payload)),
                kind::BOOL => int_box(-i64::from(value.payload != 0)),
                _ => int_box((value.payload as i64).wrapping_neg()),
            },
            // A `bool` is `!0` or `!1`: the complement of its `int`.
            op::BITNOT => int_box(!(value.payload as i64)),
            // `not`: the negation of the answer of R15. The service of a
            // collection may record a code; it stands as recorded.
            _ => match truthy_of(ctx, value) {
                Ok(truth) => bool_box(!truth),
                Err(code) => return code,
            },
        };
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe { *out = result };
        err::OK
    })
}

/// R15: `azro_status_t azro_dy_truthy(azro_thread_t* ctx, const azro_value_t* v, uint8_t* out)`.
///
/// The truthiness of a box (6.3; AZ-0360): the `truthy` of the retired
/// interpreter, by the kind of the box ([`truthy_of`]). The translation emits
/// a `dyn.truthy` for the condition of an `if`, a `while`, a `not` or an
/// operand of `and` / `or` on a value whose kind it does not prove. On
/// `AZ_OK` the service writes 1 or 0 to `*out`. The all-zero box, a kind no
/// value carries and a null `out` are `AZ_ERR_INTERNAL`; a list, a tuple or
/// a dict whose handle names no live collection answers the code its service
/// of length records. The service allocates nothing on the managed heap and
/// never collects (M3); `v` is borrowed for the call.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box borrowed
/// for the call; `out` is a caller-owned byte, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dy_truthy(
    ctx: *mut AzroThread,
    v: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_dy_truthy", || {
        let invalid = |what: &str| {
            set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dy_truthy received {what}")),
            )
        };
        if out.is_null() {
            return invalid("a null out pointer");
        }
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return invalid("no box");
        };
        if value.kind() == kind::INVALID {
            return invalid("an invalid box of kind 0");
        }
        if !carried_kind(value.kind()) {
            return invalid(&format!("a box of kind {}", value.kind()));
        }
        let truth = match truthy_of(ctx, value) {
            Ok(truth) => truth,
            Err(code) => return code,
        };
        // SAFETY: `out` is the caller's byte.
        unsafe { *out = u8::from(truth) };
        err::OK
    })
}

/// R37: `azro_status_t azro_err_not_indexable(azro_thread_t* ctx, const azro_value_t* v, uint8_t store)`.
///
/// The refusal of a subscript on a value of a kind the language does not
/// index (AZ-0099, TYPES-19). The lowering calls it on the branch of its
/// dispatch on the kind byte where the box is neither `AZVK_DICT`,
/// `AZVK_LIST`, `AZVK_STR_STATIC` nor `AZVK_STR`. It stores the code 8 with the detail
/// `<type> does not support indexing`, or `<type> does not support item
/// assignment` when `store` is nonzero, where `<type>` names the kind of the
/// box through [`kind_name`], and returns the code: the two texts of the
/// subscript of the retired interpreter (`do_index` and the item
/// assignment). The all-zero box `AZVK_INVALID` and a null pointer are
/// `AZ_ERR_INTERNAL`, as for R16. The service allocates nothing and never
/// collects (M3); `v` is borrowed for the call.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box
/// borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_err_not_indexable(
    ctx: *mut AzroThread,
    v: *const AzroValue,
    store: u8,
) -> i32 {
    guarded(ctx, "azro_err_not_indexable", || {
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_err_not_indexable received no box")),
            );
        };
        let kind = value.kind();
        if kind == kind::INVALID {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_err_not_indexable received an invalid box of kind 0"
                )),
            );
        }
        let msg = if store == 0 {
            format!("{} does not support indexing", kind_name(kind))
        } else {
            format!("{} does not support item assignment", kind_name(kind))
        };
        set_error(ctx, err::TYPE, RuntimeError::TypeError { msg }.to_string())
    })
}

/// The list the box `list` names, for the services R24 to R27: a box of kind
/// `AZVK_LIST` whose handle names a live list container. A box of another
/// kind of a value is refused with the type error `expected list, got
/// <type>` (the mirror of the condition F2 of the review VERIFY-53): the
/// lowering reads an element of a value whose kind the translation could not
/// know, as a value read from a dict. The all-zero box, a box of an internal
/// kind of the heap and a null pointer are an internal error (`service`
/// names the caller in the detail); a handle that names no live slot, or the
/// slot of an object of another kind, is refused by the heap with the error
/// 7, or the error 14 on a target without a heap.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` points to a box
/// borrowed for the call.
unsafe fn list_box(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    service: &str,
    tuple: bool,
) -> Result<Rooted<heap::ManagedList>, i32> {
    // SAFETY: `list` points to a box borrowed for the call.
    let Some(value) = (unsafe { list.as_ref() }) else {
        return Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no list box")),
        ));
    };
    let kind = value.kind();
    if kind != kind::LIST && !(tuple && kind == kind::TUPLE) {
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return Err(set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "{service} received an invalid box of kind {kind}"
                )),
            ));
        }
        return Err(set_error(
            ctx,
            err::TYPE,
            RuntimeError::TypeError {
                msg: format!("expected list, got {}", kind_name(kind)),
            }
            .to_string(),
        ));
    }
    // SAFETY: `ctx` is a live thread state of this runtime.
    heap::list_of_handle(unsafe { &mut *ctx }, value.payload).map_err(|error| error.code())
}

/// The element at `index` of a list of `len` elements, as R25 and R26 read
/// it: a negative index counts from the end (`-1` is the last element);
/// `None` when the index names no element.
fn element_index(index: i64, len: usize) -> Option<usize> {
    let real = if index < 0 { index + len as i64 } else { index };
    (real >= 0 && real < len as i64).then_some(real as usize)
}

/// Stores the code 17 with the text of the retired interpreter, for the index
/// `index` written and a list of `len` elements.
fn index_error(ctx: *mut AzroThread, index: i64, len: usize) -> i32 {
    set_error(
        ctx,
        err::INDEX,
        heap::HeapError::Index { index, len }.text(),
    )
}

/// R23: `azro_status_t azro_list_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* elements, azro_value_t* out)`.
///
/// Builds a list of the `count` element boxes at `elements`, on the managed
/// heap, and roots its container in a new handle slot of the calling thread;
/// on `AZ_OK` it writes to `*out` the box of kind `AZVK_LIST` (6) whose
/// `payload` is that handle, with nothing above the kind byte (the box
/// carries no length). Each element is a box: of a kind that carries no
/// handle it is stored as its two words; of kind `AZVK_STR`, `AZVK_LIST` or
/// `AZVK_DICT` its handle is resolved to the reference of its object, which
/// the list keeps alive from then on. Every element is validated before
/// anything is allocated (A9): the all-zero box, a reserved kind, a handle
/// that names no live slot or the slot of an object of another kind are
/// `AZ_ERR_INTERNAL` and root nothing. A count above 1,000,000 is
/// `AZ_ERR_SIZE_LIMIT` (13), tested before anything is allocated. The
/// service may collect: the allocation of the container and of the storage,
/// and a growth, run every collection MMTk can before they answer the error
/// 15 (`AZ_ERR_OUT_OF_MEMORY`), and each element is resolved again right
/// before its store, since a pause moves the object its handle names (M1,
/// M2). On a failure nothing is written to `out` and no handle stays
/// registered (A4); on a target without a managed heap the service raises
/// the error 14. The handle of the container belongs to the frame that
/// called, which releases it through R19 on every exit (the rule of the
/// handle).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `elements` points to
/// `count` boxes borrowed for the call; `out` is a caller-owned 16-byte slot,
/// written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_new(
    ctx: *mut AzroThread,
    count: u64,
    elements: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_list_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        // 13 before anything is allocated (D-C12).
        if count as usize > heap::COLLECTION_LIMIT {
            return set_error(
                ctx,
                err::SIZE_LIMIT,
                heap::HeapError::SizeLimit {
                    limit: heap::COLLECTION_LIMIT,
                }
                .text(),
            );
        }
        if count > 0 && elements.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_new received a null element array")),
            );
        }
        // SAFETY: `elements` points to `count` boxes borrowed for the call;
        // a null pointer with no element is the empty slice.
        let boxes = unsafe {
            if count == 0 {
                &[][..]
            } else {
                std::slice::from_raw_parts(elements, count as usize)
            }
        };
        // A9: every element is validated before the first allocation.
        for value in boxes {
            if let Err(error) = heap::element_of_box(thread, value) {
                return error.code();
            }
        }
        let list = match heap::new_list(thread, (count as usize).max(heap::FIRST_LIST_CAPACITY)) {
            Ok(list) => list,
            Err(error) => return error.code(),
        };
        for value in boxes {
            // The allocation above and the growths below may have run a
            // pause that moved the objects the handles name: each element is
            // resolved again right before its store (M1, M2).
            let appended = heap::element_of_box(thread, value)
                .and_then(|element| heap::list_append(thread, &list, element));
            if let Err(error) = appended {
                // A4: nothing stays rooted for a list that was not built.
                let _ = list.remove(thread);
                return error.code();
            }
        }
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe {
            *out = AzroValue {
                meta: u64::from(kind::LIST),
                payload: list.handle().bits(),
            }
        };
        err::OK
    })
}

/// R45: `azro_status_t azro_tuple_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* elements, azro_value_t* out)`.
///
/// Builds a tuple of the `count` element boxes at `elements`, on the managed
/// heap, and roots its container in a new handle slot of the calling thread;
/// on `AZ_OK` it writes to `*out` the box of kind `AZVK_TUPLE` (8) whose
/// `payload` is that handle, with nothing above the kind byte (AZ-0159). The
/// contract is that of R23: every element is validated before anything is
/// allocated (A9), a count above 1,000,000 is `AZ_ERR_SIZE_LIMIT` (13),
/// an exhausted heap is `AZ_ERR_OUT_OF_MEMORY` (15) with nothing rooted
/// (A4), an element it cannot store is `AZ_ERR_INTERNAL` and a target without
/// a managed heap raises the error 14. The storage holds exactly `count`
/// elements (the decision (445)): a tuple is never stored into after its
/// creation. On a failure nothing is written to `out` and no handle stays
/// registered. The handle of the container belongs to the frame that called,
/// which releases it through R19 on every exit (the rule of the handle).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `elements` points to
/// `count` boxes borrowed for the call; `out` is a caller-owned 16-byte slot,
/// written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_tuple_new(
    ctx: *mut AzroThread,
    count: u64,
    elements: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_tuple_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        // 13 before anything is allocated.
        if count as usize > heap::COLLECTION_LIMIT {
            return set_error(
                ctx,
                err::SIZE_LIMIT,
                heap::HeapError::SizeLimit {
                    limit: heap::COLLECTION_LIMIT,
                }
                .text(),
            );
        }
        if count > 0 && elements.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_tuple_new received a null element array")),
            );
        }
        // SAFETY: `elements` points to `count` boxes borrowed for the call;
        // a null pointer with no element is the empty slice.
        let boxes = unsafe {
            if count == 0 {
                &[][..]
            } else {
                std::slice::from_raw_parts(elements, count as usize)
            }
        };
        match heap::new_tuple(thread, boxes) {
            Ok(tuple) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe {
                    *out = AzroValue {
                        meta: u64::from(kind::TUPLE),
                        payload: tuple.handle().bits(),
                    }
                };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R24: `azro_status_t azro_list_len(azro_thread_t* ctx, const azro_value_t* list, uint64_t* out)`.
///
/// Writes the number of elements of the list to `*out` on `AZ_OK`: the count
/// in the header word of the container, read through its handle. The service
/// allocates nothing and never collects (M3). A box of another kind of a
/// value is `AZ_ERR_TYPE` (8) with `expected list, got <type>`; the all-zero
/// box and a handle that names no live list are `AZ_ERR_INTERNAL`; on a
/// target without a managed heap the service raises
/// the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` points to a box
/// borrowed for the call; `out` is a caller-owned 8-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_len(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    out: *mut u64,
) -> i32 {
    guarded(ctx, "azro_list_len", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_len", true) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_len received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::list_len(unsafe { &mut *ctx }, &list) {
            Ok(len) => {
                // SAFETY: `out` is the caller's 8-byte slot.
                unsafe { *out = len as u64 };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R25: `azro_status_t azro_list_get(azro_thread_t* ctx, const azro_value_t* list, int64_t index, azro_value_t* out)`.
///
/// Writes the box of the element at `index` to `*out` on `AZ_OK`. A negative
/// index counts from the end (`-1` is the last element). An index that names
/// no element is `AZ_ERR_INDEX` (17), with the text of the retired
/// interpreter: the index as written and the length of the list. The type
/// of the index is not its error: the lowering calls R16 first for an index
/// it cannot prove an `int` (D-C6). An element of a kind that carries a
/// handle (`AZVK_STR`, `AZVK_LIST`, `AZVK_DICT`) comes back as a box whose
/// handle is a **new** root slot of the calling thread, naming the object of
/// the element, so that the box stays valid after the call (the reference
/// the heap holds is valid only until the next collection-capable call, M2);
/// a managed string also carries its byte length above its kind byte, read
/// from its object. An element of any other kind comes back as its two
/// words, with no handle. The service allocates nothing on the managed heap
/// and never collects (M3); a reference element takes a root slot, which is
/// host memory. A box of another kind of a value is `AZ_ERR_TYPE` (8) with
/// `expected list, got <type>`; the all-zero box and a handle that names no
/// live list are `AZ_ERR_INTERNAL`; on a target without a managed heap the
/// service raises the error 14. The handle a read creates belongs
/// to the frame that called, which releases it through R19 on every exit
/// (the rule of the handle).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_get(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    index: i64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_list_get", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_get", true) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_get received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let len = match heap::list_len(thread, &list) {
            Ok(len) => len,
            Err(error) => return error.code(),
        };
        let Some(position) = element_index(index, len) else {
            return index_error(ctx, index, len);
        };
        let read = heap::list_get(thread, &list, position)
            .and_then(|element| heap::box_of_element(thread, element));
        match read {
            Ok(box_) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R26: `azro_status_t azro_list_set(azro_thread_t* ctx, const azro_value_t* list, int64_t index, const azro_value_t* value)`.
///
/// Stores the box `*value` as the element at `index` of the list, which
/// replaces the element there: the heap resolves the handle of a value of a
/// kind that carries one before the store, and runs the barrier of the
/// collector on the reference word before it. A negative index counts from
/// the end; an index that names no element is `AZ_ERR_INDEX` (17) and
/// changes nothing (an index is not a size: the list does not grow). The
/// value is any box R23 admits as an element; another is `AZ_ERR_INTERNAL`,
/// as are the all-zero box and a handle that names no live list; a box of
/// another kind of a value for the list is `AZ_ERR_TYPE` (8) with `expected
/// list, got <type>`. The service allocates nothing and never collects
/// (M3). On a target without a managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` and `value` point to
/// boxes borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_set(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    index: i64,
    value: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_list_set", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_set", false) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let len = match heap::list_len(thread, &list) {
            Ok(len) => len,
            Err(error) => return error.code(),
        };
        let Some(position) = element_index(index, len) else {
            return index_error(ctx, index, len);
        };
        // SAFETY: `value` points to a box borrowed for the call.
        let Some(value) = (unsafe { value.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_set received no value box")),
            );
        };
        // The handle of the value is resolved here, before the store.
        let stored = heap::element_of_box(thread, value)
            .and_then(|element| heap::list_set(thread, &list, position, element));
        match stored {
            Ok(()) => err::OK,
            Err(error) => error.code(),
        }
    })
}

/// R27: `azro_status_t azro_list_append(azro_thread_t* ctx, const azro_value_t* list, const azro_value_t* value)`.
///
/// Appends the box `*value` to the list as its last element. When the count
/// equals the capacity the list grows first: a new storage object is
/// allocated, which may run a collection; the old one is left to the
/// collector. A count that would pass 1,000,000 is `AZ_ERR_SIZE_LIMIT` (13),
/// tested before anything is allocated; a heap that cannot hold the growth
/// is `AZ_ERR_OUT_OF_MEMORY` (15), after every collection MMTk could run,
/// with the list unchanged. The value is any box R23 admits as an element;
/// another is `AZ_ERR_INTERNAL`, as are the all-zero box and a handle that
/// names no live list; a box of another kind of a value for the list is
/// `AZ_ERR_TYPE` (8) with `expected list, got <type>`. The service may
/// allocate and may collect (M3): the container is read again through its
/// handle after the allocation (M2). On a target without a managed heap the
/// service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` and `value` point to
/// boxes borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_append(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    value: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_list_append", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_append", false) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        // SAFETY: `value` points to a box borrowed for the call.
        let Some(value) = (unsafe { value.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_append received no value box")),
            );
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let appended = heap::element_of_box(thread, value)
            .and_then(|element| heap::list_append(thread, &list, element));
        match appended {
            Ok(_) => err::OK,
            Err(error) => error.code(),
        }
    })
}

/// Whether the retired interpreter indexes a value of the kind `kind` with
/// an int: `do_index` at `41a2eb2` reads a list, a tuple or a string through
/// `as_int` of the index (`crates/azro-interpreter/src/lib.rs:2908-2941`).
fn indexed_with_an_int(kind: u8) -> bool {
    matches!(kind, kind::LIST | 8 | kind::STR_STATIC | kind::STR)
}

/// Whether the retired interpreter reads a value of the kind `kind` as an
/// index: `as_int` (`crates/azro-interpreter/src/lib.rs:759-764`) accepts an
/// `int` and a `bool`, and refuses any other kind with `expected int, got
/// <type>`.
fn reads_as_an_index(kind: u8) -> bool {
    matches!(kind, kind::INT | kind::BOOL)
}

/// The dict the box `dict` names, for the services R29 to R32: a box of kind
/// `AZVK_DICT` whose handle names a live dict container. A box of another
/// kind of a value is refused with the type error `expected dict, got <type>`
/// (the condition F2 of the review VERIFY-53): a `str` key indexes a dict
/// alone in the language, and generated code reaches these services with a
/// box of a kind the translation could not know, as a value read from a dict.
/// `key_kind`, the kind of the key for the services reached with one (R30,
/// R31), makes a box of a kind the retired interpreter indexes with an int
/// refuse a key that is no index with `expected int, got <type of the key>`,
/// the text of the interpreter (the decision (312) on the condition 1 of
/// VERIFY-56).
/// The all-zero box, a box of an internal kind of the heap and a null
/// pointer are an internal error (`service` names the caller in the detail);
/// a handle that names no live slot, or the slot of an object of another
/// kind, is refused by the heap with the error 7, or the error 14 on a target
/// without a heap.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict` points to a box
/// borrowed for the call.
unsafe fn dict_box(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    key_kind: Option<u8>,
    service: &str,
) -> Result<Rooted<heap::ManagedDict>, i32> {
    // SAFETY: `dict` points to a box borrowed for the call.
    let Some(value) = (unsafe { dict.as_ref() }) else {
        return Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no dict box")),
        ));
    };
    let kind = value.kind();
    if kind != kind::DICT {
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return Err(set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "{service} received an invalid box of kind {kind}"
                )),
            ));
        }
        // A box of a kind the retired interpreter indexes with an int,
        // reached with a key that is no index: the interpreter refused the
        // key by name (`do_index` calls `as_int`: `expected int, got
        // <type>`), and so does the service (the decision (312) on the
        // condition 1 of VERIFY-56). A key the interpreter reads an element
        // with is refused by the kind of the box, as every other box is.
        if let Some(key_kind) = key_kind
            && indexed_with_an_int(kind)
            && !reads_as_an_index(key_kind)
        {
            return Err(set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError {
                    msg: format!("expected int, got {}", kind_name(key_kind)),
                }
                .to_string(),
            ));
        }
        return Err(set_error(
            ctx,
            err::TYPE,
            RuntimeError::TypeError {
                msg: format!("expected dict, got {}", kind_name(kind)),
            }
            .to_string(),
        ));
    }
    // SAFETY: `ctx` is a live thread state of this runtime.
    heap::dict_of_handle(unsafe { &mut *ctx }, value.payload).map_err(|error| error.code())
}

/// Stores the code and the text of `error` in the thread state and returns
/// the code: for a refusal of an entry of the heap that records none itself
/// (an unhashable key, the limit of a collection, an absent key).
fn record(ctx: *mut AzroThread, error: heap::HeapError) -> i32 {
    set_error(ctx, error.code(), error.text())
}

/// The element the box `value` builds, resolved through the heap; a box the
/// heap refuses is recorded as the error 7 (A9).
fn element_of(ctx: *mut AzroThread, value: &AzroValue) -> Result<heap::Element, i32> {
    // SAFETY: `ctx` is a live thread state of this runtime.
    heap::element_of_box(unsafe { &mut *ctx }, value).map_err(|error| error.code())
}

/// R28: `azro_status_t azro_dict_new(azro_thread_t* ctx, uint64_t count, const azro_value_t* keys, const azro_value_t* values, azro_value_t* out)`.
///
/// Builds a dict of the `count` pairs of key and value boxes at `keys` and
/// `values`, on the managed heap, and roots its container in a new handle
/// slot of the calling thread; on `AZ_OK` it writes to `*out` the box of kind
/// `AZVK_DICT` (7) whose `payload` is that handle, with nothing above the kind
/// byte (the box carries no length). The storage holds
/// `max(2 × count rounded up to a power of two, 8)` entries, at most the
/// largest capacity of a dict, and every pair is
/// inserted through R31: a key equal to an earlier one replaces its value.
/// Every key and value is validated before anything is allocated (A9): the
/// all-zero box, a reserved kind, a handle that names no live slot or the
/// slot of an object of another kind are `AZ_ERR_INTERNAL`; a key of a kind
/// the language refuses (a list, a dict, a function) is `AZ_ERR_TYPE` (8)
/// with `unhashable type: <type>` (D-C8). A count above 1,000,000 is
/// `AZ_ERR_SIZE_LIMIT` (13), tested before anything is allocated. The service
/// may collect: each pair is resolved again right before its store, since a
/// pause moves the object its handle names (M1, M2). On a failure nothing is
/// written to `out` and no handle stays registered (A4); on a target without
/// a managed heap the service raises the error 14. The handle of the
/// container belongs to the frame that called, which releases it through R19
/// on every exit (the rule of the handle).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `keys` and `values` point to
/// `count` boxes borrowed for the call; `out` is a caller-owned 16-byte slot,
/// written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_new(
    ctx: *mut AzroThread,
    count: u64,
    keys: *const AzroValue,
    values: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dict_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        // 13 before anything is allocated (D-C12).
        if count as usize > heap::COLLECTION_LIMIT {
            return record(
                ctx,
                heap::HeapError::SizeLimit {
                    limit: heap::COLLECTION_LIMIT,
                },
            );
        }
        if count > 0 && (keys.is_null() || values.is_null()) {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_dict_new received a null key or value array"
                )),
            );
        }
        // SAFETY: `keys` and `values` point to `count` boxes borrowed for the
        // call; null pointers with no pair are the empty slices.
        let (keys, values) = unsafe {
            if count == 0 {
                (&[][..], &[][..])
            } else {
                (
                    std::slice::from_raw_parts(keys, count as usize),
                    std::slice::from_raw_parts(values, count as usize),
                )
            }
        };
        // A9: every key and value is validated, and every key hashed, before
        // the first allocation.
        for value in keys.iter().chain(values) {
            if let Err(code) = element_of(ctx, value) {
                return code;
            }
        }
        for key in keys {
            match element_of(ctx, key)
                .and_then(|key| heap::hash_of_key(thread, &key).map_err(|error| record(ctx, error)))
            {
                Ok(_) => {}
                Err(code) => return code,
            }
        }
        let capacity = (2 * count as usize)
            .max(1)
            .next_power_of_two()
            .clamp(heap::FIRST_DICT_CAPACITY, heap::MAX_DICT_CAPACITY);
        let dict = match heap::new_dict(thread, capacity) {
            Ok(dict) => dict,
            Err(error) => return error.code(),
        };
        for (key, value) in keys.iter().zip(values) {
            // The allocation above and the growths below may have run a pause
            // that moved the objects the handles name: each pair is resolved
            // again right before its store (M1, M2).
            let stored = element_of(ctx, key).and_then(|key| {
                element_of(ctx, value).and_then(|value| {
                    heap::dict_set(thread, &dict, key, value).map_err(|error| record(ctx, error))
                })
            });
            if stored.is_err() {
                // A4: nothing stays rooted for a dict that was not built.
                let _ = dict.remove(thread);
                return unsafe { ctx.as_ref() }
                    .map(|thread| thread.pending_error)
                    .unwrap_or(err::INTERNAL);
            }
        }
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe {
            *out = AzroValue {
                meta: u64::from(kind::DICT),
                payload: dict.handle().bits(),
            }
        };
        err::OK
    })
}

/// R29: `azro_status_t azro_dict_len(azro_thread_t* ctx, const azro_value_t* dict, uint64_t* out)`.
///
/// Writes the number of entries of the dict to `*out` on `AZ_OK`: the count
/// in the header word of the container, read through its handle. The service
/// allocates nothing and never collects (M3). A box of another kind of a
/// value is `AZ_ERR_TYPE` (8) with `expected dict, got <type>` (the condition
/// F2 of the review VERIFY-53); the all-zero box and a handle that names no
/// live dict are `AZ_ERR_INTERNAL`; on a target without a managed heap the
/// service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict` points to a box
/// borrowed for the call; `out` is a caller-owned 8-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_len(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    out: *mut u64,
) -> i32 {
    guarded(ctx, "azro_dict_len", || {
        // SAFETY: `ctx` is live and `dict` points to a box, per the contract.
        let dict = match unsafe { dict_box(ctx, dict, None, "azro_dict_len") } {
            Ok(dict) => dict,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_len received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        match heap::dict_len(unsafe { &mut *ctx }, &dict) {
            Ok(len) => {
                // SAFETY: `out` is the caller's 8-byte slot.
                unsafe { *out = len as u64 };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R30: `azro_status_t azro_dict_get(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, azro_value_t* out)`.
///
/// Writes the box of the value of the entry whose key equals `*key` to `*out`
/// on `AZ_OK`. Two keys are equal when `==` says so in the language: `1` and
/// `1.0` are one key, a string equals the string of its bytes (the decision
/// (161)). An absent key is `AZ_ERR_KEY` (18) with the text of the retired
/// interpreter, ``key not found: `<key>` ``, the key as the language prints
/// it. A key of a kind the language refuses is `AZ_ERR_TYPE` (8) with
/// `unhashable type: <type>` (D-C8). A value of a kind that carries a handle
/// (`AZVK_STR`, `AZVK_LIST`, `AZVK_DICT`) comes back as a box whose handle is
/// a **new** root slot of the calling thread, released through R19 by the
/// frame that called (the rule of the handle); a value of any other kind
/// comes back as its two words. The service allocates nothing on the managed
/// heap and never collects (M3); a reference value takes a root slot, which
/// is host memory. A box of another kind of a value for the dict is
/// `AZ_ERR_TYPE` (8) with `expected dict, got <type>`, or with `expected
/// int, got <type of the key>` for a box of a kind the retired interpreter
/// indexes with an int reached with a key that is no index: the case
/// `dict_key_type_error` of the corpus fails here with `expected int, got
/// str`; the all-zero box, a
/// value box the heap refuses and a handle that names no live dict are
/// `AZ_ERR_INTERNAL`; on a target without a managed heap the service raises
/// the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict` and `key` point to
/// boxes borrowed for the call; `out` is a caller-owned 16-byte slot, written
/// only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_get(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    key: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dict_get", || {
        // SAFETY: `ctx` is live and `dict` points to a box, per the contract.
        // The kind of the key decides the text of the refusal of a box of a
        // kind the interpreter indexes with an int; a null key has none.
        let key_kind = unsafe { key.as_ref() }.map(|key| key.kind());
        let dict = match unsafe { dict_box(ctx, dict, key_kind, "azro_dict_get") } {
            Ok(dict) => dict,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_get received a null out pointer")),
            );
        }
        // SAFETY: `key` points to a box borrowed for the call.
        let Some(key) = (unsafe { key.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_get received no key box")),
            );
        };
        let key = match element_of(ctx, key) {
            Ok(key) => key,
            Err(code) => return code,
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let read = heap::dict_get(thread, &dict, key)
            .map_err(|error| record(ctx, error))
            .and_then(|value| heap::box_of_element(thread, value).map_err(|error| error.code()));
        match read {
            Ok(box_) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R31: `azro_status_t azro_dict_set(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, const azro_value_t* value)`.
///
/// Stores the box `*value` in the dict under the key `*key`: the value of an
/// equal key present is replaced; otherwise the pair is inserted and the
/// count grows by one. When the live entries reach seven eighths of the
/// capacity the dict grows first: a new storage object is allocated, which
/// may run a collection, and every pair is hashed again into it; the old one
/// is left to the collector. A count that would pass 1,000,000 is
/// `AZ_ERR_SIZE_LIMIT` (13), tested before anything is allocated; a heap that
/// cannot hold the growth is `AZ_ERR_OUT_OF_MEMORY` (15), with the dict
/// unchanged. A key of a kind the language refuses is `AZ_ERR_TYPE` (8) with
/// `unhashable type: <type>`. The key and the value are any boxes R28 admits;
/// another is `AZ_ERR_INTERNAL`, as are the all-zero box and a handle that
/// names no live dict; a box of another kind of a value for the dict is
/// `AZ_ERR_TYPE` (8) with `expected dict, got <type>`, or with `expected
/// int, got <type of the key>` for a box of a kind the retired interpreter
/// indexes with an int and a key that is no index (as R30). The service may
/// allocate and may collect (M3): the container is read again through its
/// handle after the allocation (M2). On a target without a managed heap the
/// service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict`, `key` and `value`
/// point to boxes borrowed for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_set(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    key: *const AzroValue,
    value: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_dict_set", || {
        // SAFETY: `ctx` is live and `dict` points to a box, per the contract.
        // The kind of the key, as in R30.
        let key_kind = unsafe { key.as_ref() }.map(|key| key.kind());
        let dict = match unsafe { dict_box(ctx, dict, key_kind, "azro_dict_set") } {
            Ok(dict) => dict,
            Err(code) => return code,
        };
        // SAFETY: `key` and `value` point to boxes borrowed for the call.
        let (Some(key), Some(value)) = (unsafe { key.as_ref() }, unsafe { value.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_dict_set received no key or no value box"
                )),
            );
        };
        let stored = element_of(ctx, key).and_then(|key| {
            element_of(ctx, value).and_then(|value| {
                // SAFETY: `ctx` is a live thread state of this runtime.
                heap::dict_set(unsafe { &mut *ctx }, &dict, key, value)
                    .map_err(|error| record(ctx, error))
            })
        });
        match stored {
            Ok(_) => err::OK,
            Err(code) => code,
        }
    })
}

/// R32: `azro_status_t azro_dict_has(azro_thread_t* ctx, const azro_value_t* dict, const azro_value_t* key, uint8_t* out)`.
///
/// Writes 1 to `*out` when the dict holds an entry whose key equals `*key`
/// and 0 otherwise, on `AZ_OK`: the `in` of the language on a dict, which
/// raises nothing for an absent key. The equality and the refusals of the key
/// are those of R30. The service allocates nothing and never collects (M3).
/// On a target without a managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict` and `key` point to
/// boxes borrowed for the call; `out` is a caller-owned byte, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_has(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    key: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_dict_has", || {
        // SAFETY: `ctx` is live and `dict` points to a box, per the contract.
        let dict = match unsafe { dict_box(ctx, dict, None, "azro_dict_has") } {
            Ok(dict) => dict,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_has received a null out pointer")),
            );
        }
        // SAFETY: `key` points to a box borrowed for the call.
        let Some(key) = (unsafe { key.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_has received no key box")),
            );
        };
        let key = match element_of(ctx, key) {
            Ok(key) => key,
            Err(code) => return code,
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let has =
            heap::dict_has(unsafe { &mut *ctx }, &dict, key).map_err(|error| record(ctx, error));
        match has {
            Ok(has) => {
                // SAFETY: `out` is the caller's byte.
                unsafe { *out = u8::from(has) };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R33: `azro_status_t azro_list_has(azro_thread_t* ctx, const azro_value_t* list, const azro_value_t* element, uint8_t* out)`.
///
/// Writes 1 to `*out` when an element of the list equals `*element` and 0
/// otherwise, on `AZ_OK`: the `in` of the language on a list, which raises
/// nothing for an absent element. The equality of an element is that of R35,
/// inside its walk: a tuple element of the list compares by its elements
/// with a tuple `*element` (AZ-0159, the decision (472)), as the retired
/// interpreter answers for `(1, 2) in [(1, 2)]`. A box of kind `AZVK_TUPLE`
/// is admitted as the collection, read as a list is (`2 in (1, 2)`); a box of
/// any other kind than a list is the error 8 (`expected list, got <kind>`);
/// the all-zero box, a reserved kind, a handle that names no live slot and a
/// null `out` are the error 7. The service allocates nothing and never
/// collects (M3); no store, no barrier. On a target without a managed heap
/// the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` and `element` point
/// to boxes borrowed for the call; `out` is a caller-owned byte, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_has(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    element: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_list_has", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_has", true) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_has received a null out pointer")),
            );
        }
        // SAFETY: `element` points to a box borrowed for the call.
        let Some(element) = (unsafe { element.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_has received no element box")),
            );
        };
        let element = match element_of(ctx, element) {
            Ok(element) => element,
            Err(code) => return code,
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let has = heap::list_has(unsafe { &mut *ctx }, &list, element);
        match has {
            Ok(has) => {
                // SAFETY: `out` is the caller's byte.
                unsafe { *out = u8::from(has) };
                err::OK
            }
            Err(error) => record(ctx, error),
        }
    })
}

/// R34: `azro_status_t azro_is_same(azro_thread_t* ctx, const azro_value_t* a, const azro_value_t* b, uint8_t* out)`.
///
/// Writes 1 to `*out` when the boxes `*a` and `*b` name the same object and 0
/// otherwise, on `AZ_OK`: the `is` of the language on two boxes (M4). Two
/// boxes that carry a handle (`AZVK_STR`, `AZVK_LIST`, `AZVK_DICT`) name the
/// same object when the references their slots hold at the call are equal;
/// two boxes that carry none are the same value when their kinds and their
/// words are equal, so `null is null`; a box that carries a handle and a box
/// that carries none are never the same. The all-zero box, a reserved kind
/// and a handle that names no live slot, or the slot of an object of another
/// kind, are the error 7; a null `out` is the error 7. The service allocates
/// nothing and never collects (M3); no store, no barrier. On a target without
/// a managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `a` and `b` point to boxes
/// borrowed for the call; `out` is a caller-owned byte, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_is_same(
    ctx: *mut AzroThread,
    a: *const AzroValue,
    b: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_is_same", || {
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_is_same received a null out pointer")),
            );
        }
        // SAFETY: `a` and `b` point to boxes borrowed for the call.
        let (Some(a), Some(b)) = (unsafe { a.as_ref() }, unsafe { b.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_is_same received no box")),
            );
        };
        let same = element_of(ctx, a).and_then(|a| {
            element_of(ctx, b)
                .and_then(|b| heap::same_object(&a, &b).map_err(|error| record(ctx, error)))
        });
        match same {
            Ok(same) => {
                // SAFETY: `out` is the caller's byte.
                unsafe { *out = u8::from(same) };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R35: `azro_status_t azro_value_eq(azro_thread_t* ctx, const azro_value_t* a, const azro_value_t* b, uint8_t* out)`.
///
/// Writes 1 to `*out` when the values `*a` and `*b` are equal and 0 otherwise,
/// on `AZ_OK`: the `==` of the language on two boxes. Two numbers compare as
/// `double`s (the decision (161)); two strings by their bytes; two lists when
/// their elements are equal in order; two dicts when every key of one is a
/// key of the other with an equal value; two tuples met INSIDE that walk, as
/// elements of the lists compared, when their elements are equal in order
/// (AZ-0159, the decision (472): `[(1, 2)] == [(1, 2)]` is true), while a
/// list and a tuple are never equal; a function is equal to itself alone;
/// values of different kinds are never equal. Two boxes of kind `AZVK_TUPLE`
/// as the OPERANDS of the service are refused before any walk with the error
/// 3 (`type error: unsupported operand types for Eq: tuple and tuple`), the
/// text of the retired interpreter (the decision (439)). Two references to
/// one object are equal without a walk; a path of distinct containers nested
/// deeper than the limit of the heap is the error 9 (`value error: comparison
/// nested deeper than 512`). The all-zero box, a reserved kind and a handle
/// that names no live slot are the error 7; a null `out` is the error 7. The
/// service allocates nothing and never collects (M3); no store, no barrier.
/// On a target without a managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `a` and `b` point to boxes
/// borrowed for the call; `out` is a caller-owned byte, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_value_eq(
    ctx: *mut AzroThread,
    a: *const AzroValue,
    b: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_value_eq", || {
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_value_eq received a null out pointer")),
            );
        }
        // SAFETY: `a` and `b` point to boxes borrowed for the call.
        let (Some(a), Some(b)) = (unsafe { a.as_ref() }, unsafe { b.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_value_eq received no box")),
            );
        };
        // A tuple operand is refused before any walk (AZ-0159, the decision
        // (439)): the text of the retired interpreter, naming the operator
        // and the kinds of the two operands.
        if a.kind() == kind::TUPLE || b.kind() == kind::TUPLE {
            return set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError {
                    msg: format!(
                        "unsupported operand types for Eq: {} and {}",
                        kind_name(a.kind()),
                        kind_name(b.kind())
                    ),
                }
                .to_string(),
            );
        }
        let equal = element_of(ctx, a).and_then(|a| {
            element_of(ctx, b).and_then(|b| {
                heap::values_equal(unsafe { &*ctx }, &a, &b).map_err(|error| record(ctx, error))
            })
        });
        match equal {
            Ok(equal) => {
                // SAFETY: `out` is the caller's byte.
                unsafe { *out = u8::from(equal) };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R36: `azro_status_t azro_str_contains(azro_thread_t* ctx, const azro_value_t* text, const azro_value_t* part, uint8_t* out)`.
///
/// Writes 1 to `*out` when the bytes of `*part` occur in the bytes of `*text`
/// and 0 otherwise, on `AZ_OK`: the `in` of the language on a string. An
/// empty `part` occurs in every text. Each operand is a string box, static or
/// managed; a managed one is read through its handle at the call (M1, M7). A
/// box of a kind that is not a string is the error 8 (`type error: expected
/// str, got <kind>`); the all-zero box, a handle that names no live slot or
/// the slot of an object of another kind, and a null `out` are the error 7.
/// The service allocates nothing and never collects (M3). On a target without
/// a managed heap two static strings are served and a managed one raises the
/// error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `text` and `part` point to
/// boxes borrowed for the call, whose `AZVK_STR_STATIC` bytes outlive it;
/// `out` is a caller-owned byte, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_contains(
    ctx: *mut AzroThread,
    text: *const AzroValue,
    part: *const AzroValue,
    out: *mut u8,
) -> i32 {
    guarded(ctx, "azro_str_contains", || {
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_str_contains received a null out pointer"
                )),
            );
        }
        // SAFETY: `text` and `part` point to boxes borrowed for the call.
        let (Some(text), Some(part)) = (unsafe { text.as_ref() }, unsafe { part.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_str_contains received no box")),
            );
        };
        for value in [text, part] {
            let kind = value.kind();
            if matches!(kind, kind::STR_STATIC | kind::STR) {
                continue;
            }
            return if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
                set_error(
                    ctx,
                    err::INTERNAL,
                    internal(format_args!(
                        "azro_str_contains received an invalid box of kind {kind}"
                    )),
                )
            } else {
                set_error(
                    ctx,
                    err::TYPE,
                    RuntimeError::TypeError {
                        msg: format!("expected str, got {}", kind_name(kind)),
                    }
                    .to_string(),
                )
            };
        }
        // SAFETY: both boxes carry a string, as checked above.
        let (Some(text), Some(part)) = (unsafe { string_operand(text) }, unsafe {
            string_operand(part)
        }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_str_contains received a box of a string it cannot read"
                )),
            );
        };
        let contains = |text: &[u8], part: &[u8]| {
            part.is_empty() || text.windows(part.len()).any(|window| window == part)
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let ctx = unsafe { &mut *ctx };
        let found = match (text, part) {
            (heap::StringOperand::Static(x), heap::StringOperand::Static(y)) => Ok(contains(x, y)),
            (heap::StringOperand::Handle(x), heap::StringOperand::Static(y)) => {
                heap::with_string_handle(ctx, x, |x| contains(x, y))
            }
            (heap::StringOperand::Static(x), heap::StringOperand::Handle(y)) => {
                heap::with_string_handle(ctx, y, |y| contains(x, y))
            }
            (heap::StringOperand::Handle(x), heap::StringOperand::Handle(y)) => {
                heap::with_two_string_handles(ctx, x, y, contains)
            }
        };
        match found {
            Ok(found) => {
                // SAFETY: `out` is the caller's byte.
                unsafe { *out = u8::from(found) };
                err::OK
            }
            Err(error) => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_str_contains received a box of kind {} it cannot read: {}",
                    kind::STR,
                    error.text()
                )),
            ),
        }
    })
}

/// The text of the code 14 for arguments R20 or R21 refuse: a negative size
/// or alignment, or an allocator other than the host allocator.
fn unsupported_block(size: i64, align: i64, allocator: i32) -> String {
    format!(
        "unsupported explicit block: size {size}, alignment {align}, allocator {allocator}: \
         the size and the alignment are not negative and the allocator is the host allocator alone (0)"
    )
}

/// The box of a callback of R38: a function of the program (`AZVK_FUNCTION`)
/// or a native function (`AZVK_NATIVE_FUNCTION`) whose payload is the address
/// of a descriptor with an entry (4.4). Any other kind of a value is the
/// error 11 with the type name of the value, as R13 refuses it; the all-zero
/// box, a reserved kind, a null payload and a descriptor without an entry
/// are the error 7.
unsafe fn callback_box(
    ctx: *mut AzroThread,
    callback: *const AzroValue,
    service: &str,
) -> Result<AzroValue, i32> {
    // SAFETY: `callback` points to a box borrowed for the call.
    let Some(value) = (unsafe { callback.as_ref() }) else {
        return Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no callback box")),
        ));
    };
    let kind = value.kind();
    if kind != kind::FUNCTION && kind != kind::NATIVE_FUNCTION {
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return Err(set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "{service} received an invalid box of kind {kind}"
                )),
            ));
        }
        return Err(set_error(
            ctx,
            err::NOT_CALLABLE,
            RuntimeError::NotCallable {
                name: kind_name(kind).to_owned(),
            }
            .to_string(),
        ));
    }
    // SAFETY: the payload of a function box is the address of a static
    // descriptor (4.4), or the handle of an environment that names one
    // (AZ-0066, slice 2); a null one names no descriptor.
    if unsafe { callee_descriptor(ctx, value) }.is_none() {
        return Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!(
                "{service} received a function box whose descriptor or entry is null"
            )),
        ));
    }
    Ok(*value)
}

/// The descriptor a function box names: the static descriptor of a function
/// of the program (4.4), or, for a box flagged as a closure (AZ-0066, slice
/// 2), the static descriptor its environment names through the handle of
/// the box. `None` when the descriptor or its entry is null, when the
/// handle names no live environment, or when the target has no managed
/// heap. The descriptor lives in the executable for the whole process.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `value` is a box of kind
/// `AZVK_FUNCTION` or `AZVK_NATIVE_FUNCTION`.
unsafe fn callee_descriptor(
    ctx: *mut AzroThread,
    value: &AzroValue,
) -> Option<&'static AzroFnDesc> {
    if value.kind() != kind::FUNCTION || value.meta & kind::FUNCTION_CLOSURE == 0 {
        // SAFETY: the payload is the address of a static descriptor, per the
        // contract of a function box that is no closure.
        return unsafe { callback_descriptor(value) };
    }
    // SAFETY: `ctx` is a live thread state, per the contract.
    let address = heap::environment_descriptor(unsafe { &mut *ctx }, value.payload).ok()?;
    if address == 0 {
        return None;
    }
    // SAFETY: an environment names a static descriptor of the executable.
    let descriptor = unsafe { &*(address as *const AzroFnDesc) };
    descriptor.entry.map(|_| descriptor)
}

/// The descriptor a function box names, when its payload is the address of
/// a descriptor whose entry is not null.
///
/// # Safety
///
/// `value` is a box of kind `AZVK_FUNCTION` or `AZVK_NATIVE_FUNCTION`, so
/// its payload is the address of a static descriptor that lives for the
/// whole process (4.3).
unsafe fn callback_descriptor(value: &AzroValue) -> Option<&'static AzroFnDesc> {
    if value.payload == 0 {
        return None;
    }
    // SAFETY: the payload addresses a static descriptor, per the contract.
    let descriptor = unsafe { &*(value.payload as *const AzroFnDesc) };
    descriptor.entry.map(|_| descriptor)
}

/// The bytes of the name of `descriptor`, in static storage.
///
/// # Safety
///
/// `descriptor` is a static descriptor whose `name` is null or addresses
/// `name_len` bytes that live for the whole process (4.3).
unsafe fn descriptor_name(descriptor: &AzroFnDesc) -> Option<&'static [u8]> {
    if descriptor.name.is_null() {
        return None;
    }
    // SAFETY: the name lives in static storage for the whole process.
    Some(unsafe { std::slice::from_raw_parts(descriptor.name, descriptor.name_len as usize) })
}

/// R13: `azro_status_t azro_dy_call(azro_thread_t* ctx, const azro_value_t* callee, uint64_t argc, const azro_value_t* argv, uint64_t kwargc, const azro_kwarg_t* kwargv, azro_value_t* out)`.
///
/// The dynamic call (RUNTIME_ABI 6.3, R13; AZ-0066, slice 1): a call through
/// a function value. Generated code has already evaluated the callee and the
/// arguments. The service dispatches on the kind of `*callee`: a function of
/// the program (`AZVK_FUNCTION`) runs the call-depth bracket of 5.2 first,
/// and over the limit R7 has stored the code 5 and the service returns it
/// without reading an argument; a native function (`AZVK_NATIVE_FUNCTION`)
/// has no bracket (built-ins do not count towards the depth); any other kind
/// of a value is the error 11 with the type name of the value (`` `int` is
/// not callable ``); the all-zero box, a reserved kind and a descriptor
/// without an entry are the error 7. The argument checks of the interpreter
/// follow, with the name in the descriptor: more positional arguments than
/// parameters is the error 12 with `expected <param_count>, got <argc>`; a
/// keyword argument whose name is no parameter is the error 8 with
/// `<f>() got an unexpected keyword argument '<kw>'`; a keyword that names a
/// parameter that received a positional argument is the error 8 with
/// `<f>() got multiple values for argument '<p>'`; a parameter without
/// argument and without default is the error 12 with `expected <param_count>,
/// got <argc + kwargc>`. The entry of the descriptor is then called with
/// `(ctx, argc, argv, kwargc, kwargv)`; it binds the arguments, checks an
/// annotated parameter through R16 and runs the body (4.1). A closure held by
/// a module-level binding carries the global handle of its environment
/// (AZ-0149): the descriptor is read through that handle as through a handle
/// of the calling thread. On the return of a function of the program
/// `call_depth` is restored, and the box the entry returned is written to
/// `*out` when no error is pending; an error the called code raised is
/// returned as the status. The service allocates
/// nothing itself and collects only through the code it calls (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `callee`, `argv` and
/// `kwargv` point to the boxes and the keyword arguments borrowed for the
/// call; `out` is a caller-owned 16-byte slot, written only when no error is
/// pending.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dy_call(
    ctx: *mut AzroThread,
    callee: *const AzroValue,
    argc: u64,
    argv: *const AzroValue,
    kwargc: u64,
    kwargv: *const AzroKwarg,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dy_call", || {
        dy_call(ctx, callee, argc, argv, kwargc, kwargv, out)
    })
}

/// The body of R13, which the service of a callback (R38) calls once per
/// element with the callback box as the callee: one call path for every call
/// through a value.
fn dy_call(
    ctx: *mut AzroThread,
    callee: *const AzroValue,
    argc: u64,
    argv: *const AzroValue,
    kwargc: u64,
    kwargv: *const AzroKwarg,
    out: *mut AzroValue,
) -> i32 {
    // SAFETY: `callee` points to a box borrowed for the call, per the
    // contract of the service.
    let callee = match unsafe { callback_box(ctx, callee, "azro_dy_call") } {
        Ok(callee) => callee,
        Err(code) => return code,
    };
    // SAFETY: the box has a descriptor with an entry, as `callback_box` checked.
    let descriptor =
        unsafe { callee_descriptor(ctx, &callee) }.expect("a descriptor with an entry");
    // A closure (AZ-0066, slice 2) hands its environment to the entry of
    // its lifted function as the first argument: the entry binds it as its
    // first parameter, the environment of the function in the Typed IR. The
    // arity is checked against the parameters of the lambda alone, as the
    // descriptor lists them.
    let closure = callee.meta & kind::FUNCTION_CLOSURE != 0;
    // SAFETY: the name of a static descriptor lives for the whole process.
    let name = unsafe { descriptor_name(descriptor) }
        .map(|name| String::from_utf8_lossy(name).into_owned())
        .unwrap_or_default();
    // Step 1, for a function of the program: the limit of the call-depth
    // bracket comes before the argument checks (ABI 6.3). A call at the limit
    // fails with the code 5 whatever its arguments; `call_depth` is unchanged.
    let function = callee.kind() == kind::FUNCTION;
    if function {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let new_depth = thread.call_depth.saturating_add(1);
        if new_depth > thread.max_call_depth {
            let code = unsafe { azro_err_raise(ctx, err::STACK_OVERFLOW) };
            return code;
        }
    }
    // Step 2: the argument checks, in the order of the interpreter. The
    // compiler of this slice writes no default on a parameter.
    let param_count = descriptor.param_count;
    if argc > param_count {
        return set_error(
            ctx,
            err::WRONG_ARG_COUNT,
            RuntimeError::WrongArgCount {
                expected: param_count as usize,
                got: argc as usize,
            }
            .to_string(),
        );
    }
    if argc + kwargc < param_count {
        return set_error(
            ctx,
            err::WRONG_ARG_COUNT,
            RuntimeError::WrongArgCount {
                expected: param_count as usize,
                got: (argc + kwargc) as usize,
            }
            .to_string(),
        );
    }
    // SAFETY: `kwargv` points to `kwargc` keyword arguments borrowed for the
    // call, and is null when there are none.
    let keywords = unsafe {
        if kwargc == 0 {
            &[][..]
        } else {
            std::slice::from_raw_parts(kwargv, kwargc as usize)
        }
    };
    // SAFETY: `params` addresses `param_count` declared parameters of a
    // static descriptor, or is null when there are none.
    let params = if param_count == 0 {
        &[][..]
    } else {
        // SAFETY: a descriptor with parameters addresses them in static storage.
        unsafe { std::slice::from_raw_parts(descriptor.params, param_count as usize) }
    };
    let parameter_of = |kwarg: &AzroKwarg| -> Option<usize> {
        if kwarg.name.is_null() {
            return None;
        }
        // SAFETY: the name of a keyword argument is static storage of
        // `name_len` bytes.
        let name = unsafe { std::slice::from_raw_parts(kwarg.name, kwarg.name_len as usize) };
        params.iter().position(|param| {
            std::ptr::eq(param.name, kwarg.name) || {
                // SAFETY: the name of a parameter is static storage too.
                !param.name.is_null()
                    && unsafe { std::slice::from_raw_parts(param.name, param.name_len as usize) }
                        == name
            }
        })
    };
    for kwarg in keywords {
        // SAFETY: the name of a keyword argument is static storage of
        // `name_len` bytes, or null.
        let written = String::from_utf8_lossy(unsafe { unsafe_name(kwarg) }).into_owned();
        match parameter_of(kwarg) {
            None => {
                return set_error(
                    ctx,
                    err::TYPE,
                    RuntimeError::TypeError {
                        msg: format!("{name}() got an unexpected keyword argument '{written}'"),
                    }
                    .to_string(),
                );
            }
            Some(position) if position < argc as usize => {
                return set_error(
                    ctx,
                    err::TYPE,
                    RuntimeError::TypeError {
                        msg: format!("{name}() got multiple values for argument '{written}'"),
                    }
                    .to_string(),
                );
            }
            Some(_) => {}
        }
    }
    // The depth is entered for the call itself, once the arguments are
    // admitted: a refused call does not count and leaves `call_depth` as it
    // was (ABI 6.3).
    if function {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        unsafe { (*ctx).call_depth = thread.call_depth.saturating_add(1) };
    }
    // Step 3: the entry binds the arguments and runs the body. For a
    // closure the argument array is the callee box followed by the
    // arguments: in a stack buffer up to eight arguments, on the host heap
    // beyond.
    let mut inline: [AzroValue; 9] = [callee; 9];
    let mut spilled: Vec<AzroValue> = Vec::new();
    let (effective_argc, effective_argv) = if closure {
        let count = argc as usize;
        if count < inline.len() {
            // SAFETY: `argv` points to `argc` boxes borrowed for the call.
            unsafe { std::ptr::copy_nonoverlapping(argv, inline.as_mut_ptr().add(1), count) };
            (argc + 1, inline.as_ptr())
        } else {
            spilled.reserve(count + 1);
            spilled.push(callee);
            // SAFETY: `argv` points to `argc` boxes borrowed for the call.
            let rest = unsafe { std::slice::from_raw_parts(argv, count) };
            spilled.extend_from_slice(rest);
            (argc + 1, spilled.as_ptr())
        }
    } else {
        (argc, argv)
    };
    // SAFETY: the arguments are borrowed for the call, as the entry expects.
    let result = unsafe {
        (descriptor.entry.expect("an entry checked above"))(
            ctx,
            effective_argc,
            effective_argv,
            kwargc,
            kwargv,
        )
    };
    // Step 4: the exit of the bracket, then the box of the result.
    if function {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        thread.call_depth = thread.call_depth.saturating_sub(1);
    }
    // SAFETY: `ctx` is a live thread state of this runtime.
    let pending = unsafe { (*ctx).pending_error };
    if pending == 0 {
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dy_call received a null out pointer")),
            );
        }
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe { *out = result };
    }
    pending
}

/// The bytes of the name of a keyword argument; empty when it is null.
///
/// # Safety
///
/// `kwarg.name` is null or addresses `kwarg.name_len` bytes in static
/// storage.
unsafe fn unsafe_name(kwarg: &AzroKwarg) -> &'static [u8] {
    if kwarg.name.is_null() {
        return &[];
    }
    // SAFETY: the name lives in static storage for the whole process.
    unsafe { std::slice::from_raw_parts(kwarg.name, kwarg.name_len as usize) }
}

/// R38: `azro_status_t azro_list_map(azro_thread_t* ctx, const azro_value_t* list, const azro_value_t* callback, uint8_t filter, azro_value_t* out)`.
///
/// Calls the function `*callback` once per element of the list `*list`, from
/// left to right, through R13 with the element as its one argument, and
/// writes to `*out` on `AZ_OK` the box of a **new** list: the results of the
/// calls when `filter` is zero (the `map` of the language), or the elements
/// whose call answered a truthy value when `filter` is nonzero (the
/// `filter`; the table of truthiness of R15: `false`, `0`, `0.0`, the empty
/// string and `null` are dropped). The count of the list is read once, before
/// the first call, and an element is read by its index before each call: an
/// element the callback appends to the list is not visited. A callback that
/// is no function is the error 11 with the type name of the value, raised
/// before any element is read (`` `int` is not callable ``); a box of another
/// kind of a value for the list is `AZ_ERR_TYPE` (8) with `expected list,
/// got <type>`. An error of a call ends the service: the effects of the calls
/// that ran are kept, the new list is discarded, nothing is written to `out`
/// and no handle of it stays registered (A4), and the code of the error is
/// returned. Each element read that carries a reference is rooted for its
/// call, and the handle of a result the callback returned is released once
/// the new list holds the result: the handle of the new list alone belongs to
/// the frame that called, which releases it through R19 on every exit (the
/// rule of the handle). The service allocates on the managed heap and may
/// collect, before the first call and at a growth of the new list (M3); an
/// exhausted heap is `AZ_ERR_OUT_OF_MEMORY` (15). On a target without a
/// managed heap the service raises the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `list` and `callback` point
/// to boxes borrowed for the call; `out` is a caller-owned 16-byte slot,
/// written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_list_map(
    ctx: *mut AzroThread,
    list: *const AzroValue,
    callback: *const AzroValue,
    filter: u8,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_list_map", || {
        // SAFETY: `ctx` is live and `list` points to a box, per the contract.
        let list = match unsafe { list_box(ctx, list, "azro_list_map", false) } {
            Ok(list) => list,
            Err(code) => return code,
        };
        // SAFETY: `callback` points to a box borrowed for the call.
        let callback = match unsafe { callback_box(ctx, callback, "azro_list_map") } {
            Ok(callback) => callback,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_list_map received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let built = heap::list_map(thread, &list, filter != 0, |ctx, element, result| {
            let status = dy_call(
                ctx,
                &callback,
                1,
                element as *const AzroValue,
                0,
                std::ptr::null(),
                result,
            );
            (status == err::OK).then_some(()).ok_or(status)
        });
        match built {
            Ok(built) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe {
                    *out = AzroValue {
                        meta: u64::from(kind::LIST),
                        payload: built.handle().bits(),
                    }
                };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R39: `azro_status_t azro_closure_new(azro_thread_t* ctx, const azro_fn_desc_t* descriptor, uint64_t count, const azro_value_t* values, azro_value_t* out)`.
///
/// Creates the environment of a closure (AZ-0066, slice 2) on the managed
/// heap: an object holding the address of the static `descriptor` of the
/// lifted function and the `count` captured `values`, in order, each as the
/// heap stores an element (a box that carries a handle by the reference its
/// handle names, A9). The environment is rooted in a new handle slot of the
/// calling thread, and on `AZ_OK` the box written to `*out` is the function
/// value of the closure: kind `AZVK_FUNCTION`, bit 8 of `meta` set, and the
/// handle in `payload`. The frame that called owns the handle and releases
/// it through R19 on every exit, unless the value leaves with a returned box
/// (the rule of the handle). The capture is by value: a change of a captured
/// local afterwards is not seen by the closure. A null descriptor, a null
/// array with a count, a value that is no element and a descriptor without
/// an entry are the error 7; a count over the limit of the heap is the error
/// 13, before anything is allocated; an exhausted heap is the error 15 and a
/// target without a managed heap the error 14. The service allocates on the
/// managed heap and may collect (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `descriptor` is null or
/// addresses a static descriptor of the executable; `values` points to
/// `count` boxes borrowed for the call; `out` is a caller-owned 16-byte slot,
/// written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_closure_new(
    ctx: *mut AzroThread,
    descriptor: *const AzroFnDesc,
    count: u64,
    values: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_closure_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        // SAFETY: `descriptor` is null or addresses a static descriptor, per
        // the contract; the null case is tested first.
        if descriptor.is_null() || unsafe { (*descriptor).entry.is_none() } {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_closure_new received a null descriptor or a descriptor without an entry"
                )),
            );
        }
        if count as usize > heap::COLLECTION_LIMIT {
            return set_error(
                ctx,
                err::SIZE_LIMIT,
                heap::HeapError::SizeLimit {
                    limit: heap::COLLECTION_LIMIT,
                }
                .text(),
            );
        }
        if count > 0 && values.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_closure_new received a null value array")),
            );
        }
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_closure_new received a null out pointer")),
            );
        }
        // SAFETY: `values` points to `count` boxes borrowed for the call; a
        // null pointer with no value is the empty slice.
        let boxes = unsafe {
            if count == 0 {
                &[][..]
            } else {
                std::slice::from_raw_parts(values, count as usize)
            }
        };
        // A9: every value is validated before the first allocation; the heap
        // resolves each box again right before its store, since the
        // allocation may run a pause that moves the captured objects.
        for value in boxes {
            if let Err(error) = heap::element_of_box(thread, value) {
                return error.code();
            }
        }
        // The address of the static descriptor, which is not null.
        let address = descriptor as u64;
        match heap::new_environment(thread, address, boxes) {
            Ok(environment) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe {
                    *out = AzroValue {
                        meta: u64::from(kind::FUNCTION) | kind::FUNCTION_CLOSURE,
                        payload: environment.handle().bits(),
                    }
                };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R40: `azro_status_t azro_closure_get(azro_thread_t* ctx, const azro_value_t* closure, uint64_t index, azro_value_t* out)`.
///
/// Reads the captured value at `index` of the environment of the closure
/// box `*closure` (AZ-0066, slice 2), through its handle (a slot of the
/// calling thread, or of the global root table for a closure held by a
/// module-level binding: AZ-0149), and writes its box
/// to `*out` on `AZ_OK`. A captured value that carries a reference comes
/// back as a box with a **new** handle of the calling thread (the rule of
/// the handle), which the frame releases through R19 on every exit, as a
/// `list.get` does; the environment itself keeps the object by its
/// reference. A box that is no closure, an index out of range, a handle that
/// names no live environment and a null `out` are the error 7. The service
/// allocates nothing on the managed heap and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `closure` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_closure_get(
    ctx: *mut AzroThread,
    closure: *const AzroValue,
    index: u64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_closure_get", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let Some(value) = (unsafe { closure.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_closure_get received no closure box")),
            );
        };
        if value.kind() != kind::FUNCTION
            || value.meta & kind::FUNCTION_CLOSURE == 0
            || out.is_null()
        {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_closure_get received a box of kind {} that is no closure, or a null out pointer",
                    value.kind()
                )),
            );
        }
        let read = heap::environment_of_handle(thread, value.payload).and_then(|environment| {
            let element = heap::environment_get(thread, &environment, index as usize)?;
            heap::box_of_element(thread, element)
        });
        match read {
            Ok(boxed) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = boxed };
                err::OK
            }
            Err(error) => {
                let code = if matches!(error, heap::HeapError::Runtime(_)) {
                    err::INTERNAL
                } else {
                    error.code()
                };
                set_error(ctx, code, error.text())
            }
        }
    })
}

/// The box of a class (kind `AZVK_CLASS`) whose handle is `handle`.
fn class_box(handle: u64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::CLASS),
        payload: handle,
    }
}

/// The box of an instance (kind `AZVK_INSTANCE`) whose handle is `handle`.
fn instance_box(handle: u64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INSTANCE),
        payload: handle,
    }
}

/// The function value of a method: a plain function box naming the static
/// descriptor of the method, as `fn.ref` builds one.
fn method_box(descriptor: &AzroFnDesc) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::FUNCTION),
        payload: descriptor as *const AzroFnDesc as u64,
    }
}

/// Whether the box `value` carries a handle in its payload: a managed string,
/// a list, a dict, a class, an instance, or a closure.
fn carries_a_handle(value: &AzroValue) -> bool {
    matches!(
        value.kind(),
        kind::STR | kind::LIST | kind::DICT | kind::CLASS | kind::INSTANCE
    ) || (value.kind() == kind::FUNCTION && value.meta & kind::FUNCTION_CLOSURE != 0)
}

/// Whether the handle `handle` names a slot of the global root table, which a
/// module-level binding owns and a frame never releases (AZ-0149). On a
/// target without a managed heap no global slot exists.
fn owned_by_a_binding(handle: u64) -> bool {
    #[cfg(all(unix, feature = "managed-heap"))]
    {
        heap::GlobalHandle::is_global(handle)
    }
    #[cfg(not(all(unix, feature = "managed-heap")))]
    {
        let _ = handle;
        false
    }
}

/// The index of the field `name` in the shape of the class `descriptor`, or
/// `None` when the class holds no field of that name.
fn field_index(descriptor: &AzroClassDesc, name: &[u8]) -> Option<usize> {
    let fields = descriptor_fields(descriptor);
    fields
        .iter()
        .position(|field| unsafe { static_bytes(field.name, field.name_len) } == Some(name))
}

/// The static descriptor of the method `name` in the table of the class
/// `descriptor`, or `None` when the class holds no method of that name. The
/// table is flat (the methods of the base included), so no chain is walked.
fn method_descriptor(descriptor: &AzroClassDesc, name: &[u8]) -> Option<&'static AzroFnDesc> {
    let count = descriptor.method_count as usize;
    if count == 0 || descriptor.methods.is_null() {
        return None;
    }
    // SAFETY: a descriptor with methods addresses `method_count` of them in
    // static storage.
    let methods = unsafe { std::slice::from_raw_parts(descriptor.methods, count) };
    methods
        .iter()
        .find(|method| unsafe { static_bytes(method.name, method.name_len) } == Some(name))
        .map(|method| method.descriptor)
        .filter(|descriptor| !descriptor.is_null())
        // SAFETY: a method of a class names a static function descriptor of
        // the executable, or null (tested above).
        .map(|descriptor| unsafe { &*descriptor })
}

/// The fields of the class `descriptor`, an empty slice when there are none.
fn descriptor_fields(descriptor: &AzroClassDesc) -> &'static [AzroClassField] {
    let count = descriptor.field_count as usize;
    if count == 0 || descriptor.fields.is_null() {
        return &[];
    }
    // SAFETY: a descriptor with fields addresses `field_count` of them in
    // static storage.
    unsafe { std::slice::from_raw_parts(descriptor.fields, count) }
}

/// The bytes at `pointer` when it addresses `len` bytes of static storage;
/// `None` for a null pointer.
///
/// # Safety
///
/// `pointer` is null or addresses `len` bytes that live for the whole
/// process.
unsafe fn static_bytes(pointer: *const u8, len: u64) -> Option<&'static [u8]> {
    if pointer.is_null() {
        return None;
    }
    // SAFETY: the bytes live in static storage, per the contract.
    Some(unsafe { std::slice::from_raw_parts(pointer, len as usize) })
}

/// The name of the class `descriptor`, as the error 19 prints it.
///
/// # Safety
///
/// `descriptor` is a static class descriptor of the executable.
unsafe fn class_name_of(descriptor: &AzroClassDesc) -> String {
    // SAFETY: the name of a static descriptor lives in static storage.
    unsafe { static_bytes(descriptor.name, descriptor.name_len) }
        .map(|name| String::from_utf8_lossy(name).into_owned())
        .unwrap_or_default()
}

/// The name of the kind of the box `value`, as the `type_name` of the retired
/// interpreter spelled it: the name of its class for a class box or an
/// instance, `function <name>` and `builtin_function <name>` for a function
/// box, and otherwise the name of its kind, `NoneType` for the null value.
/// The error 19 (the decision (481)) and R57 name a box through it.
fn type_name_of(ctx: &mut AzroThread, value: &AzroValue) -> String {
    let kind_ = value.kind();
    if kind_ == kind::CLASS
        && let Ok(class) = heap::class_of_handle(ctx, value.payload)
        && let Ok(descriptor) = heap::class_descriptor(ctx, &class)
    {
        // SAFETY: a class object names a static class descriptor of the
        // executable, as the lowering emits one per class.
        return unsafe { class_name_of(&*(descriptor as *const AzroClassDesc)) };
    }
    if kind_ == kind::INSTANCE
        && let Ok(instance) = heap::instance_of_handle(ctx, value.payload)
        && let Ok(class) = heap::instance_class(ctx, &instance)
        && let Ok(descriptor) = heap::class_descriptor_of(ctx, class)
    {
        // SAFETY: the class word of an instance names a static class
        // descriptor of the executable.
        return unsafe { class_name_of(&*(descriptor as *const AzroClassDesc)) };
    }
    if matches!(kind_, kind::FUNCTION | kind::NATIVE_FUNCTION) {
        // The static descriptor a function box names: the one the environment
        // of a closure names, or the address in the payload of a plain box.
        let descriptor = if kind_ == kind::FUNCTION && value.meta & kind::FUNCTION_CLOSURE != 0 {
            heap::environment_descriptor(ctx, value.payload).ok()
        } else {
            Some(value.payload)
        };
        let Some(address) = descriptor.filter(|address| *address != 0) else {
            return kind_name(kind_).to_owned();
        };
        // SAFETY: the payload of a function box is the address of a static
        // descriptor (4.4), as the environment of a closure names one; the
        // address was tested to be non-zero.
        if let Some(name) = unsafe { descriptor_name(&*(address as *const AzroFnDesc)) } {
            let prefix = if kind_ == kind::FUNCTION {
                "function"
            } else {
                "builtin_function"
            };
            return format!("{prefix} {}", String::from_utf8_lossy(name));
        }
    }
    if kind_ == kind::NONE {
        return "NoneType".to_owned();
    }
    kind_name(kind_).to_owned()
}

/// Records the error 19 for the attribute `name` on `ty` and returns the code
/// (the decision (450)): the text of the retired interpreter.
fn attribute_not_found(ctx: *mut AzroThread, name: &[u8], ty: &str) -> i32 {
    set_error(
        ctx,
        err::ATTRIBUTE,
        RuntimeError::AttributeNotFound {
            attr: String::from_utf8_lossy(name).into_owned(),
            ty: ty.to_owned(),
        }
        .to_string(),
    )
}

/// The static class descriptor of the instance `instance`, read through its
/// class word: the fields and the methods of the class of the instance. The
/// class object names the descriptor, an immediate that never moves; nothing
/// here collects (M3).
fn instance_descriptor(
    ctx: *mut AzroThread,
    instance: &Rooted<heap::ManagedInstance>,
) -> Result<&'static AzroClassDesc, i32> {
    // SAFETY: `ctx` is a live thread state of this runtime.
    let thread = unsafe { &mut *ctx };
    let read = heap::instance_class(thread, instance)
        .and_then(|class| heap::class_descriptor_of(thread, class))
        .map_err(|error| error.code());
    match read {
        Ok(address) if address != 0 => {
            // SAFETY: a class object names a static class descriptor of the
            // executable, as the lowering emits one per class.
            Ok(unsafe { &*(address as *const AzroClassDesc) })
        }
        Ok(_) => Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!(
                "the class object of an instance names no descriptor"
            )),
        )),
        Err(code) => Err(code),
    }
}

/// R46: `azro_status_t azro_class_new(azro_thread_t* ctx, const azro_class_desc_t* desc, const azro_value_t* base, azro_value_t* out)`.
///
/// Creates the class object of the static class descriptor `desc` (AZ-0158;
/// the decision (448)) on the managed heap and roots it in a new handle slot
/// of the calling thread; on `AZ_OK` it writes to `*out` the box of kind
/// `AZVK_CLASS` (11) whose `payload` is that handle, with nothing above the
/// kind byte. The object holds the address of the descriptor and, in its one
/// reference slot, the class object `*base` names, stored through the barrier
/// of the collector; `base` is null for a class without a base. A null `desc`
/// or `out`, a descriptor without a name, a base box that is not a class box
/// or that names no live class object are `AZ_ERR_INTERNAL` (7). The frame
/// that called owns the handle and releases it through R19 on every exit,
/// unless a module-level binding registers it (the rule of the handle). The
/// service allocates on the managed heap and may collect (M3); an exhausted
/// heap is `AZ_ERR_OUT_OF_MEMORY` (15) and a target without a managed heap
/// the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `desc` is null or addresses
/// a static class descriptor of the executable; `base` is null or points to a
/// box borrowed for the call; `out` is a caller-owned 16-byte slot, written
/// only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_class_new(
    ctx: *mut AzroThread,
    desc: *const AzroClassDesc,
    base: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_class_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_class_new received a null out pointer")),
            );
        }
        if desc.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_class_new received a null class descriptor"
                )),
            );
        }
        // SAFETY: `desc` addresses a static class descriptor, per the
        // contract; the null case is tested above.
        if unsafe { (*desc).name.is_null() } {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_class_new received a class descriptor without a name"
                )),
            );
        }
        // The base: nothing for a class without one, else a class box.
        let base = if base.is_null() {
            None
        } else {
            // SAFETY: `base` points to a box borrowed for the call.
            let Some(value) = (unsafe { base.as_ref() }) else {
                return set_error(
                    ctx,
                    err::INTERNAL,
                    internal(format_args!("azro_class_new received no base box")),
                );
            };
            if value.kind() != kind::CLASS {
                return set_error(
                    ctx,
                    err::INTERNAL,
                    internal(format_args!(
                        "azro_class_new received a base box of kind {} that is not a class",
                        value.kind()
                    )),
                );
            }
            Some(value)
        };
        // A9: the base is validated before the allocation, which the heap
        // resolves again right before the store into the base slot.
        if let Some(base) = base
            && let Err(error) = heap::element_of_box(thread, base)
        {
            return error.code();
        }
        match heap::new_class(thread, desc as u64, base) {
            Ok(class) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = class_box(class.handle().bits()) };
                err::OK
            }
            Err(error) => error.code(),
        }
    })
}

/// R47: `azro_status_t azro_instance_new(azro_thread_t* ctx, const azro_value_t* class, uint64_t argc, const azro_value_t* argv, azro_value_t* out)`.
///
/// Creates an instance of the class the box `*class` names (AZ-0158) on the
/// managed heap, with one slot per field of the class, every field unassigned
/// and the reference of the class object in its class word, and roots it in a
/// new handle slot of the calling thread. Then the constructor runs: the
/// method `__init__` of the class, from its flat table, is called through the
/// body of R13 with `[instance, argv ...]` and `argc + 1` arguments, so the
/// depth bracket and the arity checks are those of R13 (``wrong number of
/// arguments: expected <the parameters of __init__>, got <argc + 1>``); its
/// result is discarded. A class without `__init__` that receives an argument
/// is the error 12 with `expected 0`. On `AZ_OK` the box written to `*out` is
/// of kind `AZVK_INSTANCE` (12), with the handle in `payload`. A box of
/// another kind than a class is the error 11 with the type name of the value
/// (`` `<type>` is not callable ``), as R13 refuses it; the all-zero box, a
/// reserved kind, a null array with arguments, a handle that names no live
/// class object and a null `out` are `AZ_ERR_INTERNAL` (7). Every argument is
/// validated before anything is allocated (A9). An error of the constructor
/// ends the service: nothing is written to `out`, no handle of the instance
/// stays registered (A4), and the code of the error is returned; the effects
/// of the constructor on other objects are kept. The frame that called owns
/// the handle and releases it through R19 on every exit, unless the instance
/// leaves with a returned box or a module-level binding registers it (the
/// rule of the handle). The service allocates on the managed heap and may
/// collect (M3); an exhausted heap is `AZ_ERR_OUT_OF_MEMORY` (15) and a
/// target without a managed heap the error 14.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `class` points to a box
/// borrowed for the call; `argv` points to `argc` boxes borrowed for the
/// call; `out` is a caller-owned 16-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_instance_new(
    ctx: *mut AzroThread,
    class: *const AzroValue,
    argc: u64,
    argv: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_instance_new", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_new received a null out pointer"
                )),
            );
        }
        // SAFETY: `class` points to a box borrowed for the call.
        let Some(value) = (unsafe { class.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_new received no class box")),
            );
        };
        let kind = value.kind();
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_new received an invalid box of kind {kind}"
                )),
            );
        }
        if kind != kind::CLASS {
            return set_error(
                ctx,
                err::NOT_CALLABLE,
                RuntimeError::NotCallable {
                    name: kind_name(kind).to_owned(),
                }
                .to_string(),
            );
        }
        if argc > 0 && argv.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_new received a null argument array"
                )),
            );
        }
        // SAFETY: `argv` points to `argc` boxes borrowed for the call; a null
        // pointer with no argument is the empty slice.
        let arguments = unsafe {
            if argc == 0 {
                &[][..]
            } else {
                std::slice::from_raw_parts(argv, argc as usize)
            }
        };
        // The class box names a class object, which names the static
        // descriptor: the shape and the table are read there before anything
        // is allocated.
        let class = match heap::class_of_handle(thread, value.payload) {
            Ok(class) => class,
            Err(error) => return error.code(),
        };
        let address = match heap::class_descriptor(thread, &class) {
            Ok(address) => address,
            Err(error) => return error.code(),
        };
        if address == 0 {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("the class object names no descriptor")),
            );
        }
        // SAFETY: a class object names a static class descriptor of the
        // executable, as the lowering emits one per class.
        let descriptor = unsafe { &*(address as *const AzroClassDesc) };
        // A9: every argument is validated before the first allocation.
        for argument in arguments {
            if let Err(error) = heap::element_of_box(thread, argument) {
                return error.code();
            }
        }
        // A class without a constructor takes no argument, as R13 would
        // refuse it for a function without parameters.
        let init = method_descriptor(descriptor, b"__init__");
        if init.is_none() && argc > 0 {
            return set_error(
                ctx,
                err::WRONG_ARG_COUNT,
                RuntimeError::WrongArgCount {
                    expected: 0,
                    got: argc as usize,
                }
                .to_string(),
            );
        }
        let instance = match heap::new_instance(thread, value, descriptor.field_count as usize) {
            Ok(instance) => instance,
            Err(error) => return error.code(),
        };
        let instance_value = instance_box(instance.handle().bits());
        // The constructor receives the instance first, as R13 hands a closure
        // its environment; its result is discarded.
        let mut discarded = AzroValue {
            meta: 0,
            payload: 0,
        };
        let status = match init {
            Some(init) => {
                let callee = method_box(init);
                let mut effective: Vec<AzroValue> = Vec::with_capacity(arguments.len() + 1);
                effective.push(instance_value);
                effective.extend_from_slice(arguments);
                dy_call(
                    ctx,
                    &callee,
                    effective.len() as u64,
                    effective.as_ptr(),
                    0,
                    std::ptr::null(),
                    &mut discarded,
                )
            }
            None => err::OK,
        };
        if status != err::OK {
            // A4: an instance whose constructor failed roots nothing; the
            // effects of the constructor on other objects are kept.
            let _ = instance.remove(thread);
            return status;
        }
        // The frame that called releases the handle of a result it does not
        // keep (the rule of the handle), unless a module-level binding owns
        // the handle.
        if carries_a_handle(&discarded) && !owned_by_a_binding(discarded.payload) {
            let _ = heap::release(thread, discarded.payload);
        }
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe { *out = instance_value };
        err::OK
    })
}

/// R48: `azro_status_t azro_instance_get(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, azro_value_t* out)`.
///
/// Reads the attribute `name` of the instance box `*instance` (AZ-0158) and
/// writes its box to `*out` on `AZ_OK`: the field of that name, when the class
/// of the instance holds one and it is assigned — a value that carries a
/// reference comes back as a box with a **new** handle of the calling thread
/// (the rule of the handle), which the frame releases through R19 on every
/// exit, as a `list.get` does — or else the method of that name, as the plain
/// function value of its static descriptor. A name that is neither, a field
/// not yet assigned, and a name asked of a box of another kind are the error
/// 19 `AZ_ERR_ATTRIBUTE` with the text of the retired interpreter,
/// ``attribute `<name>` not found on `<class>` ``, where `<class>` is the
/// name of the class of the instance or the kind of the box (the decision
/// (450)). A null `name` with a length, a null `out`, the all-zero box, a
/// reserved kind, a handle that names no live instance and a method whose
/// descriptor has no entry are `AZ_ERR_INTERNAL` (7). The service allocates
/// nothing on the managed heap and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `instance` points to a box
/// borrowed for the call; `name` addresses `name_len` bytes that outlive the
/// call; `out` is a caller-owned 16-byte slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_instance_get(
    ctx: *mut AzroThread,
    instance: *const AzroValue,
    name: *const u8,
    name_len: u64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_instance_get", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_get received a null out pointer"
                )),
            );
        }
        // SAFETY: `instance` points to a box borrowed for the call.
        let Some(value) = (unsafe { instance.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_get received no instance box")),
            );
        };
        // SAFETY: `name` addresses `name_len` bytes of static storage, or is
        // null with no length.
        let name = unsafe { static_bytes(name, name_len) };
        let Some(name) = name else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_get received no attribute name")),
            );
        };
        let kind = value.kind();
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_get received an invalid box of kind {kind}"
                )),
            );
        }
        if kind != kind::INSTANCE {
            // On a value of another kind the text names the class of a class
            // box (the decision (481)) or the kind, as the retired interpreter
            // named them.
            return attribute_not_found(ctx, name, &type_name_of(thread, value));
        }
        let instance = match heap::instance_of_handle(thread, value.payload) {
            Ok(instance) => instance,
            Err(error) => return error.code(),
        };
        let descriptor = match instance_descriptor(ctx, &instance) {
            Ok(descriptor) => descriptor,
            Err(code) => return code,
        };
        // SAFETY: the descriptor is a static class descriptor of the
        // executable, as the instance names it.
        let class = unsafe { class_name_of(descriptor) };
        if let Some(index) = field_index(descriptor, name) {
            return match heap::instance_get(thread, &instance, index) {
                Ok(element) if element.meta as u8 != kind::INVALID => {
                    match heap::box_of_element(thread, element) {
                        Ok(boxed) => {
                            // SAFETY: `out` is the caller's 16-byte slot.
                            unsafe { *out = boxed };
                            err::OK
                        }
                        Err(error) => error.code(),
                    }
                }
                // A field not yet assigned reads as the zero fill: the
                // attribute is not there yet.
                Ok(_) => attribute_not_found(ctx, name, &class),
                Err(error) => error.code(),
            };
        }
        match method_descriptor(descriptor, name) {
            Some(method) if method.entry.is_some() => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = method_box(method) };
                err::OK
            }
            Some(_) => set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_get found a method whose descriptor has no entry"
                )),
            ),
            None => attribute_not_found(ctx, name, &class),
        }
    })
}

/// R49: `azro_status_t azro_instance_set(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, const azro_value_t* value)`.
///
/// Stores the value `*value` into the field `name` of the instance box
/// `*instance` (AZ-0158), through the write barrier of the collector: a box
/// that carries a handle is stored by the reference its handle names, as a
/// list stores an element. A name that is no field of the class of the
/// instance is the error 19 `AZ_ERR_ATTRIBUTE` with the text of the retired
/// interpreter, ``attribute `<name>` not found on `<class>` `` (the shape of
/// a class is fixed at its declaration: the decision (451)); a box of another
/// kind is the error 8 with `type error: <type> does not support attribute
/// assignment`, the interpreter's text. A null `name` with a length, a null
/// `value`, the all-zero box, a reserved kind, a handle that names no live
/// instance and a value that is no element are `AZ_ERR_INTERNAL` (7). The
/// service allocates nothing on the managed heap and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `instance` and `value`
/// point to boxes borrowed for the call; `name` addresses `name_len` bytes
/// that outlive the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_instance_set(
    ctx: *mut AzroThread,
    instance: *const AzroValue,
    name: *const u8,
    name_len: u64,
    value: *const AzroValue,
) -> i32 {
    guarded(ctx, "azro_instance_set", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        // SAFETY: `instance` and `value` point to boxes borrowed for the
        // call.
        let (Some(value_box), Some(stored)) =
            (unsafe { instance.as_ref() }, unsafe { value.as_ref() })
        else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_set received no box")),
            );
        };
        // SAFETY: `name` addresses `name_len` bytes of static storage, or is
        // null with no length.
        let name = unsafe { static_bytes(name, name_len) };
        let Some(name) = name else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_set received no attribute name")),
            );
        };
        let kind = value_box.kind();
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_set received an invalid box of kind {kind}"
                )),
            );
        }
        if kind != kind::INSTANCE {
            return record(
                ctx,
                heap::HeapError::AttributeStore {
                    ty: kind_name(kind).to_owned(),
                },
            );
        }
        let instance = match heap::instance_of_handle(thread, value_box.payload) {
            Ok(instance) => instance,
            Err(error) => return error.code(),
        };
        let descriptor = match instance_descriptor(ctx, &instance) {
            Ok(descriptor) => descriptor,
            Err(code) => return code,
        };
        // SAFETY: the descriptor is a static class descriptor of the
        // executable, as the instance names it.
        let class = unsafe { class_name_of(descriptor) };
        let Some(index) = field_index(descriptor, name) else {
            return attribute_not_found(ctx, name, &class);
        };
        // The value is resolved through the heap: a box that carries a
        // handle becomes the reference its slot names.
        let element = match heap::element_of_box(thread, stored) {
            Ok(element) => element,
            Err(error) => return error.code(),
        };
        match heap::instance_set(thread, &instance, index, element) {
            Ok(()) => err::OK,
            Err(error) => error.code(),
        }
    })
}

/// R50: `azro_status_t azro_instance_call(azro_thread_t* ctx, const azro_value_t* instance, const uint8_t* name, uint64_t name_len, uint64_t argc, const azro_value_t* argv, azro_value_t* out)`.
///
/// Calls the method `name` of the instance box `*instance` (AZ-0158) through
/// the body of R13, with the arguments `[instance, argv ...]` and `argc + 1`
/// of them: the method is looked up in the flat table of the class of the
/// instance, and its static descriptor is the callee, so the depth bracket
/// and the arity checks are those of R13; the box the method returns is
/// written to `*out` when no error is pending, and a result that carries a
/// reference comes with a handle of the frame that called (the rule of the
/// handle). A name that is no method is the error 19 `AZ_ERR_ATTRIBUTE` with
/// the text of the retired interpreter, ``attribute `<name>` not found on
/// `<class>` ``: a callable stored in a field is not called (the decision
/// (455)); a name asked of a box of another kind gives the same text with the
/// kind. A null `name` with a length, a null `out`, a null array with
/// arguments, the all-zero box, a reserved kind, a handle that names no live
/// instance and a method whose descriptor has no entry are
/// `AZ_ERR_INTERNAL` (7). The errors of the method are those of R13 and of
/// the code it runs. The service allocates nothing itself and collects only
/// through the code it calls (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `instance` points to a box
/// borrowed for the call; `name` addresses `name_len` bytes that outlive the
/// call; `argv` points to `argc` boxes borrowed for the call; `out` is a
/// caller-owned 16-byte slot, written only when no error is pending.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_instance_call(
    ctx: *mut AzroThread,
    instance: *const AzroValue,
    name: *const u8,
    name_len: u64,
    argc: u64,
    argv: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_instance_call", || {
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_call received a null out pointer"
                )),
            );
        }
        // SAFETY: `instance` points to a box borrowed for the call.
        let Some(value) = (unsafe { instance.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_call received no instance box")),
            );
        };
        // SAFETY: `name` addresses `name_len` bytes of static storage, or is
        // null with no length.
        let name = unsafe { static_bytes(name, name_len) };
        let Some(name) = name else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_instance_call received no method name")),
            );
        };
        let kind = value.kind();
        if kind == kind::INVALID || kind >= kind::LIST_STORAGE {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_call received an invalid box of kind {kind}"
                )),
            );
        }
        if kind != kind::INSTANCE {
            return attribute_not_found(ctx, name, &type_name_of(thread, value));
        }
        if argc > 0 && argv.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_call received a null argument array"
                )),
            );
        }
        let instance = match heap::instance_of_handle(thread, value.payload) {
            Ok(instance) => instance,
            Err(error) => return error.code(),
        };
        let descriptor = match instance_descriptor(ctx, &instance) {
            Ok(descriptor) => descriptor,
            Err(code) => return code,
        };
        // SAFETY: the descriptor is a static class descriptor of the
        // executable, as the instance names it.
        let class = unsafe { class_name_of(descriptor) };
        let Some(method) = method_descriptor(descriptor, name) else {
            return attribute_not_found(ctx, name, &class);
        };
        if method.entry.is_none() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_instance_call found a method whose descriptor has no entry"
                )),
            );
        }
        // The method receives the instance first, as R13 hands a closure its
        // environment: the box as the caller holds it, whose handle the
        // callee borrows and never releases.
        let callee = method_box(method);
        let mut effective: Vec<AzroValue> = Vec::with_capacity(argc as usize + 1);
        effective.push(*value);
        if argc > 0 {
            // SAFETY: `argv` points to `argc` boxes borrowed for the call.
            effective.extend_from_slice(unsafe { std::slice::from_raw_parts(argv, argc as usize) });
        }
        dy_call(
            ctx,
            &callee,
            effective.len() as u64,
            effective.as_ptr(),
            0,
            std::ptr::null(),
            out,
        )
    })
}

/// R20: `azro_status_t azro_mem_block_alloc(azro_thread_t* ctx, void** out,
/// int64_t size, int64_t align, int32_t allocator)`.
///
/// Allocates `size` bytes placed at a multiple of `align` through the host
/// allocator (`allocator` 0, the only one of the first slice) and writes the
/// address to `*out` on `AZ_OK` only; the memory is not initialized, generated
/// code stores the value into the block. The block is host memory: the
/// service creates no managed object and never collects (M3). The layout is
/// built by `BlockLayout::new`: an alignment that is not a power of two is
/// `AZ_ERR_INTERNAL` with the detail of the domain, a size that overflows
/// `isize` once rounded up is `AZ_ERR_SIZE_LIMIT` (13), an exhausted host
/// memory is `AZ_ERR_OUT_OF_MEMORY` (15, `memory error: out of memory`). A
/// negative size or alignment and an allocator other than 0 are
/// `AZ_ERR_UNSUPPORTED` (14): the compiler of this slice emits none. A panic
/// caught in the service records `AZ_ERR_INTERNAL`.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `out` is a caller-owned
/// pointer slot, written only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_mem_block_alloc(
    ctx: *mut AzroThread,
    out: *mut *mut c_void,
    size: i64,
    align: i64,
    allocator: i32,
) -> i32 {
    guarded(ctx, "azro_mem_block_alloc", || {
        if size < 0 || align < 0 || allocator != explicit::block::HOST_ALLOCATOR {
            return set_error(
                ctx,
                err::UNSUPPORTED,
                unsupported_block(size, align, allocator),
            );
        }
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_mem_block_alloc received a null out pointer"
                )),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        match explicit::block::raw_alloc(unsafe { &mut *ctx }, size as usize, align as usize) {
            Ok(pointer) => {
                // SAFETY: `out` is the caller's pointer slot.
                unsafe { *out = pointer.as_ptr().cast() };
                err::OK
            }
            Err(status) => status.code(),
        }
    })
}

/// R21: `void azro_mem_block_release(azro_thread_t* ctx, void* address,
/// int64_t size, int64_t align, int32_t allocator)`.
///
/// Returns the memory of one live block to its allocator; the layout is the
/// one R20 allocated with, recomputed from the type by the caller (the
/// invariant of one layout per owner local). The service frees memory only:
/// the release of the value is done by the instructions that precede the
/// call, and for an owner of pure memory there is nothing to release but the
/// memory. A size of zero frees nothing. It allocates nothing and never
/// collects (M3). It returns no status: generated code tests nothing after
/// its call. A refused argument, an allocator other than 0, or a null
/// address records its code in `ctx`, which the next failing step or the end
/// of the program reports (6.5); a panic caught in the service records
/// `AZ_ERR_INTERNAL`.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `address` is the pointer
/// R20 returned for exactly the layout of `size` and `align`, and it was not
/// released yet.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_mem_block_release(
    ctx: *mut AzroThread,
    address: *mut c_void,
    size: i64,
    align: i64,
    allocator: i32,
) {
    guarded(ctx, "azro_mem_block_release", || {
        if size < 0 || align < 0 || allocator != explicit::block::HOST_ALLOCATOR {
            return set_error(
                ctx,
                err::UNSUPPORTED,
                unsupported_block(size, align, allocator),
            );
        }
        let Some(address) = NonNull::new(address.cast::<u8>()) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_mem_block_release received a null address"
                )),
            );
        };
        // SAFETY: the caller guarantees that `address` is the pointer R20
        // returned for exactly this layout, not released yet.
        if let Err(status) =
            unsafe { explicit::block::raw_release(address, size as usize, align as usize) }
        {
            return set_error(
                ctx,
                status.code(),
                status.detail(format_args!("{size} bytes with alignment {align}")),
            );
        }
        err::OK
    });
}

/// R22: `int64_t azro_str_cmp(azro_thread_t* ctx, const azro_value_t* a, const azro_value_t* b)`.
///
/// The comparison of two string boxes (AZ-0140): each operand is a box of
/// kind `AZVK_STR_STATIC` (its borrowed pair, 3.3) or of kind `AZVK_STR` (the
/// handle of a managed string), passed by address. The service returns the
/// order of the bytes of the two strings, `-1`, 0 or 1, with the semantics
/// of R17: the lexicographic order of the bytes, a proper prefix less than
/// its extension. A managed operand is read through its handle at the call
/// (M1, M7): a pause that moved the object changed the slot, never the
/// handle, and nothing here collects, so the two operands are read with no
/// collection between them (M2). The service has no status (6.1): it
/// allocates nothing, collects nothing and writes no error for the operands
/// the plan admits; generated code tests nothing after its call and compares
/// the order with 0.
///
/// A box of a kind that is not a string records the code of a type error
/// (`AZ_ERR_TYPE`, 8) in `ctx` and gives the order 0, as the catch of R17
/// records its code: the lowering never emits the call for such a box, and
/// the pending code is reported by the next failing step or by the end of
/// the program (6.5). The all-zero box `AZVK_INVALID` is an internal error
/// (3.3), as is a handle that names no live string or the slot of an object
/// of another kind.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `a` and `b` point to boxes
/// borrowed for the call, whose `AZVK_STR_STATIC` bytes outlive it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_cmp(
    ctx: *mut AzroThread,
    a: *const AzroValue,
    b: *const AzroValue,
) -> i64 {
    let order = || {
        // A refusal records its code and gives the order 0.
        let refuse = |code: i32, text: String| {
            set_error(ctx, code, text);
            0
        };
        // SAFETY: `a` and `b` point to boxes borrowed for the call.
        let (Some(a_box), Some(b_box)) = (unsafe { a.as_ref() }, unsafe { b.as_ref() }) else {
            return refuse(
                err::INTERNAL,
                internal(format_args!("azro_str_cmp received no box")),
            );
        };
        for value in [a_box, b_box] {
            let kind = value.kind();
            if matches!(kind, kind::STR_STATIC | kind::STR) {
                continue;
            }
            return if kind == kind::INVALID {
                refuse(
                    err::INTERNAL,
                    internal(format_args!(
                        "azro_str_cmp received an invalid box of kind 0"
                    )),
                )
            } else {
                refuse(
                    err::TYPE,
                    RuntimeError::TypeError {
                        msg: format!(
                            "azro_str_cmp compares two strings and received a box of kind {kind}"
                        ),
                    }
                    .to_string(),
                )
            };
        }
        // SAFETY: both boxes carry a string, as checked above.
        let (Some(a), Some(b)) = (unsafe { string_operand(a) }, unsafe { string_operand(b) })
        else {
            unreachable!("a box of a string kind decodes");
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        let ctx = unsafe { &mut *ctx };
        let compared = match (a, b) {
            (heap::StringOperand::Static(x), heap::StringOperand::Static(y)) => {
                Ok(order_of_bytes(x, y))
            }
            (heap::StringOperand::Handle(x), heap::StringOperand::Static(y)) => {
                heap::with_string_handle(ctx, x, |x| order_of_bytes(x, y))
            }
            (heap::StringOperand::Static(x), heap::StringOperand::Handle(y)) => {
                heap::with_string_handle(ctx, y, |y| order_of_bytes(x, y))
            }
            (heap::StringOperand::Handle(x), heap::StringOperand::Handle(y)) => {
                heap::with_two_string_handles(ctx, x, y, order_of_bytes)
            }
        };
        match compared {
            Ok(order) => order,
            Err(error) => {
                set_error(
                    ctx,
                    err::INTERNAL,
                    internal(format_args!(
                        "azro_str_cmp received a box of kind {} it cannot read: {}",
                        kind::STR,
                        error.text()
                    )),
                );
                0
            }
        }
    };
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(order)) {
        Ok(order) => order,
        Err(_) => {
            panicked(ctx, "azro_str_cmp");
            0
        }
    }
}

/// R8: `void azro_rt_fail(azro_thread_t* ctx)`; never returns.
///
/// The line is the line the retired interpreter printed for an error of run
/// time (the decision (266) of the Director): `error: <text>` on stderr,
/// with a colon after `error`, where `<text>` is the text of the code with
/// the kind of its diagnostic (`arithmetic error: division by zero`,
/// `type error: expected int, got float`). The golden lines of status of the
/// corpus carry the same text after `error `: the harness of the corpus
/// compared them by inclusion.
///
/// # Safety
///
/// `ctx` is a live thread state; the process ends before it returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_fail(ctx: *mut AzroThread) {
    let pending = unsafe { (*ctx).pending_error };
    let text = if pending == 0 {
        internal(format_args!("azro_rt_fail called without a pending error"))
    } else {
        unsafe { (*ctx).text.clone() }
    };
    // This write lies outside the panic handling (4.2): no catch, no macro.
    write_stderr_line(&format!(
        "error: {}\n",
        sanitize_terminal_text(&text, ERROR_TEXT_MAX_CHARS)
    ));
    let _ = std::io::stdout().flush();
    std::process::exit(1);
}

/// R9: `void azro_rt_exit(azro_thread_t* ctx, int32_t code)`; never returns.
///
/// # Safety
///
/// `ctx` is a live thread state; the process ends before it returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_exit(ctx: *mut AzroThread, code: i32) {
    let _ = std::io::stdout().flush();
    // SAFETY: `ctx` is a live thread state; the process ends before it returns.
    unsafe { azro_rt_shutdown(ctx) };
    std::process::exit(code);
}

/// R66: `azro_status_t azro_rt_collection_count(azro_thread_t* ctx, int64_t* out)`.
///
/// Writes to `*out` the number of collections the managed heap of the process
/// has run: one per pause that ended. The service allocates nothing, collects
/// nothing and never fails; a null `out` is the error 7.
///
/// # Safety
///
/// `ctx` is a live thread state; `out` is a writable `int64_t` or null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_rt_collection_count(ctx: *mut AzroThread, out: *mut i64) -> i32 {
    guarded(ctx, "azro_rt_collection_count", || {
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!(
                    "azro_rt_collection_count called without a slot"
                )),
            );
        }
        // SAFETY: the caller warrants that `out` is a writable `int64_t`.
        unsafe { out.write(heap::collection_count() as i64) };
        err::OK
    })
}

/// The body of the program thread (6.5): R1, the generated entry, R8 or R2.
/// When the program asked for the report of the collections
/// ([`heap::REPORT_COLLECTIONS_ENV`]), one line `collections: <n>` follows
/// the output of the program, before R2 flushes the stream.
fn program_thread() -> i32 {
    start_trace::mark("program thread entry");
    // SAFETY: R1 is called once on this thread and R2 ends it on the same
    // thread.
    let ctx = unsafe { azro_rt_init(ABI_VERSION_1) };
    start_trace::mark("R1 returned");
    // Nothing unwinds through the generated frame (4.2); the catch is the
    // guard of the Rust frames that surround the call.
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        start_trace::mark("program entry");
        // SAFETY: `ctx` is live; the generated entry borrows it.
        unsafe { azro_program_main(ctx.cast()) };
        start_trace::mark("program returned");
    }));
    // SAFETY: `ctx` stays valid until R2 below, on this thread.
    unsafe {
        if outcome.is_err() {
            set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("panic around azro_program_main")),
            );
        }
        if (*ctx).pending_error != 0 {
            azro_rt_fail(ctx);
        }
        if heap::report_collections() {
            let mut count = 0i64;
            let _ = azro_rt_collection_count(ctx, &mut count);
            let _ = writeln!(std::io::stdout(), "collections: {count}");
        }
        azro_rt_shutdown(ctx);
    }
    0
}

/// The process entry of 4.2 and 6.5: Rust code of the runtime library. The
/// program runs on a thread with 64 MiB of stack; its status is the status of
/// the process.
#[cfg(not(test))]
#[unsafe(no_mangle)]
pub extern "C" fn main(
    _argc: std::ffi::c_int,
    _argv: *const *const std::ffi::c_char,
) -> std::ffi::c_int {
    start_trace::mark("main entry");
    // The runtime prints nothing of a panic (4.2): stderr holds only the
    // line of R8 or of R1.
    std::panic::set_hook(Box::new(|_| {}));
    let status = match std::thread::Builder::new()
        .stack_size(PROGRAM_STACK_BYTES)
        .spawn(program_thread)
    {
        Ok(handle) => match handle.join() {
            Ok(status) => status,
            Err(_) => {
                runtime_fatal(format_args!("the program thread panicked"));
            }
        },
        Err(error) => {
            runtime_fatal(format_args!("cannot start the program thread: {error}"));
        }
    };
    start_trace::mark("main end");
    std::process::exit(status)
}

/// The unit tests of R42 to R44. The take needs the managed heap, so its
/// test runs on a target that carries it.
#[cfg(test)]
mod error_entries {
    use super::*;

    fn static_str(text: &str) -> AzroValue {
        AzroValue {
            meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    fn context() -> Box<AzroThread> {
        Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH))
    }

    #[test]
    fn the_restore_stores_the_code_and_the_text_of_a_string_box() {
        let mut ctx = context();
        let text = static_str("arithmetic error: division by zero");
        // SAFETY: `ctx` is a live thread state; `text` is borrowed for the call.
        let status = unsafe { azro_err_restore(&mut *ctx, 1, &text) };
        assert_eq!(status, 1);
        assert_eq!(ctx.pending_error, 1);
        assert_eq!(ctx.text, "arithmetic error: division by zero");
    }

    #[test]
    fn the_restore_refuses_the_code_zero_and_a_box_that_is_no_string() {
        let mut ctx = context();
        let text = static_str("x");
        let other = AzroValue {
            meta: u64::from(kind::INT),
            payload: 7,
        };
        // SAFETY: `ctx` is a live thread state; the boxes are borrowed.
        unsafe {
            assert_eq!(azro_err_restore(&mut *ctx, 0, &text), err::INTERNAL);
            assert_eq!(azro_err_restore(&mut *ctx, 1, &other), err::INTERNAL);
            assert_eq!(
                azro_err_restore(&mut *ctx, 1, std::ptr::null()),
                err::INTERNAL
            );
        }
        assert_eq!(ctx.pending_error, err::INTERNAL);
    }

    #[test]
    fn a_raised_value_is_the_type_error_with_the_text_of_the_print() {
        let cases: [(AzroValue, &str); 5] = [
            (
                AzroValue {
                    meta: u64::from(kind::INT),
                    payload: 3,
                },
                "3",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::FLOAT),
                    payload: 2.5f64.to_bits(),
                },
                "2.5",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::BOOL),
                    payload: 1,
                },
                "true",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::NONE),
                    payload: 0,
                },
                "null",
            ),
            (static_str("negative"), "negative"),
        ];
        for (value, printed) in cases {
            let mut ctx = context();
            // SAFETY: `ctx` is a live thread state; `value` is borrowed.
            let status = unsafe { azro_err_raise_value(&mut *ctx, &value) };
            assert_eq!(status, err::TYPE, "{printed}");
            assert_eq!(ctx.pending_error, err::TYPE, "{printed}");
            assert_eq!(ctx.text, format!("type error: {printed}"));
        }
    }

    /// The descriptor of a function of the program, as the lowering emits one
    /// for `twice`; its entry is never called.
    fn twice() -> &'static AzroFnDesc {
        Box::leak(Box::new(AzroFnDesc {
            name: b"twice".as_ptr(),
            name_len: 5,
            param_count: 0,
            params: std::ptr::null(),
            entry: None,
            env: std::ptr::null_mut(),
        }))
    }

    /// R44 is built on the text of the print: it stores `type error: ` and
    /// what [`value_text`] spells, for every kind that carries no handle: a
    /// function of the program and a native function by the name in the
    /// static descriptor each names, and the other boxes as [`format_box`]
    /// spells them. The kinds that carry a handle are bound by the scenarios
    /// of `heap::tests`, which need the managed heap.
    #[test]
    fn a_raised_value_stores_the_text_of_the_value_text() {
        let descriptor = twice() as *const AzroFnDesc as u64;
        let cases: [(AzroValue, &str); 7] = [
            (
                AzroValue {
                    meta: u64::from(kind::INT),
                    payload: 3,
                },
                "3",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::FLOAT),
                    payload: 2.5f64.to_bits(),
                },
                "2.5",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::BOOL),
                    payload: 1,
                },
                "true",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::NONE),
                    payload: 0,
                },
                "null",
            ),
            (static_str("negative"), "negative"),
            (
                AzroValue {
                    meta: u64::from(kind::FUNCTION),
                    payload: descriptor,
                },
                "<function twice>",
            ),
            (
                AzroValue {
                    meta: u64::from(kind::NATIVE_FUNCTION),
                    payload: descriptor,
                },
                "<builtin function twice>",
            ),
        ];
        for (value, printed) in cases {
            let mut ctx = context();
            let text = value_text(&mut ctx, &value).expect("the box is spelled");
            assert_eq!(text, printed.as_bytes(), "the text of the value");
            // SAFETY: `ctx` is a live thread state; `value` is borrowed.
            let status = unsafe { azro_err_raise_value(&mut *ctx, &value) };
            assert_eq!(status, err::TYPE, "{printed}");
            assert_eq!(
                ctx.text,
                format!("type error: {}", String::from_utf8_lossy(&text))
            );
        }
    }

    /// A box no arm of the text spells stays an internal error that names its
    /// kind, as every service refuses a box of a kind the language has no
    /// value of: the all-zero box, the box of a handle the runtime keeps to
    /// itself (`AZVK_REF`), a reserved kind, a `bool` box of a payload the
    /// language has no value of, and a function box that names no descriptor,
    /// which was a wild read before it was refused. A null pointer names no
    /// box.
    #[test]
    fn a_raised_box_no_arm_spells_is_an_internal_error_that_names_its_kind() {
        let cases = [
            AzroValue {
                meta: 0,
                payload: 0,
            },
            AzroValue {
                meta: u64::from(kind::REF),
                payload: 0,
            },
            AzroValue {
                meta: 13,
                payload: 0,
            },
            AzroValue {
                meta: u64::from(kind::BOOL),
                payload: 2,
            },
            AzroValue {
                meta: u64::from(kind::FUNCTION),
                payload: 0,
            },
        ];
        for value in cases {
            let mut ctx = context();
            // SAFETY: `ctx` is a live thread state; `value` is borrowed.
            let status = unsafe { azro_err_raise_value(&mut *ctx, &value) };
            assert_eq!(status, err::INTERNAL, "{value:?}");
            assert_eq!(ctx.pending_error, err::INTERNAL, "{value:?}");
            assert_eq!(
                ctx.text,
                format!(
                    "internal error: azro_err_raise_value received an invalid box of kind {}",
                    value.kind()
                ),
                "{value:?}"
            );
        }
        let mut ctx = context();
        // SAFETY: `ctx` is a live thread state.
        assert_eq!(
            unsafe { azro_err_raise_value(&mut *ctx, std::ptr::null()) },
            err::INTERNAL
        );
        assert_eq!(
            ctx.text,
            "internal error: azro_err_raise_value received no box"
        );
    }

    /// A box of a kind that is read through the managed heap, on a thread
    /// that has no heap, is an internal error that names the kind and the
    /// refusal of the heap; a closure names its name. The same boxes on a
    /// thread bound to a heap are the type error, in the scenarios of
    /// `heap::tests`. Before the text of a value was one function, a closure
    /// box was read here as a descriptor pointer: a wild read.
    #[test]
    fn a_raised_handle_the_heap_refuses_is_an_internal_error_that_names_the_kind() {
        let string = AzroValue {
            meta: u64::from(kind::STR) | (2 << 8),
            payload: heap::NO_HANDLE,
        };
        let closure = AzroValue {
            meta: u64::from(kind::FUNCTION) | kind::FUNCTION_CLOSURE,
            payload: heap::NO_HANDLE,
        };
        let mut ctx = context();
        // SAFETY: `ctx` is a live thread state; the boxes are borrowed.
        assert_eq!(
            unsafe { azro_err_raise_value(&mut *ctx, &string) },
            err::INTERNAL
        );
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert!(
            ctx.text.starts_with(&format!(
                "internal error: azro_err_raise_value received a box of kind {} it cannot read: ",
                kind::STR
            )),
            "{}",
            ctx.text
        );
        // SAFETY: `ctx` is a live thread state; the boxes are borrowed.
        assert_eq!(
            unsafe { azro_err_raise_value(&mut *ctx, &closure) },
            err::INTERNAL
        );
        assert!(ctx.text.starts_with(
            "internal error: azro_err_raise_value received a closure whose name cannot be read: "
        ));
    }

    #[test]
    fn the_take_without_a_pending_error_is_an_internal_error() {
        let mut ctx = context();
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is a live thread state; `out` is a 16-byte slot.
        let status = unsafe { azro_err_take(&mut *ctx, &mut out) };
        assert_eq!(status, err::INTERNAL);
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(
            out,
            AzroValue {
                meta: 0,
                payload: 0
            }
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A thread state on the Rust stack, as the services receive it.
    fn thread() -> Box<AzroThread> {
        Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH))
    }

    #[test]
    fn thread_layout_matches_section_5_2() {
        assert_eq!(std::mem::offset_of!(AzroThread, pending_error), 0);
        assert_eq!(std::mem::offset_of!(AzroThread, reserved), 4);
        assert_eq!(std::mem::offset_of!(AzroThread, call_depth), 8);
        assert_eq!(std::mem::offset_of!(AzroThread, max_call_depth), 16);
        assert!(std::mem::size_of::<AzroThread>() >= 24);
        assert_eq!(std::mem::align_of::<AzroThread>(), 8);
    }

    #[test]
    fn value_kwarg_param_and_descriptor_sizes() {
        assert_eq!(
            (
                std::mem::size_of::<AzroValue>(),
                std::mem::align_of::<AzroValue>()
            ),
            (16, 8)
        );
        assert_eq!(std::mem::offset_of!(AzroValue, payload), 8);
        assert_eq!(
            (
                std::mem::size_of::<AzroKwarg>(),
                std::mem::align_of::<AzroKwarg>()
            ),
            (32, 8)
        );
        assert_eq!(
            (
                std::mem::size_of::<AzroParam>(),
                std::mem::align_of::<AzroParam>()
            ),
            (24, 8)
        );
        assert_eq!(
            (
                std::mem::size_of::<AzroFnDesc>(),
                std::mem::align_of::<AzroFnDesc>()
            ),
            (48, 8)
        );
        assert_eq!(std::mem::offset_of!(AzroFnDesc, entry), 32);
        assert_eq!(std::mem::offset_of!(AzroFnDesc, env), 40);
    }

    #[test]
    fn abi_version_is_1_10() {
        // The services R46 to R50 and the code 19 are additions (AZ-0158):
        // the marker takes a minor version (the decision (456)). The services
        // R52 to R55 of a string are additions (AZ-0164; the decisions (495)
        // and (521)): the marker took the minor version 3, after 2 for R56
        // to R59 (AZ-0165): the order of the merges decided the number. The
        // methods of a string, R60 to R62, are additions (AZ-0171; the
        // decision (542)) a fourth, the code point of a string R63 (AZ-0325) a
        // fifth, and R64 and R65 (AZ-0342) a sixth.
        // The type error of two operand boxes, R10 (AZ-0343): the marker
        // takes the minor version 7; the dynamic binary operation R12
        // (AZ-0354) the minor version 8; the dynamic unary operation R11 and
        // the truthiness of a box R15 (AZ-0360) the minor version 9; the
        // number of collections R66 the minor version 10.
        assert_eq!(ABI_VERSION_1, 65546);
        assert_eq!((ABI_VERSION_1 >> 16, ABI_VERSION_1 & 0xffff), (1, 10));
        assert_eq!(azro_abi_version_1, 65546);
        assert_eq!(DEFAULT_MAX_CALL_DEPTH, 1000);
    }

    #[test]
    fn the_class_descriptor_is_laid_out_as_the_abi_states() {
        assert_eq!(
            (
                std::mem::size_of::<AzroClassField>(),
                std::mem::align_of::<AzroClassField>()
            ),
            (16, 8)
        );
        assert_eq!(
            (
                std::mem::size_of::<AzroClassMethod>(),
                std::mem::align_of::<AzroClassMethod>()
            ),
            (24, 8)
        );
        assert_eq!(
            (
                std::mem::size_of::<AzroClassDesc>(),
                std::mem::align_of::<AzroClassDesc>()
            ),
            (48, 8)
        );
        assert_eq!(std::mem::offset_of!(AzroClassDesc, name), 0);
        assert_eq!(std::mem::offset_of!(AzroClassDesc, name_len), 8);
        assert_eq!(std::mem::offset_of!(AzroClassMethod, descriptor), 16);
        assert_eq!(std::mem::offset_of!(AzroClassDesc, field_count), 16);
        assert_eq!(std::mem::offset_of!(AzroClassDesc, fields), 24);
        assert_eq!(std::mem::offset_of!(AzroClassDesc, method_count), 32);
        assert_eq!(std::mem::offset_of!(AzroClassDesc, methods), 40);
        assert_eq!(kind::CLASS, 11);
        assert_eq!(kind::INSTANCE, 12);
        assert_eq!(err::ATTRIBUTE, 19);
        assert_eq!(kind_name(kind::CLASS), "class");
        assert_eq!(kind_name(kind::INSTANCE), "instance");
        // The kinds 11 and 12 are no longer refused by the print of the kinds
        // that carry a handle: a class and an instance are printed by R3
        // through their own arms, never by `format_box`.
        assert!(
            format_box(&AzroValue {
                meta: u64::from(kind::CLASS),
                payload: 0
            })
            .is_err()
        );
        assert!(
            format_box(&AzroValue {
                meta: u64::from(kind::INSTANCE),
                payload: 0
            })
            .is_err()
        );
    }

    #[test]
    fn program_thread_runs_the_generated_entry_between_r1_and_r2() {
        // SAFETY: a test-only stand-in for the generated entry: one R3 call.
        #[unsafe(no_mangle)]
        unsafe extern "C" fn azro_program_main(ctx: *mut c_void) {
            let value = boxed(kind::INT, 0, 7);
            // SAFETY: the ctx of 6.5 is live and the box is local.
            unsafe { azro_io_print_value(ctx.cast(), &value) };
        }
        assert_eq!(program_thread(), 0);
    }

    #[test]
    fn floor_div_rem_follows_the_interpreter() {
        assert_eq!(floor_div_rem_i64(10, 3), Some((3, 1)));
        assert_eq!(floor_div_rem_i64(9, 3), Some((3, 0)));
        assert_eq!(floor_div_rem_i64(-7, 2), Some((-4, 1)));
        assert_eq!(floor_div_rem_i64(7, -2), Some((-4, -1)));
        assert_eq!(floor_div_rem_i64(-7, -2), Some((3, -1)));
        assert_eq!(floor_div_rem_i64(0, 5), Some((0, 0)));
        assert_eq!(floor_div_rem_i64(i64::MIN, 1), Some((i64::MIN, 0)));
        assert_eq!(floor_div_rem_i64(i64::MIN, -1), None);
        assert_eq!(floor_div_rem_i64(1, 0), None);
        assert_eq!(floor_div_rem_i64(-1, -1), Some((1, 0)));
    }

    #[test]
    fn floor_div_and_rem_services_write_on_ok_and_raise_otherwise() {
        let mut ctx = thread();
        let mut out = 0i64;
        // SAFETY: `ctx` and `out` are live and owned by this test.
        unsafe {
            assert_eq!(azro_num_floor_div_i64(&mut *ctx, -7, 2, &mut out), err::OK);
            assert_eq!(out, -4);
            assert_eq!(ctx.pending_error, 0);
            assert_eq!(azro_num_rem_i64(&mut *ctx, -7, 2, &mut out), err::OK);
            assert_eq!(out, 1);

            out = 0;
            assert_eq!(
                azro_num_floor_div_i64(&mut *ctx, 1, 0, &mut out),
                err::DIV_BY_ZERO
            );
            assert_eq!(out, 0, "the slot is written only on AZ_OK");
            assert_eq!(ctx.pending_error, err::DIV_BY_ZERO);
            assert_eq!(ctx.text, "arithmetic error: division by zero");

            assert_eq!(
                azro_num_floor_div_i64(&mut *ctx, i64::MIN, -1, &mut out),
                err::INT_DIV_OVERFLOW
            );
            assert_eq!(ctx.text, "arithmetic error: integer division overflow");

            assert_eq!(
                azro_num_rem_i64(&mut *ctx, 1, 0, &mut out),
                err::MOD_BY_ZERO
            );
            assert_eq!(ctx.text, "arithmetic error: modulo by zero");

            assert_eq!(
                azro_num_rem_i64(&mut *ctx, i64::MIN, -1, &mut out),
                err::INT_MOD_OVERFLOW
            );
            assert_eq!(ctx.text, "arithmetic error: integer modulo overflow");
        }
    }

    #[test]
    fn raise_stores_the_text_of_codes_1_to_7_and_refuses_the_others() {
        let mut ctx = thread();
        // SAFETY: `ctx` is live and owned by this test.
        unsafe {
            for (code, text) in [
                (err::DIV_BY_ZERO, "arithmetic error: division by zero"),
                (
                    err::INT_DIV_OVERFLOW,
                    "arithmetic error: integer division overflow",
                ),
                (err::MOD_BY_ZERO, "arithmetic error: modulo by zero"),
                (
                    err::INT_MOD_OVERFLOW,
                    "arithmetic error: integer modulo overflow",
                ),
                (err::STACK_OVERFLOW, "stack overflow: max depth 1000"),
                (err::INTERNAL, "internal error: raised by generated code"),
            ] {
                assert_eq!(azro_err_raise(&mut *ctx, code), code);
                assert_eq!(ctx.pending_error, code);
                assert_eq!(ctx.text, text);
            }
            // Codes 8 to 16 are raised by their own service alone: R7
            // composes no detail for them (R22 records the code 8, R18 the
            // 13 to 15, R1 ends with the 16 before any state exists).
            for code in [8, 9, 10, 11, 12, 13, 14, 15, 16, 0, -1, 99] {
                assert_eq!(azro_err_raise(&mut *ctx, code), err::INTERNAL);
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert!(
                    ctx.text.starts_with("internal error: unknown error code"),
                    "{}",
                    ctx.text
                );
            }
        }
    }

    /// R41 names the binding a read of an unstored module-level slot found
    /// (AZ-0149): the code 10 and the line of the retired interpreter,
    /// whatever the length of the name; a name of no byte is the empty name.
    #[test]
    fn undefined_name_stores_the_code_10_with_the_name_of_the_binding() {
        let mut ctx = thread();
        // SAFETY: `ctx` is live and owned by this test; each name is a
        // readable slice of the length passed.
        unsafe {
            for bytes in [b"x".as_slice(), b"a_long_name_of_a_binding".as_slice()] {
                assert_eq!(
                    azro_err_undefined_name(&mut *ctx, bytes.as_ptr(), bytes.len() as u64),
                    err::UNDEFINED_NAME
                );
                assert_eq!(ctx.pending_error, err::UNDEFINED_NAME);
                assert_eq!(ctx.pending_error, 10);
                assert_eq!(
                    ctx.text,
                    format!("name `{}` is not defined", String::from_utf8_lossy(bytes))
                );
            }
            assert_eq!(
                azro_err_undefined_name(&mut *ctx, std::ptr::null(), 0),
                err::UNDEFINED_NAME
            );
            assert_eq!(ctx.text, "name `` is not defined");
        }
    }

    fn boxed(kind: u8, meta_high: u64, payload: u64) -> AzroValue {
        AzroValue {
            meta: u64::from(kind) | (meta_high << 8),
            payload,
        }
    }

    #[test]
    fn print_value_formats_the_slice_0_kinds_like_the_interpreter() {
        let mut ctx = thread();
        let samples: [(AzroValue, &str); 12] = [
            (boxed(kind::INT, 0, 42u64), "42"),
            (boxed(kind::INT, 0, (-7i64) as u64), "-7"),
            (boxed(kind::BOOL, 0, 1), "true"),
            (boxed(kind::BOOL, 0, 0), "false"),
            (boxed(kind::NONE, 0, 0), "null"),
            (boxed(kind::FLOAT, 0, 3.0f64.to_bits()), "3.0"),
            (boxed(kind::FLOAT, 0, (-0.0f64).to_bits()), "-0.0"),
            (
                boxed(kind::FLOAT, 0, (0.1f64 + 0.2).to_bits()),
                "0.30000000000000004",
            ),
            (
                boxed(kind::FLOAT, 0, 1e21f64.to_bits()),
                "1000000000000000000000.0",
            ),
            (boxed(kind::FLOAT, 0, f64::NAN.to_bits()), "nan"),
            (boxed(kind::FLOAT, 0, f64::NEG_INFINITY.to_bits()), "-inf"),
            (boxed(kind::INVALID, 0, 0), ""),
        ];
        let static_text = b"hi";
        let str_box = boxed(
            kind::STR_STATIC,
            static_text.len() as u64,
            static_text.as_ptr() as u64,
        );
        // SAFETY: `ctx` is live and owned by this test; the boxes are local.
        unsafe {
            for (value, _) in &samples[..11] {
                assert_eq!(azro_io_print_value(&mut *ctx, value), err::OK, "{value:?}");
                assert_eq!(ctx.pending_error, 0);
            }
            assert_eq!(azro_io_print_value(&mut *ctx, &str_box), err::OK);
            let invalid = samples[11].0;
            assert_eq!(azro_io_print_value(&mut *ctx, &invalid), err::INTERNAL);
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!(
                ctx.text,
                "internal error: azro_io_print_value received an invalid box of kind 0"
            );
            for kind in [6u8, 7, 8, 11, 12, 16, 17, 200] {
                let reserved = boxed(kind, 0, 0);
                assert_eq!(azro_io_print_value(&mut *ctx, &reserved), err::INTERNAL);
            }
        }
        assert_eq!(
            format_box(&boxed(kind::BOOL, 0, 2)),
            Err("bool box with payload 2".to_owned())
        );
    }

    #[test]
    fn text_of_a_value_follows_prn_3() {
        assert_eq!(
            format_box(&boxed(kind::INT, 0, i64::MIN as u64)).ok(),
            Some(i64::MIN.to_string().into_bytes())
        );
        assert_eq!(
            format_box(&boxed(kind::FLOAT, 0, f64::INFINITY.to_bits())).ok(),
            Some(b"inf".to_vec())
        );
        assert_eq!(
            format_box(&boxed(kind::FLOAT, 0, 123456789.125f64.to_bits())).ok(),
            Some(b"123456789.125".to_vec())
        );
    }

    /// The text of a float box for the values the interpreter printed on the
    /// floats of `print_value_kinds` and on a probe of literals (AZ-0065):
    /// `2.5` and `-2.5` as they are, one fraction digit for a whole float
    /// (`4.0`, `3.0`, `100.0`, `1e21`), the sign of a negative zero kept.
    /// The box is the one the lowering builds: the kind byte alone in
    /// `meta`, the bit pattern of the double in `payload` (3.3).
    #[test]
    fn a_float_box_prints_the_text_of_the_interpreter() {
        let samples: [(f64, &str); 9] = [
            (2.5, "2.5"),
            (4.0, "4.0"),
            (-2.5, "-2.5"),
            (-0.0, "-0.0"),
            (1e21, "1000000000000000000000.0"),
            (0.1, "0.1"),
            (100.0, "100.0"),
            (3.0, "3.0"),
            (0.015, "0.015"),
        ];
        let mut ctx = thread();
        for (number, text) in samples {
            let value = AzroValue {
                meta: u64::from(kind::FLOAT),
                payload: number.to_bits(),
            };
            assert_eq!(
                format_box(&value).ok(),
                Some(text.as_bytes().to_vec()),
                "{number}"
            );
            // SAFETY: `ctx` is live and owned by this test; the box is local.
            assert_eq!(unsafe { azro_io_print_value(&mut *ctx, &value) }, err::OK);
            assert_eq!(ctx.pending_error, 0);
        }
    }

    #[test]
    fn write_bytes_reports_output_errors_and_writes_the_text() {
        let mut ctx = thread();
        // SAFETY: `ctx` is live; the bytes are static.
        unsafe {
            assert_eq!(azro_io_write(&mut *ctx, b"ab".as_ptr(), 2), err::OK);
            assert_eq!(azro_io_write(&mut *ctx, b"ab".as_ptr(), 0), err::OK);
            assert_eq!(azro_io_write(&mut *ctx, std::ptr::null(), 1), err::INTERNAL);
            assert_eq!(
                ctx.text,
                "internal error: azro_io_write received a null pointer"
            );
        }
    }

    #[test]
    fn sanitizer_drops_control_and_direction_marks() {
        assert_eq!(
            sanitize_terminal_text("a\u{1b}[31mb\u{202e}", 4096),
            "a[31mb"
        );
        assert_eq!(sanitize_terminal_text("abcdef", 3), "abc");
        assert_eq!(
            sanitize_terminal_text("name `y` is not defined\n", 4096),
            "name `y` is not defined"
        );
    }

    /// R17 on the pairs the corpus case `string_comparisons` records, on the
    /// empty string, on prefixes, on bytes above 127 (the order is unsigned:
    /// that of the code points), on an embedded zero byte and on two long
    /// strings: the order of two `str` values in the interpreter, `-1`, 0 or
    /// 1; `pending_error` stays 0.
    #[test]
    fn string_comparison_orders_two_static_strings_like_the_interpreter() {
        let long = "abcdefghij".repeat(20);
        let mut ctx = thread();
        // SAFETY: `ctx` is live and owned by this test; each text is a `str`
        // whose bytes stay valid for the call, as the bytes of the static
        // storage of an executable do.
        unsafe {
            for (left, right) in [
                ("ab", "ab"),
                ("ab", "cd"),
                ("cd", "ab"),
                ("apple", "banana"),
                ("banana", "apple"),
                ("Z", "a"),
                ("a", "Z"),
                ("abc", "abc"),
                ("b", "a"),
                ("a", ""),
                ("", ""),
                ("", "a"),
                ("ab", "abc"),
                ("abc", "ab"),
                ("é", "z"),
                ("z", "é"),
                ("é", "f"),
                ("\u{10FFFF}", "\u{FFFD}"),
                ("ab\0", "ab"),
                ("ab\0c", "ab\0"),
                (long.as_str(), long.as_str()),
                (long.as_str(), format!("{long}b").as_str()),
            ] {
                let expected = match left.cmp(right) {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => 1,
                };
                assert_eq!(order_of_bytes(left.as_bytes(), right.as_bytes()), expected);
                let order = azro_str_cmp_static(
                    &mut *ctx,
                    left.as_ptr(),
                    left.len() as u64,
                    right.as_ptr(),
                    right.len() as u64,
                );
                assert_eq!(order, expected, "{left:?} and {right:?}");
                assert_eq!(ctx.pending_error, 0);
            }
        }
    }

    /// The comparison through the borrowed pair of a box `AZVK_STR_STATIC`
    /// (3.3): the length above the kind byte in `meta`, the address in
    /// `payload`, as R3 reads them.
    #[test]
    fn string_comparison_reads_the_pair_of_a_box() {
        let text = b"azro";
        let string = boxed(kind::STR_STATIC, text.len() as u64, text.as_ptr() as u64);
        let other = b"azrp";
        let other_box = boxed(kind::STR_STATIC, other.len() as u64, other.as_ptr() as u64);
        let mut ctx = thread();
        // SAFETY: `ctx` is live and owned by this test; the two boxes point
        // to bytes that stay valid for the calls.
        unsafe {
            let address = |value: &AzroValue| value.payload as *const u8;
            let length = |value: &AzroValue| (value.meta >> 8) as usize;
            assert_eq!(
                azro_str_cmp_static(
                    &mut *ctx,
                    address(&string),
                    length(&string) as u64,
                    address(&other_box),
                    length(&other_box) as u64
                ),
                -1
            );
            assert_eq!(
                azro_str_cmp_static(
                    &mut *ctx,
                    address(&string),
                    length(&string) as u64,
                    address(&string),
                    length(&string) as u64
                ),
                0
            );
            assert_eq!(ctx.pending_error, 0);
        }
    }

    /// A box `AZVK_STR_STATIC` over `text`, as generated code builds one.
    fn static_box(text: &[u8]) -> AzroValue {
        boxed(kind::STR_STATIC, text.len() as u64, text.as_ptr() as u64)
    }

    /// The six predicates of the comparisons of the language, applied to the
    /// order R17 and R22 return: `==`, `!=`, `<`, `<=`, `>`, `>=` are that
    /// order compared with 0.
    fn predicates(order: i64) -> [bool; 6] {
        [
            order == 0,
            order != 0,
            order < 0,
            order <= 0,
            order > 0,
            order >= 0,
        ]
    }

    /// R22 on two boxes `AZVK_STR_STATIC`: the order of R17 on the same
    /// bytes, on the pairs the corpus case `string_comparisons` records, on
    /// the empty string, on prefixes and on a box compared with itself; the
    /// six predicates of the order are those of the interpreter on the two
    /// `str` values; `pending_error` stays 0.
    #[test]
    fn string_comparison_of_two_boxes_orders_two_static_strings_like_r17() {
        let long = "abcdefghij".repeat(20);
        let mut ctx = thread();
        // SAFETY: `ctx` is live and owned by this test; each text is a `str`
        // whose bytes stay valid for the calls.
        unsafe {
            for (left, right) in [
                ("ab", "ab"),
                ("ab", "cd"),
                ("cd", "ab"),
                ("apple", "banana"),
                ("Z", "a"),
                ("a", ""),
                ("", ""),
                ("", "a"),
                ("ab", "abc"),
                ("abc", "ab"),
                ("é", "z"),
                ("ab\0", "ab"),
                (long.as_str(), long.as_str()),
                (long.as_str(), format!("{long}b").as_str()),
            ] {
                let expected = order_of_bytes(left.as_bytes(), right.as_bytes());
                let (a, b) = (static_box(left.as_bytes()), static_box(right.as_bytes()));
                let order = azro_str_cmp(&mut *ctx, &a, &b);
                assert_eq!(order, expected, "{left:?} and {right:?}");
                assert_eq!(
                    azro_str_cmp_static(
                        &mut *ctx,
                        left.as_ptr(),
                        left.len() as u64,
                        right.as_ptr(),
                        right.len() as u64
                    ),
                    order,
                    "R17 and R22 agree on two static strings"
                );
                // The interpreter's comparisons of the two `str` values.
                let truth = [
                    left == right,
                    left != right,
                    left < right,
                    left <= right,
                    left > right,
                    left >= right,
                ];
                assert_eq!(predicates(order), truth, "{left:?} and {right:?}");
                assert_eq!(ctx.pending_error, 0);
            }
            // A box compared with itself, through the same address.
            let one = static_box(b"same");
            assert_eq!(azro_str_cmp(&mut *ctx, &one, &one), 0);
            assert_eq!(ctx.pending_error, 0);
        }
    }

    /// R22 refuses a box that is not a string with the code 8, the code of a
    /// type error, and gives the order 0, whatever the other operand is; the
    /// all-zero box and a box that is not there are the code 7. The pending
    /// code is what the next failing step or the end of the program reports.
    #[test]
    fn string_comparison_refuses_a_box_that_is_not_a_string() {
        let mut ctx = thread();
        let text = static_box(b"azro");
        // SAFETY: `ctx` is live and owned by this test; the boxes are local.
        unsafe {
            for other in [
                boxed(kind::INT, 0, 1),
                boxed(kind::FLOAT, 0, 1.0f64.to_bits()),
                boxed(kind::BOOL, 0, 1),
                boxed(kind::NONE, 0, 0),
                boxed(kind::FUNCTION, 0, 0),
                boxed(kind::NATIVE_FUNCTION, 0, 0),
                boxed(kind::REF, 0, 0),
                boxed(6, 0, 0),
                boxed(200, 0, 0),
            ] {
                for (a, b) in [(&other, &text), (&text, &other)] {
                    let order = azro_str_cmp(&mut *ctx, a, b);
                    assert_eq!(order, 0, "the box of kind {}", other.kind());
                    assert_eq!(ctx.pending_error, err::TYPE);
                    assert_eq!(err::TYPE, 8);
                    // The text of R22 carries the kind of the diagnostic,
                    // as R16 does: an internal error of a call the lowering
                    // never emits, which no golden line records.
                    assert_eq!(
                        ctx.text,
                        format!(
                            "type error: azro_str_cmp compares two strings and received a box of kind {}",
                            other.kind()
                        )
                    );
                }
            }
            // The all-zero box and a missing box: an internal error.
            let invalid = boxed(kind::INVALID, 0, 0);
            assert_eq!(azro_str_cmp(&mut *ctx, &invalid, &text), 0);
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!(
                ctx.text,
                "internal error: azro_str_cmp received an invalid box of kind 0"
            );
            assert_eq!(azro_str_cmp(&mut *ctx, &text, std::ptr::null()), 0);
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!(ctx.text, "internal error: azro_str_cmp received no box");
            // A valid comparison after a refusal leaves the pending code in
            // place: the service writes no error on success (6.1).
            assert_eq!(azro_str_cmp(&mut *ctx, &text, &text), 0);
            assert_eq!(ctx.pending_error, err::INTERNAL);
        }
    }

    /// The bits of `kinds` for the kinds listed: bit `k` for the kind `k`.
    fn abi_kinds(kinds: &[u8]) -> u32 {
        kinds.iter().fold(0, |bits, kind| bits | (1u32 << kind))
    }

    /// R16 accepts the kinds whose bits are set and leaves the thread state
    /// alone; a box of another kind records the code 8 with the accepted
    /// kinds in ascending order joined by `or`, and the kind of the box; the
    /// text of the index of a list is that of the recorded case
    /// R37 (AZ-0099, TYPES-19): the two texts of the retired interpreter on
    /// a value of a kind it does not index, the kind named; the invalid box
    /// and a null pointer are an internal error.
    #[test]
    fn not_indexable_names_the_kind_for_a_read_and_for_a_store() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let float = boxed(kind::FLOAT, 0, 1.0f64.to_bits());
        let invalid = boxed(kind::INVALID, 0, 0);
        // SAFETY: `ctx` is live and owned by this test; the boxes are local.
        unsafe {
            assert_eq!(azro_err_not_indexable(ctx, &int, 0), err::TYPE);
            assert_eq!(ctx.pending_error, 8);
            assert_eq!(ctx.text, "type error: int does not support indexing");
            assert_eq!(azro_err_not_indexable(ctx, &int, 1), err::TYPE);
            assert_eq!(ctx.text, "type error: int does not support item assignment");
            assert_eq!(azro_err_not_indexable(ctx, &float, 0), err::TYPE);
            assert_eq!(ctx.text, "type error: float does not support indexing");
            assert_eq!(azro_err_not_indexable(ctx, &invalid, 0), err::INTERNAL);
            assert_eq!(
                azro_err_not_indexable(ctx, std::ptr::null(), 1),
                err::INTERNAL
            );
        }
    }

    /// `list_index_type_error` (decision (186) of the Director).
    #[test]
    fn annotation_check_accepts_its_kinds_and_names_the_others() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let float = boxed(kind::FLOAT, 0, 1.0f64.to_bits());
        let text = b"abc";
        let string = boxed(kind::STR_STATIC, text.len() as u64, text.as_ptr() as u64);
        let boolean = boxed(kind::BOOL, 0, 1);
        let invalid = boxed(kind::INVALID, 0, 0);
        // SAFETY: `ctx` is live and owned by this test; the boxes are local
        // and the bytes of `text` outlive the calls.
        unsafe {
            assert_eq!(
                azro_err_type_check(ctx, &int, abi_kinds(&[kind::INT])),
                err::OK
            );
            assert_eq!(ctx.pending_error, 0);
            assert_eq!(
                azro_err_type_check(ctx, &float, abi_kinds(&[kind::INT])),
                err::TYPE
            );
            assert_eq!(ctx.pending_error, 8);
            assert_eq!(ctx.text, "type error: expected int, got float");
            assert_eq!(
                azro_err_type_check(ctx, &float, abi_kinds(&[kind::NONE, kind::INT, kind::STR])),
                err::TYPE
            );
            assert_eq!(
                ctx.text,
                "type error: expected int or none or str, got float"
            );
            assert_eq!(
                azro_err_type_check(ctx, &string, abi_kinds(&[kind::STR_STATIC])),
                err::OK
            );
            assert_eq!(
                azro_err_type_check(ctx, &string, abi_kinds(&[kind::INT])),
                err::TYPE
            );
            assert_eq!(ctx.text, "type error: expected int, got str");
            // A `bool` is not an `int` for the check (F4: the retired
            // interpreter accepted `true` as 1; the compiled program refuses).
            assert_eq!(
                azro_err_type_check(ctx, &boolean, abi_kinds(&[kind::INT])),
                err::TYPE
            );
            assert_eq!(ctx.text, "type error: expected int, got bool");
            // The all-zero box and a missing box are internal errors.
            assert_eq!(
                azro_err_type_check(ctx, &invalid, abi_kinds(&[kind::INT])),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_err_type_check received an invalid box of kind 0"
            );
            assert_eq!(
                azro_err_type_check(ctx, std::ptr::null(), abi_kinds(&[kind::INT])),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_err_type_check received no box"
            );
        }
        assert_eq!(accepted_kinds(abi_kinds(&[kind::INT])), "int");
        assert_eq!(
            accepted_kinds(abi_kinds(&[kind::INT, kind::NONE])),
            "int or none"
        );
        assert_eq!(
            accepted_kinds(abi_kinds(&[kind::NONE, kind::INT])),
            "int or none"
        );
        assert_eq!(accepted_kinds(0), "");
        assert_eq!(kind_name(kind::LIST), "list");
        assert_eq!(kind_name(kind::NATIVE_FUNCTION), "builtin_function");
        assert_eq!(kind_name(99), "a kind the runtime does not name");
    }

    /// R16 records the text the retired interpreter printed for the index of
    /// a list by a `float`: its conversion of the index returned the type
    /// error `expected int, got float` (`crates/azro-interpreter/src/lib.rs`,
    /// `as_int`, at the commit before the interpreter was retired), which its
    /// display printed with the kind: `type error: expected int, got float`
    /// (the decision (266) of the Director). The golden line of status of the
    /// case `list_index_type_error` carries the same text.
    #[test]
    fn annotation_check_records_the_text_of_the_retired_interpreter_for_an_index() {
        let mut ctx = thread();
        let float = boxed(kind::FLOAT, 0, 1.0f64.to_bits());
        // SAFETY: `ctx` is live and owned by this test; the box is local.
        unsafe {
            assert_eq!(
                azro_err_type_check(&mut *ctx, &float, abi_kinds(&[kind::INT])),
                err::TYPE
            );
        }
        assert_eq!(ctx.pending_error, err::TYPE);
        assert_eq!(ctx.text, "type error: expected int, got float");
    }

    /// R10 composes the detail of its table for the pairs with a `str`
    /// operand (AZ-0343; D3 of the plan of the dynamic values): the text of
    /// the retired interpreter under the code 8, as the dynamic concatenation
    /// raises it when the kind test refuses its other operand. A combination
    /// the interpreter accepts, the all-zero box and a code outside 1 to 25
    /// are the error 7: the compiler called the wrong service.
    #[test]
    fn err_type_text() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let text = b"abc";
        let string = boxed(kind::STR_STATIC, text.len() as u64, text.as_ptr() as u64);
        let managed = boxed(kind::STR, 3, 0);
        let int = boxed(kind::INT, 0, 1);
        let float = boxed(kind::FLOAT, 0, 1.0f64.to_bits());
        let boolean = boxed(kind::BOOL, 0, 1);
        let none = boxed(kind::NONE, 0, 0);
        let list = boxed(kind::LIST, 0, 0);
        let dict = boxed(kind::DICT, 0, 0);
        let function = boxed(kind::FUNCTION, 0, 0);
        let native = boxed(kind::NATIVE_FUNCTION, 0, 0);
        let invalid = boxed(kind::INVALID, 0, 0);
        // SAFETY: `ctx` is live and owned by this test; the boxes are local
        // and the bytes of `text` outlive the calls.
        unsafe {
            // `str` with `int`, `float` or `bool`: one row of the table,
            // both orders for an `int`; a managed string is a `str` too.
            for (l, r, detail) in [
                (&string, &int, "unsupported operator on str and int: Add"),
                (
                    &string,
                    &float,
                    "unsupported operator on str and float: Add",
                ),
                (
                    &string,
                    &boolean,
                    "unsupported operator on str and bool: Add",
                ),
                (&int, &string, "unsupported operator on int and str: Add"),
                (&managed, &int, "unsupported operator on str and int: Add"),
            ] {
                assert_eq!(azro_err_type(ctx, op::ADD, l, r), err::TYPE);
                assert_eq!(ctx.pending_error, err::TYPE);
                assert_eq!(ctx.text, format!("type error: {detail}"));
            }
            // `str` with the null value, a function, a list or a dict: the
            // row of any other pair, with the name of the kind as the
            // interpreter's `type_name` spelled it.
            for (r, ty) in [
                (&none, "NoneType"),
                (&function, "function"),
                (&native, "builtin_function"),
                (&list, "list"),
                (&dict, "dict"),
            ] {
                assert_eq!(azro_err_type(ctx, op::ADD, &string, r), err::TYPE);
                assert_eq!(
                    ctx.text,
                    format!("type error: unsupported operand types for Add: str and {ty}")
                );
            }
            // The five operators a `float` does not take, and a `str` with a
            // `str` under another operator than `+`: their own rows.
            assert_eq!(azro_err_type(ctx, op::SHL, &float, &int), err::TYPE);
            assert_eq!(
                ctx.text,
                "type error: unsupported operator on float/int: Shl"
            );
            assert_eq!(azro_err_type(ctx, op::SUB, &string, &string), err::TYPE);
            assert_eq!(ctx.text, "type error: unsupported operator on str: Sub");
            // The membership: a string on the right wants one on the left,
            // and another right operand names its kind.
            assert_eq!(azro_err_type(ctx, op::IN, &int, &string), err::TYPE);
            assert_eq!(ctx.text, "type error: 'in <str>' requires str operand");
            assert_eq!(azro_err_type(ctx, op::NOT_IN, &string, &list), err::TYPE);
            assert_eq!(ctx.text, "type error: cannot use 'in' on list");
            // A unary operator takes `l` alone, `r` absent.
            assert_eq!(
                azro_err_type(ctx, op::NEG, &string, std::ptr::null()),
                err::TYPE
            );
            assert_eq!(ctx.text, "type error: bad operand for unary Neg: str");
            // A combination the interpreter accepts: the error 7.
            for (code, l, r) in [
                (op::ADD, &string, &string),
                (op::MUL, &string, &int),
                (op::ADD, &int, &int),
                (op::IS, &none, &int),
            ] {
                assert_eq!(azro_err_type(ctx, code, l, r), err::INTERNAL, "{code}");
            }
            assert_eq!(
                azro_err_type(ctx, op::NEG, &int, std::ptr::null()),
                err::INTERNAL
            );
            // The all-zero box, a box that is absent and a code outside the
            // table: the error 7.
            assert_eq!(
                azro_err_type(ctx, op::ADD, &invalid, &string),
                err::INTERNAL
            );
            assert_eq!(
                azro_err_type(ctx, op::ADD, std::ptr::null(), &string),
                err::INTERNAL
            );
            assert_eq!(
                azro_err_type(ctx, op::ADD, &string, std::ptr::null()),
                err::INTERNAL
            );
            assert_eq!(azro_err_type(ctx, 26, &string, &int), err::INTERNAL);
            assert_eq!(azro_err_type(ctx, 0, &string, &int), err::INTERNAL);
        }
    }

    /// R12 on two boxes: the status, the box written to `out` and the text
    /// of the thread; `out` is read only on `AZ_OK`.
    fn dy_binop(
        ctx: &mut AzroThread,
        op: i32,
        l: &AzroValue,
        r: &AzroValue,
    ) -> (i32, AzroValue, String) {
        let mut out = boxed(kind::INVALID, 0, 0);
        // SAFETY: `ctx` is live and owned by the test; the boxes are local
        // and `out` is a 16-byte slot of the test.
        let status = unsafe { azro_dy_binop(ctx, op, l, r, &mut out) };
        let text = ctx.text.clone();
        (status, out, text)
    }

    /// The two `int` boxes of `a` and `b`.
    fn two_ints(a: i64, b: i64) -> (AzroValue, AzroValue) {
        (boxed(kind::INT, 0, a as u64), boxed(kind::INT, 0, b as u64))
    }

    /// The box of a `float`.
    fn a_float(value: f64) -> AzroValue {
        boxed(kind::FLOAT, 0, value.to_bits())
    }

    /// R12 answers the arithmetic of two `int` as the interpreter does
    /// (6.3, the first row): `+`, `-` and `*` wrap; `/` is the `float` of
    /// the true division; `//` and `%` floor; `**` is the wrapping power for
    /// an exponent of 0 or more and a `float` otherwise; `&`, `|`, `^`, `<<`
    /// and `>>` are the integer operators; the six comparisons give a `bool`.
    #[test]
    fn dy_binop_int_arithmetic() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let (status, out, _) = dy_binop(
            ctx,
            op::ADD,
            &boxed(kind::INT, 0, i64::MAX as u64),
            &boxed(kind::INT, 0, 1),
        );
        assert_eq!(status, err::OK);
        assert_eq!((out.kind(), out.payload as i64), (kind::INT, i64::MIN));
        for (code, a, b, expected) in [
            (op::ADD, 7, 5, 12),
            (op::SUB, 7, 5, 2),
            (op::MUL, 7, 5, 35),
            (op::FLOORDIV, 7, 2, 3),
            (op::FLOORDIV, -7, 2, -4),
            (op::MOD, 7, 2, 1),
            (op::MOD, -7, 2, 1),
            (op::POW, 2, 10, 1024),
            (op::POW, 5, 0, 1),
            (op::BITAND, 6, 3, 2),
            (op::BITOR, 6, 3, 7),
            (op::BITXOR, 6, 3, 5),
            (op::SHL, 1, 63, i64::MIN),
            (op::SHR, -1, 1, -1),
        ] {
            let (l, r) = two_ints(a, b);
            let (status, out, text) = dy_binop(ctx, code, &l, &r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(
                (out.kind(), out.payload as i64),
                (kind::INT, expected),
                "{code}"
            );
        }
        // `/`: both operands become `f64` and the quotient is a `float`.
        let (l, r) = two_ints(7, 2);
        let (status, out, _) = dy_binop(ctx, op::DIV, &l, &r);
        assert_eq!(status, err::OK);
        assert_eq!(out.kind(), kind::FLOAT);
        assert_eq!(f64::from_bits(out.payload), 3.5);
        // `**` with a negative exponent: the `float` power.
        let (l, r) = two_ints(2, -1);
        let (status, out, _) = dy_binop(ctx, op::POW, &l, &r);
        assert_eq!(status, err::OK);
        assert_eq!(out.kind(), kind::FLOAT);
        assert_eq!(f64::from_bits(out.payload), 0.5);
        // The six comparisons.
        for (code, expected) in [
            (op::EQ, false),
            (op::NE, true),
            (op::LT, true),
            (op::LE, true),
            (op::GT, false),
            (op::GE, false),
        ] {
            let (l, r) = two_ints(1, 2);
            let (status, out, _) = dy_binop(ctx, code, &l, &r);
            assert_eq!(status, err::OK);
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
    }

    /// The errors of two `int` under R12: the codes 1 to 4 of R5 and R6 with
    /// the arithmetic texts, and the code 9 of a shift count outside 0 to 63
    /// with its text.
    #[test]
    fn dy_binop_int_errors() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let zero = boxed(kind::INT, 0, 0);
        let minus_one = boxed(kind::INT, 0, (-1i64) as u64);
        let smallest = boxed(kind::INT, 0, i64::MIN as u64);
        let seven = boxed(kind::INT, 0, 7);
        for (code, l, r, expected, text) in [
            (
                op::DIV,
                &seven,
                &zero,
                err::DIV_BY_ZERO,
                "arithmetic error: division by zero",
            ),
            (
                op::FLOORDIV,
                &seven,
                &zero,
                err::DIV_BY_ZERO,
                "arithmetic error: division by zero",
            ),
            (
                op::FLOORDIV,
                &smallest,
                &minus_one,
                err::INT_DIV_OVERFLOW,
                "arithmetic error: integer division overflow",
            ),
            (
                op::MOD,
                &seven,
                &zero,
                err::MOD_BY_ZERO,
                "arithmetic error: modulo by zero",
            ),
            (
                op::MOD,
                &smallest,
                &minus_one,
                err::INT_MOD_OVERFLOW,
                "arithmetic error: integer modulo overflow",
            ),
        ] {
            let (status, out, found) = dy_binop(ctx, code, l, r);
            assert_eq!(status, expected, "{text}");
            assert_eq!(found, text);
            assert_eq!(out.kind(), kind::INVALID, "nothing is written on an error");
        }
        for (code, count) in [(op::SHL, 64), (op::SHR, -1)] {
            let (l, r) = two_ints(1, count);
            let (status, _, text) = dy_binop(ctx, code, &l, &r);
            assert_eq!(status, err::VALUE);
            assert_eq!(
                text,
                format!("value error: shift count must be in 0..64, got {count}")
            );
        }
        // The counts at the two ends of the range are accepted.
        for count in [0, 63] {
            let (l, r) = two_ints(1, count);
            let (status, _, text) = dy_binop(ctx, op::SHL, &l, &r);
            assert_eq!(status, err::OK, "{text}");
        }
    }

    /// A `float` beside a `float` or an `int` (6.3, the second row): the
    /// arithmetic on `f64`, the comparisons with the `int` converted, and the
    /// code 8 for the five operators a `float` does not take, with the three
    /// texts of the table of R10. `/` and `//` raise the code 1 and `%` the
    /// code 3 for a divisor of 0.0 or -0.0.
    #[test]
    fn dy_binop_float_arithmetic_and_errors() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let two = boxed(kind::INT, 0, 2);
        let seven = a_float(7.0);
        for (code, l, r, expected) in [
            (op::ADD, &seven, &two, 9.0),
            (op::SUB, &seven, &two, 5.0),
            (op::MUL, &seven, &two, 14.0),
            (op::DIV, &seven, &two, 3.5),
            (op::FLOORDIV, &seven, &two, 3.0),
            (op::FLOORDIV, &a_float(-7.5), &two, -4.0),
            (op::MOD, &a_float(-7.5), &two, 0.5),
            (op::POW, &two, &seven, 128.0),
        ] {
            let (status, out, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(out.kind(), kind::FLOAT, "{code}");
            assert_eq!(f64::from_bits(out.payload), expected, "{code}");
        }
        // The `int` on either side.
        let (status, out, _) = dy_binop(ctx, op::DIV, &two, &a_float(4.0));
        assert_eq!(status, err::OK);
        assert_eq!(f64::from_bits(out.payload), 0.5);
        // `1 == 1.0`: the `int` is converted before the comparison.
        let (l, r) = two_ints(1, 1);
        let one_float = a_float(1.0);
        for (code, a, b, expected) in [
            (op::EQ, &l, &one_float, true),
            (op::NE, &l, &one_float, false),
            (op::LT, &l, &one_float, false),
            (op::LE, &l, &one_float, true),
            (op::GT, &one_float, &r, false),
            (op::GE, &one_float, &r, true),
        ] {
            let (status, out, text) = dy_binop(ctx, code, a, b);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
        // The five operators a `float` does not take.
        for (l, r, detail) in [
            (
                &seven,
                &a_float(2.0),
                "unsupported operator on float: BitAnd",
            ),
            (&two, &seven, "unsupported operator on int/float: Shl"),
            (&seven, &two, "unsupported operator on float/int: Shr"),
        ] {
            let code = match detail.rsplit(' ').next() {
                Some("BitAnd") => op::BITAND,
                Some("Shl") => op::SHL,
                _ => op::SHR,
            };
            let (status, _, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::TYPE);
            assert_eq!(text, format!("type error: {detail}"));
        }
        // A divisor of 0.0 or -0.0.
        for (code, divisor, expected, text) in [
            (
                op::DIV,
                0.0,
                err::DIV_BY_ZERO,
                "arithmetic error: division by zero",
            ),
            (
                op::DIV,
                -0.0,
                err::DIV_BY_ZERO,
                "arithmetic error: division by zero",
            ),
            (
                op::FLOORDIV,
                0.0,
                err::DIV_BY_ZERO,
                "arithmetic error: division by zero",
            ),
            (
                op::MOD,
                -0.0,
                err::MOD_BY_ZERO,
                "arithmetic error: modulo by zero",
            ),
        ] {
            let (status, _, found) = dy_binop(ctx, code, &seven, &a_float(divisor));
            assert_eq!(status, expected);
            assert_eq!(found, text);
        }
    }

    /// Two `bool` (6.3, the third row): `==`, `!=`, `&`, `|` and `^` answer a
    /// `bool`; every other operator takes the operands as the `int`s 0 and 1.
    #[test]
    fn dy_binop_bool() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let (yes, no) = (boxed(kind::BOOL, 0, 1), boxed(kind::BOOL, 0, 0));
        for (code, l, r, expected) in [
            (op::EQ, &yes, &yes, true),
            (op::NE, &yes, &no, true),
            (op::BITAND, &yes, &no, false),
            (op::BITOR, &yes, &no, true),
            (op::BITXOR, &yes, &yes, false),
        ] {
            let (status, out, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
        for (code, l, r, expected) in [
            (op::ADD, &yes, &yes, 2),
            (op::MUL, &yes, &no, 0),
            (op::SUB, &no, &yes, -1),
        ] {
            let (status, out, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(
                (out.kind(), out.payload as i64),
                (kind::INT, expected),
                "{code}"
            );
        }
        // A comparison of two `bool`s that is not `==` or `!=` compares the
        // `int`s: `false < true`.
        let (status, out, text) = dy_binop(ctx, op::LT, &no, &yes);
        assert_eq!(status, err::OK, "{text}");
        assert_eq!((out.kind(), out.payload), (kind::BOOL, 1));
    }

    /// Two strings, and a string beside an `int` (6.3): the six comparisons
    /// by the bytes, and the code 8 with the text of the table of R10 for
    /// any operator but `+` and `*`. The concatenation of two strings through
    /// R18 and the repetition through R55 (B-74) need the managed heap: the
    /// scenario `dy_binop_concatenates_repeats_and_releases` of the heap.
    #[test]
    fn dy_binop_strings() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let abc = b"abc";
        let ab = b"ab";
        let string = boxed(kind::STR_STATIC, 3, abc.as_ptr() as u64);
        let shorter = boxed(kind::STR_STATIC, 2, ab.as_ptr() as u64);
        let three = boxed(kind::INT, 0, 3);
        for (code, l, r, expected) in [
            (op::EQ, &string, &string, true),
            (op::NE, &string, &shorter, true),
            (op::LT, &shorter, &string, true),
            (op::LE, &shorter, &string, true),
            (op::GT, &string, &shorter, true),
            (op::GE, &string, &shorter, true),
        ] {
            let (status, out, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
        for (code, l, r, expected, text) in [
            (
                op::SUB,
                &string,
                &string,
                err::TYPE,
                "type error: unsupported operator on str: Sub",
            ),
            (
                op::ADD,
                &string,
                &three,
                err::TYPE,
                "type error: unsupported operator on str and int: Add",
            ),
            (
                op::ADD,
                &three,
                &string,
                err::TYPE,
                "type error: unsupported operator on int and str: Add",
            ),
        ] {
            let (status, _, found) = dy_binop(ctx, code, l, r);
            assert_eq!(status, expected, "{text}");
            assert_eq!(found, text);
        }
    }

    /// `in` and `not in` (6.3): a string in a string answers the membership
    /// of R36; a string on the right wants one on the left, and another right
    /// operand is named by its kind, with the texts of the table of R10.
    #[test]
    fn dy_binop_membership() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let abc = b"abc";
        let text = boxed(kind::STR_STATIC, 3, abc.as_ptr() as u64);
        let b = b"b";
        let part = boxed(kind::STR_STATIC, 1, b.as_ptr() as u64);
        let z = b"z";
        let absent = boxed(kind::STR_STATIC, 1, z.as_ptr() as u64);
        let int = boxed(kind::INT, 0, 1);
        let none = boxed(kind::NONE, 0, 0);
        for (code, l, expected) in [
            (op::IN, &part, true),
            (op::NOT_IN, &part, false),
            (op::IN, &absent, false),
            (op::NOT_IN, &absent, true),
        ] {
            let (status, out, found) = dy_binop(ctx, code, l, &text);
            assert_eq!(status, err::OK, "{found}");
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
        for (code, l, r, detail) in [
            (op::IN, &int, &text, "'in <str>' requires str operand"),
            (op::NOT_IN, &none, &text, "'in <str>' requires str operand"),
            (op::IN, &part, &int, "cannot use 'in' on int"),
            (op::NOT_IN, &int, &none, "cannot use 'in' on NoneType"),
        ] {
            let (status, _, found) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::TYPE, "{detail}");
            assert_eq!(found, format!("type error: {detail}"));
        }
    }

    /// `is` and `is not` (6.3; X17): true for two nulls, for two `int`,
    /// `bool` or `str` values of equal value and for two function boxes of
    /// the same payload; false for every other pair, for two equal floats
    /// and for a native function compared with itself.
    #[test]
    fn dy_binop_identity() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let abc = b"a";
        let one = boxed(kind::INT, 0, 1);
        let two = boxed(kind::INT, 0, 2);
        let none = boxed(kind::NONE, 0, 0);
        let yes = boxed(kind::BOOL, 0, 1);
        let string = boxed(kind::STR_STATIC, 1, abc.as_ptr() as u64);
        let function = boxed(kind::FUNCTION, 0, 0x1000);
        let other_function = boxed(kind::FUNCTION, 0, 0x2000);
        let native = boxed(kind::NATIVE_FUNCTION, 0, 0x3000);
        for (l, r, expected) in [
            (&none, &none, true),
            (&one, &one, true),
            (&one, &two, false),
            (&yes, &yes, true),
            (&string, &string, true),
            (&function, &function, true),
            (&function, &other_function, false),
            (&a_float(1.0), &a_float(1.0), false),
            (&native, &native, false),
            (&one, &a_float(1.0), false),
            (&none, &one, false),
        ] {
            let (status, out, text) = dy_binop(ctx, op::IS, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(
                (out.kind(), out.payload),
                (kind::BOOL, u64::from(expected)),
                "{l:?} is {r:?}"
            );
            let (status, out, text) = dy_binop(ctx, op::IS_NOT, l, r);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(out.payload, u64::from(!expected), "{l:?} is not {r:?}");
        }
    }

    /// Every other pair of the kinds of the table (6.3, the last row): the
    /// code 8 with the detail of the table of R10, the kinds named as the
    /// `type_name` of the interpreter spelled them.
    #[test]
    fn dy_binop_other_pairs() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let none = boxed(kind::NONE, 0, 0);
        let yes = boxed(kind::BOOL, 0, 1);
        let function = boxed(kind::FUNCTION, 0, 0);
        for (code, l, r, detail) in [
            (
                op::ADD,
                &int,
                &none,
                "unsupported operand types for Add: int and NoneType",
            ),
            (
                op::EQ,
                &int,
                &yes,
                "unsupported operand types for Eq: int and bool",
            ),
            (
                op::EQ,
                &none,
                &none,
                "unsupported operand types for Eq: NoneType and NoneType",
            ),
            (
                op::ADD,
                &function,
                &int,
                "unsupported operand types for Add: function and int",
            ),
            (
                op::MUL,
                &int,
                &function,
                "unsupported operand types for Mul: int and function",
            ),
        ] {
            let (status, _, text) = dy_binop(ctx, code, l, r);
            assert_eq!(status, err::TYPE, "{detail}");
            assert_eq!(text, format!("type error: {detail}"));
        }
    }

    /// The refusal by kind and the refusals of the call: a null `out`, a
    /// missing operand, the all-zero box, a kind no value carries and a code
    /// outside 1 to 22 are the error 7, and nothing is written.
    #[test]
    fn dy_binop_refuses_the_call() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let invalid = boxed(kind::INVALID, 0, 0);
        let mut out = boxed(kind::INVALID, 0, 0xdead);
        // SAFETY: `ctx` is live and owned by the test; the boxes are local.
        unsafe {
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, &int, &int, std::ptr::null_mut()),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_binop received a null out pointer"
            );
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, std::ptr::null(), &int, &mut out),
                err::INTERNAL
            );
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, &int, std::ptr::null(), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, &invalid, &int, &mut out),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_binop received an operand of kind 0"
            );
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, &int, &boxed(13, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                azro_dy_binop(ctx, op::ADD, &int, &boxed(kind::REF, 0, 0), &mut out),
                err::INTERNAL
            );
            for code in [0, 23, 24, 25, 26, -1] {
                assert_eq!(
                    azro_dy_binop(ctx, code, &int, &int, &mut out),
                    err::INTERNAL,
                    "{code}"
                );
            }
        }
        assert_eq!(out.payload, 0xdead, "nothing is written on an error");
    }

    /// R11 on a box: the status, the box written to `out` and the text of the
    /// thread; `out` is read only on `AZ_OK`.
    fn dy_unop(ctx: &mut AzroThread, op: i32, v: &AzroValue) -> (i32, AzroValue, String) {
        let mut out = boxed(kind::INVALID, 0, 0);
        // SAFETY: `ctx` is live and owned by the test; the box is local and
        // `out` is a 16-byte slot of the test.
        let status = unsafe { azro_dy_unop(ctx, op, v, &mut out) };
        let text = ctx.text.clone();
        (status, out, text)
    }

    /// R15 on a box: the status and the byte written to `out`, read only on
    /// `AZ_OK`; the text of the thread otherwise.
    fn dy_truthy(ctx: &mut AzroThread, v: &AzroValue) -> (i32, u8, String) {
        let mut out = 0x5a;
        // SAFETY: `ctx` is live and owned by the test; the box is local and
        // `out` is a byte of the test.
        let status = unsafe { azro_dy_truthy(ctx, v, &mut out) };
        (status, out, ctx.text.clone())
    }

    /// A static string box over `text`, as generated code builds one (3.3):
    /// the byte length above the kind byte, the address in the payload.
    fn a_static_string(text: &str) -> AzroValue {
        boxed(kind::STR_STATIC, text.len() as u64, text.as_ptr() as u64)
    }

    /// A built string box (AZVK_STR) of `len` bytes: its length above the
    /// kind byte, as R18 writes it; a truthiness reads the box alone (3.3),
    /// never the heap, so the payload names no slot here.
    fn a_built_string(len: u64) -> AzroValue {
        boxed(kind::STR, len, 0)
    }

    /// R11 under `AZOP_NEG` (6.3): the `int` `-v`, wrapping, so that the
    /// smallest `i64` stays the smallest; the `float` `-v`; `-1` or `0` for a
    /// `bool`. Any other kind is the code 8 with the text of the retired
    /// interpreter, `bad operand for unary Neg: <type>`.
    #[test]
    fn dy_unop_neg() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        for (value, expected) in [
            (boxed(kind::INT, 0, 7), -7),
            (boxed(kind::INT, 0, (-7i64) as u64), 7),
            (boxed(kind::INT, 0, 0), 0),
            (boxed(kind::INT, 0, i64::MIN as u64), i64::MIN),
        ] {
            let (status, out, text) = dy_unop(ctx, op::NEG, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload as i64), (kind::INT, expected));
        }
        for (value, expected) in [
            (a_float(2.5), -2.5),
            (a_float(-0.0), 0.0),
            (a_float(f64::INFINITY), f64::NEG_INFINITY),
        ] {
            let (status, out, text) = dy_unop(ctx, op::NEG, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!(out.kind(), kind::FLOAT);
            assert_eq!(f64::from_bits(out.payload), expected);
        }
        // A `bool` is the `int` `-1` or `0`.
        for (value, expected) in [(boxed(kind::BOOL, 0, 1), -1), (boxed(kind::BOOL, 0, 0), 0)] {
            let (status, out, text) = dy_unop(ctx, op::NEG, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload as i64), (kind::INT, expected));
        }
        // The kinds the operator refuses name their type.
        for (value, name) in [
            (a_static_string("a"), "str"),
            (a_built_string(1), "str"),
            (boxed(kind::NONE, 0, 0), "NoneType"),
            (boxed(kind::LIST, 0, 0), "list"),
            (boxed(kind::FUNCTION, 0, 0), "function"),
        ] {
            let (status, out, text) = dy_unop(ctx, op::NEG, &value);
            assert_eq!(status, err::TYPE, "{name}");
            assert_eq!(
                text,
                format!("type error: bad operand for unary Neg: {name}")
            );
            assert_eq!(out.kind(), kind::INVALID, "nothing is written on an error");
        }
    }

    /// R11 under `AZOP_BITNOT` (6.3): `!v` for an `int`; `!0` or `!1` for a
    /// `bool`, an `int` (OBSERVED X12: `~true` is `-2`). A `float`, a string,
    /// the null value, a list and a function are the code 8 with
    /// `bad operand for unary BitNot: <type>`.
    #[test]
    fn dy_unop_bitnot() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        for (value, expected) in [
            (boxed(kind::INT, 0, 0), -1),
            (boxed(kind::INT, 0, 5), -6),
            (boxed(kind::INT, 0, (-1i64) as u64), 0),
            (boxed(kind::INT, 0, i64::MAX as u64), i64::MIN),
        ] {
            let (status, out, text) = dy_unop(ctx, op::BITNOT, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload as i64), (kind::INT, expected));
        }
        for (value, expected) in [(boxed(kind::BOOL, 0, 1), -2), (boxed(kind::BOOL, 0, 0), -1)] {
            let (status, out, text) = dy_unop(ctx, op::BITNOT, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload as i64), (kind::INT, expected));
        }
        for (value, name) in [
            (a_float(1.0), "float"),
            (a_static_string("a"), "str"),
            (boxed(kind::NONE, 0, 0), "NoneType"),
            (boxed(kind::LIST, 0, 0), "list"),
            (boxed(kind::NATIVE_FUNCTION, 0, 0), "builtin_function"),
        ] {
            let (status, out, text) = dy_unop(ctx, op::BITNOT, &value);
            assert_eq!(status, err::TYPE, "{name}");
            assert_eq!(
                text,
                format!("type error: bad operand for unary BitNot: {name}")
            );
            assert_eq!(out.kind(), kind::INVALID, "nothing is written on an error");
        }
    }

    /// R11 under `AZOP_NOT` (6.3): the negation of the answer of R15, for any
    /// kind of value; the result is a `bool` box. The service raises nothing
    /// for a kind a value carries.
    #[test]
    fn dy_unop_not() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        for (value, expected) in [
            (boxed(kind::INT, 0, 0), true),
            (boxed(kind::INT, 0, 3), false),
            (boxed(kind::INT, 0, (-3i64) as u64), false),
            (boxed(kind::BOOL, 0, 1), false),
            (boxed(kind::BOOL, 0, 0), true),
            (a_float(0.0), true),
            (a_float(1.5), false),
            (a_static_string(""), true),
            (a_static_string("a"), false),
            (a_built_string(0), true),
            (a_built_string(3), false),
            (boxed(kind::NONE, 0, 0), true),
            (boxed(kind::FUNCTION, 0, 0), false),
            (boxed(kind::CLASS, 0, 0), false),
        ] {
            let (status, out, text) = dy_unop(ctx, op::NOT, &value);
            assert_eq!(status, err::OK, "{text}");
            assert_eq!((out.kind(), out.payload), (kind::BOOL, u64::from(expected)));
        }
    }

    /// The refusals of the call of R11: a null `out`, a missing operand, the
    /// all-zero box, a kind no value carries and a code outside 23 to 25 are
    /// the error 7, and nothing is written.
    #[test]
    fn dy_unop_refuses_the_call() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let mut out = boxed(kind::INVALID, 0, 0xdead);
        // SAFETY: `ctx` is live and owned by the test; the boxes are local.
        unsafe {
            assert_eq!(
                azro_dy_unop(ctx, op::NEG, &int, std::ptr::null_mut()),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_unop received a null out pointer"
            );
            assert_eq!(
                azro_dy_unop(ctx, op::NEG, std::ptr::null(), &mut out),
                err::INTERNAL
            );
            assert_eq!(ctx.text, "internal error: azro_dy_unop received no operand");
            assert_eq!(
                azro_dy_unop(ctx, op::NEG, &boxed(kind::INVALID, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_unop received an operand of kind 0"
            );
            assert_eq!(
                azro_dy_unop(ctx, op::NEG, &boxed(13, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                azro_dy_unop(ctx, op::NEG, &boxed(kind::REF, 0, 0), &mut out),
                err::INTERNAL
            );
            for code in [0, 1, 22, 26, -1] {
                assert_eq!(
                    azro_dy_unop(ctx, code, &int, &mut out),
                    err::INTERNAL,
                    "{code}"
                );
                assert_eq!(
                    ctx.text,
                    format!("internal error: azro_dy_unop received the operator code {code}")
                );
            }
        }
        assert_eq!(out.payload, 0xdead, "nothing is written on an error");
    }

    /// R15 answers the truthiness of the retired interpreter for every kind a
    /// value carries (6.3; BOOL-1): a `bool` is itself; an `int` is truthy
    /// when not 0; a `float` when not 0.0, so NaN is truthy; a string, static
    /// or built, when not empty; the null value never; a function, a native
    /// function, a class and an instance always. The answer is 1 or 0.
    #[test]
    fn dy_truthy_per_kind() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        for (value, expected) in [
            (boxed(kind::BOOL, 0, 1), 1),
            (boxed(kind::BOOL, 0, 0), 0),
            (boxed(kind::INT, 0, 1), 1),
            (boxed(kind::INT, 0, 0), 0),
            (boxed(kind::INT, 0, (-1i64) as u64), 1),
            (a_float(1.5), 1),
            (a_float(-2.0), 1),
            (a_float(0.0), 0),
            (a_float(-0.0), 0),
            (a_float(f64::NAN), 1),
            (a_static_string("a"), 1),
            (a_static_string(""), 0),
            (a_built_string(3), 1),
            (a_built_string(0), 0),
            (boxed(kind::NONE, 0, 0), 0),
            (boxed(kind::FUNCTION, 0, 0), 1),
            (boxed(kind::NATIVE_FUNCTION, 0, 0), 1),
            (boxed(kind::CLASS, 0, 0), 1),
            (boxed(kind::INSTANCE, 0, 0), 1),
        ] {
            let (status, byte, text) = dy_truthy(ctx, &value);
            assert_eq!(status, err::OK, "kind {}: {text}", value.kind());
            assert_eq!(byte, expected, "kind {}", value.kind());
        }
        assert_eq!(
            ctx.pending_error,
            err::OK,
            "R15 raises nothing for a kind a value carries"
        );
    }

    /// The refusals of the call of R15: a null `out`, a missing box, the
    /// all-zero box, a kind no value carries and a kind of the heap are the
    /// error 7, and nothing is written.
    #[test]
    fn dy_truthy_refuses_the_call() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let mut out = 0x5a;
        // SAFETY: `ctx` is live and owned by the test; the boxes are local.
        unsafe {
            assert_eq!(
                azro_dy_truthy(ctx, &int, std::ptr::null_mut()),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_truthy received a null out pointer"
            );
            assert_eq!(
                azro_dy_truthy(ctx, std::ptr::null(), &mut out),
                err::INTERNAL
            );
            assert_eq!(ctx.text, "internal error: azro_dy_truthy received no box");
            assert_eq!(
                azro_dy_truthy(ctx, &boxed(kind::INVALID, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_truthy received an invalid box of kind 0"
            );
            assert_eq!(
                azro_dy_truthy(ctx, &boxed(13, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                ctx.text,
                "internal error: azro_dy_truthy received a box of kind 13"
            );
            assert_eq!(
                azro_dy_truthy(ctx, &boxed(kind::REF, 0, 0), &mut out),
                err::INTERNAL
            );
            assert_eq!(
                azro_dy_truthy(ctx, &boxed(kind::LIST_STORAGE, 0, 0), &mut out),
                err::INTERNAL
            );
        }
        assert_eq!(out, 0x5a, "nothing is written on an error");
    }

    /// R8 prints the line of an error of run time as the retired interpreter
    /// did (the decision (266) of the Director): `error: `, the kind of the
    /// error, `: `, the text, the newline; then the status 1. The error is
    /// the one R16 records for a `float` index, so the line is compared from
    /// its producer to stderr: `error: type error: expected int, got float`.
    /// The service ends the process, so the scenario runs in a child started
    /// on this test.
    #[test]
    fn a_failure_prints_its_line_as_the_retired_interpreter_did() {
        const SCENARIO: &str = "AZRO_RT_FAIL_SCENARIO";
        const NAME: &str = "a_failure_prints_its_line_as_the_retired_interpreter_did";
        if std::env::var(SCENARIO).ok().as_deref() == Some(NAME) {
            let mut ctx = thread();
            let float = boxed(kind::FLOAT, 0, 1.0f64.to_bits());
            // SAFETY: `ctx` is live and owned by this scenario; the box is
            // local; R8 ends the process before it returns.
            unsafe {
                azro_err_type_check(ctx.as_mut(), &float, abi_kinds(&[kind::INT]));
                azro_rt_fail(ctx.as_mut());
            }
            panic!("R8 returned");
        }
        let output = std::process::Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                &format!("tests::{NAME}"),
                "--nocapture",
                "--test-threads=1",
            ])
            .env(SCENARIO, NAME)
            .output()
            .expect("the child process starts");
        let stderr = String::from_utf8_lossy(&output.stderr).replace('\r', "");
        assert_eq!(output.status.code(), Some(1), "stderr: {stderr}");
        assert_eq!(stderr, "error: type error: expected int, got float\n");
    }

    /// The list services refuse, before any allocation, a box of another
    /// kind of a value with the type error `expected list, got <type>` (the
    /// mirror of the condition F2 of the review VERIFY-53; before, the code
    /// 7), and the all-zero box and a handle that names no live slot with the
    /// code 7; nothing is written to the slot of a result. The thread
    /// needs no heap for these refusals: the handle is read in the root
    /// structure alone. The index of an element follows the retired
    /// interpreter: a negative index counts from the end.
    #[test]
    fn list_services_refuse_a_box_that_is_no_live_list() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let int = boxed(kind::INT, 0, 1);
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        let mut length = 5u64;
        // SAFETY: `ctx` is live and owned by this test; the boxes are local.
        // A box of kind `AZVK_LIST` whose handle names no live slot is refused
        // by the heap: the error 7 on a target with a heap, the error 14 on a
        // target without one, where the heap fails closed.
        let stale = if heap::HEAP_SUPPORTED {
            err::INTERNAL
        } else {
            err::UNSUPPORTED
        };
        unsafe {
            for (other, expected) in [
                (boxed(kind::INVALID, 0, 0), err::INTERNAL),
                (int, err::TYPE),
                (boxed(kind::STR, 3, 8), err::TYPE),
                (boxed(kind::DICT, 0, 8), err::TYPE),
                (boxed(kind::LIST, 0, heap::NO_HANDLE), stale),
                (boxed(kind::LIST, 0, 8), stale),
            ] {
                assert_eq!(
                    azro_list_len(ctx, &other, &mut length),
                    expected,
                    "the box of kind {}",
                    other.kind()
                );
                assert_eq!(length, 5, "written only on AZ_OK");
                assert_eq!(azro_list_get(ctx, &other, 0, &mut out), expected);
                assert_eq!(azro_list_set(ctx, &other, 0, &int), expected);
                assert_eq!(azro_list_append(ctx, &other, &int), expected);
                assert_eq!(ctx.pending_error, expected);
                if expected == err::TYPE {
                    assert_eq!(
                        ctx.text,
                        format!("type error: expected list, got {}", kind_name(other.kind())),
                        "the box of kind {}",
                        other.kind()
                    );
                }
            }
            assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        }
        assert_eq!(element_index(0, 3), Some(0));
        assert_eq!(element_index(-1, 3), Some(2));
        assert_eq!(element_index(-3, 3), Some(0));
        assert_eq!(element_index(-4, 3), None);
        assert_eq!(element_index(3, 3), None);
        assert_eq!(element_index(0, 0), None);
        assert_eq!(element_index(i64::MIN, 3), None);
    }

    /// The representation of a string inside a list: single quotes, the
    /// escapes of the retired interpreter, and a non-ASCII character as it
    /// is.
    #[test]
    fn a_string_inside_a_list_is_written_with_single_quotes_and_escapes() {
        let mut out = Vec::new();
        write_repr_string(b"plain", &mut out);
        assert_eq!(out, b"'plain'");
        out.clear();
        write_repr_string(b"a'b\\c\n\r\t\0\x1b", &mut out);
        assert_eq!(out, b"'a\\'b\\\\c\\n\\r\\t\\0\\u{1b}'");
        out.clear();
        write_repr_string("h\u{e9}llo".as_bytes(), &mut out);
        assert_eq!(out, "'h\u{e9}llo'".as_bytes());
        out.clear();
        write_repr_string(b"", &mut out);
        assert_eq!(out, b"''");
    }

    /// AZ-0159: R35 refuses a tuple operand before any walk with the text of
    /// the retired interpreter, naming the operator and the kinds of the two
    /// operands (the decision (439)); R26 and R27 stay strict on a tuple box
    /// (`expected list, got tuple`); nothing is written to a slot of a result.
    /// These refusals need no heap.
    #[test]
    fn the_equality_refuses_a_tuple_and_the_store_services_stay_strict() {
        let mut ctx = thread();
        let ctx = &mut *ctx;
        let tuple = boxed(kind::TUPLE, 0, 8);
        let list = boxed(kind::LIST, 0, 8);
        let int = boxed(kind::INT, 0, 1);
        let mut byte = 5u8;
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        let stale = if heap::HEAP_SUPPORTED {
            err::INTERNAL
        } else {
            err::UNSUPPORTED
        };
        // SAFETY: `ctx` is live and owned by this test; the boxes are local.
        unsafe {
            assert_eq!(
                azro_value_eq(&mut *ctx, &tuple, &tuple, &mut byte),
                err::TYPE
            );
            assert_eq!(
                ctx.text,
                "type error: unsupported operand types for Eq: tuple and tuple"
            );
            assert_eq!(byte, 5, "written only on AZ_OK");
            assert_eq!(
                azro_value_eq(&mut *ctx, &list, &tuple, &mut byte),
                err::TYPE
            );
            assert_eq!(
                ctx.text,
                "type error: unsupported operand types for Eq: list and tuple"
            );
            assert_eq!(azro_value_eq(&mut *ctx, &tuple, &int, &mut byte), err::TYPE);
            assert_eq!(
                ctx.text,
                "type error: unsupported operand types for Eq: tuple and int"
            );
            assert_eq!(azro_list_set(&mut *ctx, &tuple, 0, &int), err::TYPE);
            assert_eq!(ctx.text, "type error: expected list, got tuple");
            assert_eq!(azro_list_append(&mut *ctx, &tuple, &int), err::TYPE);
            assert_eq!(ctx.text, "type error: expected list, got tuple");
            // R24, R25 and R33 admit the tuple box: the stale handle is
            // refused by the heap alone.
            assert_eq!(azro_list_get(&mut *ctx, &tuple, 0, &mut out), stale);
            assert_eq!((out.meta, out.payload), (7, 9));
        }
        assert_eq!(kind_name(kind::TUPLE), "tuple");
    }
}
