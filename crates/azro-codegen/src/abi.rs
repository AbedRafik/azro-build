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

pub use azro_ir::strings::StringPlan;
use azro_ir::{ErrorCode, Kind};

/// The one export of the object of the entry unit of a program (4.2, 6.5).
/// The object of a unit that is not the entry does not define it: that unit
/// exports its module body under [`mangle_function`]`(unit, "module")`
/// (R-V5 of the multi-file build).
pub const PROGRAM_ENTRY: &str = "azro_program_main";
/// The version marker of Section 7: the runtime defines it and every lowered
/// module references it ([`ABI_VERSION_1`]), so a generated object does not
/// link against a runtime of another major version.
pub const ABI_VERSION_SYMBOL: &str = "azro_abi_version_1";
/// `(major << 16) | minor`, the value of `azro_abi_version_1` (7): 1.11 since
/// the retirement of the write of bytes R4 and of the exit with a status R9,
/// no construct having reached either; 1.10 since the collection count R66
/// (AZ-0372); 1.9 since
/// the dynamic unary operation R11 and the truthiness of a box R15 (AZ-0360),
/// 1.8 for the dynamic binary operation R12 (AZ-0354), 1.7 for the type error of two
/// operand boxes R10 (AZ-0343), after 1.6 for the string
/// of a code point and the hexadecimal of an int R64 and R65 (AZ-0342), 1.5
/// for the code point of a string R63 (AZ-0325), 1.4 for the methods of a
/// string R60 to R62 (AZ-0171; the decision (542)), 1.3 for the services of a
/// string R52 to R55 (AZ-0164; the decisions (495) and (521)), 1.2 for R56 to
/// R59 (AZ-0165) and 1.1 for the services R46 to R50 and the code 19 of the
/// class (AZ-0158): each addition takes a minor version, and so does a
/// retirement. The number of collections R66 takes the minor version 10; the
/// lowering does not call it.
pub const ABI_VERSION_1: i32 = 65547;

/// R3, `print` of one value; also the print of a managed string, whose box
/// of kind `AZVK_STR` the service reads through its handle (rule M7).
pub const R3_PRINT_VALUE: &str = "azro_io_print_value";
/// R5, integer floor division.
pub const R5_FLOOR_DIV_I64: &str = "azro_num_floor_div_i64";
/// R6, integer remainder.
pub const R6_REM_I64: &str = "azro_num_rem_i64";
/// R7, raise an error the lowering detects itself.
pub const R7_RAISE: &str = "azro_err_raise";
/// R10, the type error of an operation on two operand boxes (6.3):
/// `azro_status_t azro_err_type(azro_thread_t* ctx, int32_t op, const
/// azro_value_t* l, const azro_value_t* r)`. The compiler proved the
/// operator `op` invalid for the kinds of `l` and `r`; generated code has
/// evaluated both operands and calls R10, which stores the code 8 with the
/// detail the retired interpreter composed and returns the code: it never
/// returns `AZ_OK`. For a unary operator `r` is null. The dynamic
/// concatenation (AZ-0343) calls it on the arm of its kind test that is not
/// a string.
pub const R10_ERR_TYPE: &str = "azro_err_type";
/// The LLVM declaration of R10, as the lowering emits it (6.2).
pub const R10_DECLARE: &str = "declare i32 @azro_err_type(ptr, i32, ptr, ptr)";
/// R12, the dynamic binary operation (6.3; AZ-0354): `azro_status_t
/// azro_dy_binop(azro_thread_t* ctx, int32_t op, const azro_value_t* l,
/// const azro_value_t* r, azro_value_t* out)`. The `apply_binop` of the
/// retired interpreter on two boxes: the translation emits a `dyn.binop` of
/// an arithmetic code, or of `in` / `not in` on an operand it does not prove,
/// with no kind test, and this service decides at run time.
pub const R12_DY_BINOP: &str = "azro_dy_binop";
/// The LLVM declaration of R12, as the lowering emits it (6.2).
pub const R12_DECLARE: &str = "declare i32 @azro_dy_binop(ptr, i32, ptr, ptr, ptr)";
/// R11, the dynamic unary operation (6.3; AZ-0360): `azro_status_t
/// azro_dy_unop(azro_thread_t* ctx, int32_t op, const azro_value_t* v,
/// azro_value_t* out)`. The `apply_unaryop` of the retired interpreter on a
/// box: the translation emits a `dyn.unop` of `-`, `not` or `~` on an operand
/// it does not prove, with no kind test, and this service decides at run
/// time. The result is an `int`, a `float` or a `bool`, never a handle.
pub const R11_DY_UNOP: &str = "azro_dy_unop";
/// The LLVM declaration of R11, as the lowering emits it (6.2).
pub const R11_DECLARE: &str = "declare i32 @azro_dy_unop(ptr, i32, ptr, ptr)";
/// R15, the truthiness of a box (6.3; AZ-0360): `azro_status_t
/// azro_dy_truthy(azro_thread_t* ctx, const azro_value_t* v, uint8_t* out)`.
/// The `truthy` of the retired interpreter by the kind of the box: the
/// translation emits a `dyn.truthy` for a condition on a value it does not
/// prove, and this service decides at run time; 1 or 0 goes to `out`.
pub const R15_DY_TRUTHY: &str = "azro_dy_truthy";
/// The LLVM declaration of R15, as the lowering emits it (6.2).
pub const R15_DECLARE: &str = "declare i32 @azro_dy_truthy(ptr, ptr, ptr)";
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
/// R42, the take of a pending error (AZ-0157): `azro_status_t
/// azro_err_take(azro_thread_t* ctx, azro_value_t* out)`. The box `AZVK_STR`
/// of the text of the error is written to `out` on `AZ_OK` and the slot is
/// cleared; with nothing pending the service raises `AZ_ERR_INTERNAL`.
pub const R42_ERR_TAKE: &str = "azro_err_take";
pub const R42_DECLARE: &str = "declare i32 @azro_err_take(ptr, ptr)";
/// R51, the text of a value (AZ-0161): `azro_status_t azro_value_text(azro_thread_t*
/// ctx, const azro_value_t* v, azro_value_t* out)`. The box `AZVK_STR` of a
/// new managed string holding the text of `*v` as the print spells it is
/// written to `out` on `AZ_OK`; the handle is the caller's, released through
/// R19 on every exit. It may collect; it raises the error 7 for a box it
/// cannot spell, the error 13 over the limit of a string, the error 15 on an
/// exhausted heap and the error 14 on a target without a managed heap.
pub const R51_VALUE_TEXT: &str = "azro_value_text";
pub const R51_DECLARE: &str = "declare i32 @azro_value_text(ptr, ptr, ptr)";
/// R52 to R55, the services of a string (AZ-0164; the decisions (489) and
/// (490)): the index, the slice, the length and the repetition, in Unicode
/// scalar values. Each operand is a string box, static or managed; a result
/// is a new managed string box rooted in a handle of the calling frame; R54
/// writes the int box of the count of scalar values.
pub const R52_STR_GET: &str = "azro_str_get";
pub const R52_DECLARE: &str = "declare i32 @azro_str_get(ptr, ptr, i64, ptr)";
pub const R53_STR_SLICE: &str = "azro_str_slice";
pub const R53_DECLARE: &str = "declare i32 @azro_str_slice(ptr, ptr, i64, i64, i64, ptr)";
pub const R54_STR_LEN: &str = "azro_str_len";
pub const R54_DECLARE: &str = "declare i32 @azro_str_len(ptr, ptr, ptr)";
pub const R55_STR_REPEAT: &str = "azro_str_repeat";
pub const R55_DECLARE: &str = "declare i32 @azro_str_repeat(ptr, ptr, i64, ptr)";
/// R60 to R62, the methods of a string value (AZ-0171; the decision (542)):
/// `upper`, `split` on a non-empty separator and `find`, the rules of the
/// retired interpreter. Each operand is a string box, static or managed;
/// `upper` answers a new managed string box rooted in a handle of the calling
/// frame, `split` a new list box of managed string boxes rooted in a handle,
/// and `find` writes the `int64_t` of the index in scalar values or -1.
pub const R60_STR_UPPER: &str = "azro_str_upper";
pub const R60_DECLARE: &str = "declare i32 @azro_str_upper(ptr, ptr, ptr)";
pub const R61_STR_SPLIT: &str = "azro_str_split";
pub const R61_DECLARE: &str = "declare i32 @azro_str_split(ptr, ptr, ptr, ptr)";
pub const R62_STR_FIND: &str = "azro_str_find";
pub const R62_DECLARE: &str = "declare i32 @azro_str_find(ptr, ptr, ptr, ptr)";
/// R63, the code point of the first scalar value (AZ-0325): `azro_status_t
/// azro_str_ord(azro_thread_t* ctx, const azro_value_t* s, int64_t* out)`.
/// The string box `s` is static or managed; `*out` receives the `int64_t` of
/// the code point of its first scalar value. An empty string is the error 17
/// (`index out of range: 0, length 0`); a box of another kind is the error 8
/// (`expected str, got <type>`). It allocates nothing and never collects.
pub const R63_STR_ORD: &str = "azro_str_ord";
pub const R63_DECLARE: &str = "declare i32 @azro_str_ord(ptr, ptr, ptr)";
/// R64, the string of a code point (AZ-0342): `azro_status_t azro_int_chr(azro_thread_t*
/// ctx, const azro_value_t* n, azro_value_t* out)`. The box `AZVK_STR` of a new managed
/// string holding the UTF-8 encoding of the code point of the `int` box `n`, rooted in a
/// handle of the calling frame; a box of another kind is the error 8 (`expected int, got
/// <type>`) and a code point outside `0..=0x10FFFF` or a surrogate the error 9 (`chr() arg
/// out of range: <n>`).
pub const R64_INT_CHR: &str = "azro_int_chr";
pub const R64_DECLARE: &str = "declare i32 @azro_int_chr(ptr, ptr, ptr)";
/// R65, the hexadecimal of an int (AZ-0342): `azro_status_t azro_int_hex(azro_thread_t*
/// ctx, const azro_value_t* n, azro_value_t* out)`. The box `AZVK_STR` of a new managed
/// string holding `0x` and the lowercase hexadecimal of the magnitude of the `int` box `n`,
/// a leading `-` for a negative value; a box of another kind is the error 8.
pub const R65_INT_HEX: &str = "azro_int_hex";
pub const R65_DECLARE: &str = "declare i32 @azro_int_hex(ptr, ptr, ptr)";
/// R56, the keys of a dict (AZ-0165): `azro_status_t azro_dict_keys(azro_thread_t*
/// ctx, const azro_value_t* dict, azro_value_t* out)`. A new list of the keys
/// of the dict box, a snapshot, rooted in a new handle; the error 8 for a box
/// of another kind, the errors 13 and 15 of the heap, the 7 for a box it
/// cannot read and the 14 on a target without a managed heap.
pub const R56_DICT_KEYS: &str = "azro_dict_keys";
/// The LLVM declaration of R56, as the lowering emits it (6.2).
pub const R56_DECLARE: &str = "declare i32 @azro_dict_keys(ptr, ptr, ptr)";
/// R57, the name of a kind (AZ-0165): `azro_status_t azro_type_name(azro_thread_t*
/// ctx, const azro_value_t* v, azro_value_t* out)`. The managed string of the
/// name of the kind of `*v`, as the retired interpreter spelled it; the errors
/// 15 and 14 of the heap.
pub const R57_TYPE_NAME: &str = "azro_type_name";
/// The LLVM declaration of R57, as the lowering emits it (6.2).
pub const R57_DECLARE: &str = "declare i32 @azro_type_name(ptr, ptr, ptr)";
/// R58, the conversion to an `int` (AZ-0165): `azro_status_t
/// azro_str_parse_int(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
/// A string by its parse, a `float` by its truncation; the error 8 with the
/// text of the retired interpreter otherwise. Allocates nothing.
pub const R58_STR_PARSE_INT: &str = "azro_str_parse_int";
/// The LLVM declaration of R58, as the lowering emits it (6.2).
pub const R58_DECLARE: &str = "declare i32 @azro_str_parse_int(ptr, ptr, ptr)";
/// R59, the conversion to a `float` (AZ-0165): `azro_status_t
/// azro_str_parse_float(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
/// A string by its parse, an `int` by its `float`; the error 8 with the text
/// of the retired interpreter otherwise. Allocates nothing.
pub const R59_STR_PARSE_FLOAT: &str = "azro_str_parse_float";
/// The LLVM declaration of R59, as the lowering emits it (6.2).
pub const R59_DECLARE: &str = "declare i32 @azro_str_parse_float(ptr, ptr, ptr)";
/// R43, the restore of an error (AZ-0157): `azro_status_t
/// azro_err_restore(azro_thread_t* ctx, int32_t code, const azro_value_t* text)`.
pub const R43_ERR_RESTORE: &str = "azro_err_restore";
pub const R43_DECLARE: &str = "declare i32 @azro_err_restore(ptr, i32, ptr)";
/// R44, the raise of a value (AZ-0157): `azro_status_t
/// azro_err_raise_value(azro_thread_t* ctx, const azro_value_t* v)`.
pub const R44_ERR_RAISE_VALUE: &str = "azro_err_raise_value";
pub const R44_DECLARE: &str = "declare i32 @azro_err_raise_value(ptr, ptr)";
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
/// R45, the creation of a tuple (AZ-0159):
/// `azro_status_t azro_tuple_new(azro_thread_t* ctx, uint64_t count, const
/// azro_value_t* elements, azro_value_t* out)`. The contract of R23 for a
/// tuple: the box `AZVK_TUPLE` is written to `out` on `AZ_OK`; the errors 13,
/// 15, 7 and 14 as R23 raises them.
pub const R45_TUPLE_NEW: &str = "azro_tuple_new";
/// The LLVM declaration of R45, as the lowering emits it (6.2).
pub const R45_DECLARE: &str = "declare i32 @azro_tuple_new(ptr, i64, ptr, ptr)";
/// R28, the creation of a dict (AZ-0099, slice 4d):
/// `azro_status_t azro_dict_new(azro_thread_t* ctx, uint64_t count, const
/// azro_value_t* keys, const azro_value_t* values, azro_value_t* out)`.
/// Builds a dict of the `count` pairs of key and value boxes on the managed
/// heap and writes the box `AZVK_DICT` to `out` on `AZ_OK`. It may collect;
/// it raises the error 8 for an unhashable key, the error 13 over 1,000,000
/// pairs, the error 15 on an exhausted heap, the error 7 for a box it cannot
/// store and the error 14 on a target without a managed heap.
pub const R28_DICT_NEW: &str = "azro_dict_new";
/// The LLVM declaration of R28, as the lowering emits it (6.2).
pub const R28_DECLARE: &str = "declare i32 @azro_dict_new(ptr, i64, ptr, ptr, ptr)";
/// R29, the length of a dict: `azro_status_t azro_dict_len(azro_thread_t*
/// ctx, const azro_value_t* dict, uint64_t* out)`. Allocates nothing and
/// never collects; the error 7 for a box that is no live dict.
pub const R29_DICT_LEN: &str = "azro_dict_len";
/// The LLVM declaration of R29, as the lowering emits it (6.2).
pub const R29_DECLARE: &str = "declare i32 @azro_dict_len(ptr, ptr, ptr)";
/// R30, the read by a key: `azro_status_t azro_dict_get(azro_thread_t* ctx,
/// const azro_value_t* dict, const azro_value_t* key, azro_value_t* out)`.
/// An absent key is the error 18 with the text of the retired interpreter
/// and an unhashable key the error 8. A value that carries a handle comes
/// back under a new handle of the calling frame, released through R19.
pub const R30_DICT_GET: &str = "azro_dict_get";
/// The LLVM declaration of R30, as the lowering emits it (6.2).
pub const R30_DECLARE: &str = "declare i32 @azro_dict_get(ptr, ptr, ptr, ptr)";
/// R31, the store by a key: `azro_status_t azro_dict_set(azro_thread_t*
/// ctx, const azro_value_t* dict, const azro_value_t* key, const
/// azro_value_t* value)`. It may allocate and collect when the dict grows;
/// the errors 13 and 15 leave the dict unchanged, an unhashable key is the
/// error 8.
pub const R31_DICT_SET: &str = "azro_dict_set";
/// The LLVM declaration of R31, as the lowering emits it (6.2).
pub const R31_DECLARE: &str = "declare i32 @azro_dict_set(ptr, ptr, ptr, ptr)";
/// R32, the membership of a key: `azro_status_t azro_dict_has(azro_thread_t*
/// ctx, const azro_value_t* dict, const azro_value_t* key, uint8_t* out)`.
/// Writes 1 or 0 to `out` on `AZ_OK`: the `in` of the language on a dict,
/// which raises nothing for an absent key. Allocates nothing and never
/// collects.
pub const R32_DICT_HAS: &str = "azro_dict_has";
/// The LLVM declaration of R32, as the lowering emits it (6.2).
pub const R32_DECLARE: &str = "declare i32 @azro_dict_has(ptr, ptr, ptr, ptr)";

/// R33, the membership of an element in a list:
/// `azro_status_t azro_list_has(azro_thread_t* ctx, const azro_value_t* list,
/// const azro_value_t* element, uint8_t* out)`.
pub const R33_LIST_HAS: &str = "azro_list_has";
/// The LLVM declaration of R33, as the lowering emits it (6.2).
pub const R33_DECLARE: &str = "declare i32 @azro_list_has(ptr, ptr, ptr, ptr)";
/// R34, the identity of two boxes:
/// `azro_status_t azro_is_same(azro_thread_t* ctx, const azro_value_t* a,
/// const azro_value_t* b, uint8_t* out)`.
pub const R34_IS_SAME: &str = "azro_is_same";
/// The LLVM declaration of R34, as the lowering emits it (6.2).
pub const R34_DECLARE: &str = "declare i32 @azro_is_same(ptr, ptr, ptr, ptr)";
/// R35, the equality of two values:
/// `azro_status_t azro_value_eq(azro_thread_t* ctx, const azro_value_t* a,
/// const azro_value_t* b, uint8_t* out)`.
pub const R35_VALUE_EQ: &str = "azro_value_eq";
/// The LLVM declaration of R35, as the lowering emits it (6.2).
pub const R35_DECLARE: &str = "declare i32 @azro_value_eq(ptr, ptr, ptr, ptr)";
/// R36, the membership of a part in a string:
/// `azro_status_t azro_str_contains(azro_thread_t* ctx, const azro_value_t*
/// text, const azro_value_t* part, uint8_t* out)`.
pub const R36_STR_CONTAINS: &str = "azro_str_contains";
/// The LLVM declaration of R36, as the lowering emits it (6.2).
pub const R36_DECLARE: &str = "declare i32 @azro_str_contains(ptr, ptr, ptr, ptr)";

/// R46, the creation of a class object (AZ-0158; the decision (456)):
/// `azro_status_t azro_class_new(azro_thread_t* ctx, const azro_class_desc_t*
/// desc, const azro_value_t* base, azro_value_t* out)`. Creates the class
/// object over the static class descriptor `desc` on the managed heap, with
/// the class box `*base` in its base slot (`base` is null for a class without
/// a base), and writes the box `AZVK_CLASS` to `out` on `AZ_OK`. It may
/// collect; it raises the error 15 on an exhausted heap and the error 14 on
/// a target without a managed heap.
pub const R46_CLASS_NEW: &str = "azro_class_new";
/// The LLVM declaration of R46, as the lowering emits it (6.2).
pub const R46_DECLARE: &str = "declare i32 @azro_class_new(ptr, ptr, ptr, ptr)";
/// R47, the creation of an instance (AZ-0158):
/// `azro_status_t azro_instance_new(azro_thread_t* ctx, const azro_value_t*
/// class, uint64_t argc, const azro_value_t* argv, azro_value_t* out)`.
/// Creates an instance of the class the box `*class` names and runs its
/// constructor `__init__` through the body of R13 with the instance first;
/// writes the box `AZVK_INSTANCE` to `out` on `AZ_OK`. It raises the error
/// 11 for a box that is no class, the error 12 for a wrong number of
/// arguments, the error 15 on an exhausted heap, the code of an error of the
/// constructor and the error 14 on a target without a managed heap.
pub const R47_INSTANCE_NEW: &str = "azro_instance_new";
/// The LLVM declaration of R47, as the lowering emits it (6.2).
pub const R47_DECLARE: &str = "declare i32 @azro_instance_new(ptr, ptr, i64, ptr, ptr)";
/// R48, the read of an attribute (AZ-0158):
/// `azro_status_t azro_instance_get(azro_thread_t* ctx, const azro_value_t*
/// instance, const uint8_t* name, uint64_t name_len, azro_value_t* out)`.
/// Writes the field `name` of the instance, or the function value of the
/// method `name`, to `out` on `AZ_OK`; a missing attribute is the error 19.
/// A field that carries a handle comes back under a new handle of the
/// calling frame, released through R19.
pub const R48_INSTANCE_GET: &str = "azro_instance_get";
/// The LLVM declaration of R48, as the lowering emits it (6.2).
pub const R48_DECLARE: &str = "declare i32 @azro_instance_get(ptr, ptr, ptr, i64, ptr)";
/// R49, the store of an attribute (AZ-0158):
/// `azro_status_t azro_instance_set(azro_thread_t* ctx, const azro_value_t*
/// instance, const uint8_t* name, uint64_t name_len, const azro_value_t*
/// value)`. Stores `*value` into the field `name` through the barrier of the
/// collector; a name outside the shape of the class is the error 19.
pub const R49_INSTANCE_SET: &str = "azro_instance_set";
/// The LLVM declaration of R49, as the lowering emits it (6.2).
pub const R49_DECLARE: &str = "declare i32 @azro_instance_set(ptr, ptr, ptr, i64, ptr)";
/// R50, the call of a method (AZ-0158):
/// `azro_status_t azro_instance_call(azro_thread_t* ctx, const azro_value_t*
/// instance, const uint8_t* name, uint64_t name_len, uint64_t argc, const
/// azro_value_t* argv, azro_value_t* out)`. Calls the method `name` through
/// the body of R13 with the instance first and the `argc` arguments; a name
/// that is no method is the error 19, and the errors of the call are those
/// of R13 and of the method.
pub const R50_INSTANCE_CALL: &str = "azro_instance_call";
/// The LLVM declaration of R50, as the lowering emits it (6.2).
pub const R50_DECLARE: &str = "declare i32 @azro_instance_call(ptr, ptr, ptr, i64, i64, ptr, ptr)";

/// R37, the refusal of a subscript on a value of a kind the language does not
/// index (AZ-0099, TYPES-19): `azro_err_not_indexable`.
pub const R37_NOT_INDEXABLE: &str = "azro_err_not_indexable";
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
/// The intrinsic of the square root, as the lowering emits `fsqrt` (AZ-0121, LANG-25).
pub const LLVM_SQRT_F64: &str = "llvm.sqrt.f64";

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
     the interpolated string `$\"text$name\"` and `$\"${expr}\"` (a literal part, a part the \
     translation knows to be a string as its own box, any other part spelled as the print \
     spells it through R51, joined left to right as concatenations), \
     the list literal, the index of a list (a negative index counts from the \
     end), the assignment to an index, `append` and `len` of a list (the list \
     lives on the managed heap behind a handle, prints as the retired \
     interpreter printed it and does not cross a function boundary), \
     the dict literal, the index of a dict by a key, the assignment by a key, the \
     attribute of a dict as a key, `in` on a dict and `len` of a dict (the keys \
     `1` and `1.0` are one key, an absent key raises key not found; the dict lives \
     on the managed heap behind a handle and prints as the retired interpreter \
     printed it), \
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

/// The number of an operator code of 6.1, in the ABI's numbering (the table
/// of `AZOP_*`: the arithmetic, then the comparisons, `in` and `is`, then the
/// three unary operators).
#[must_use]
pub const fn operator_code(code: azro_ir::OperatorCode) -> i32 {
    use azro_ir::OperatorCode;
    match code {
        OperatorCode::Add => 1,
        OperatorCode::Sub => 2,
        OperatorCode::Mul => 3,
        OperatorCode::Div => 4,
        OperatorCode::FloorDiv => 5,
        OperatorCode::Mod => 6,
        OperatorCode::Pow => 7,
        OperatorCode::Eq => 8,
        OperatorCode::Ne => 9,
        OperatorCode::Lt => 10,
        OperatorCode::Le => 11,
        OperatorCode::Gt => 12,
        OperatorCode::Ge => 13,
        OperatorCode::BitAnd => 14,
        OperatorCode::BitOr => 15,
        OperatorCode::BitXor => 16,
        OperatorCode::Shl => 17,
        OperatorCode::Shr => 18,
        OperatorCode::In => 19,
        OperatorCode::NotIn => 20,
        OperatorCode::Is => 21,
        OperatorCode::IsNot => 22,
        OperatorCode::Neg => 23,
        OperatorCode::Not => 24,
        OperatorCode::BitNot => 25,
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
        // AZ-0158 (the decision (450)): a missing attribute.
        ErrorCode::Attribute => 19,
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

/// The string plan of `function`: [`azro_ir::strings::string_plan`], the
/// every-edge analysis of the Typed IR, free of LLVM, that decides which
/// values of a function are string boxes and which may carry a handle. The
/// verifier's row of the six comparisons of strings admits a `dynamic`
/// operand by it, and the lowering follows the same plan: it builds as the
/// concatenation R18 each `dyn.binop Add` whose two operands the plan proves
/// string boxes, releases a handle on each exit the plan names, and refuses
/// at a boundary of function every value the plan names `managed` (a
/// concatenation result, a new list or a read element, and a block parameter
/// one of them reaches). The delegation keeps the callers of the lowering
/// unchanged.
#[must_use]
pub fn string_plan(function: &azro_ir::Function) -> StringPlan<'_> {
    azro_ir::strings::string_plan(function)
}

#[cfg(test)]
mod tests {
    use super::*;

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
            "the interpolated string `$\"text$name\"` and `$\"${expr}\"`",
            "is released on every exit of the function and does not cross a function boundary",
            "the list literal, the index of a list (a negative index counts from the end)",
            "the dict literal, the index of a dict by a key, the assignment by a key, the attribute of a dict as a key",
            "`in` on a dict and `len` of a dict (the keys `1` and `1.0` are one key, an absent key raises key not found",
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
        assert_eq!(R42_ERR_TAKE, "azro_err_take");
        assert_eq!(R42_DECLARE, "declare i32 @azro_err_take(ptr, ptr)");
        assert_eq!(R43_ERR_RESTORE, "azro_err_restore");
        assert_eq!(R43_DECLARE, "declare i32 @azro_err_restore(ptr, i32, ptr)");
        assert_eq!(R44_ERR_RAISE_VALUE, "azro_err_raise_value");
        assert_eq!(R44_DECLARE, "declare i32 @azro_err_raise_value(ptr, ptr)");
        // The text of a value (AZ-0161): R51, numbered after the class.
        assert_eq!(R51_VALUE_TEXT, "azro_value_text");
        assert_eq!(R51_DECLARE, "declare i32 @azro_value_text(ptr, ptr, ptr)");
        // The services of a string (AZ-0164): R52 to R55, the next free numbers.
        assert_eq!(R52_STR_GET, "azro_str_get");
        assert_eq!(R52_DECLARE, "declare i32 @azro_str_get(ptr, ptr, i64, ptr)");
        assert_eq!(R53_STR_SLICE, "azro_str_slice");
        assert_eq!(
            R53_DECLARE,
            "declare i32 @azro_str_slice(ptr, ptr, i64, i64, i64, ptr)"
        );
        assert_eq!(R54_STR_LEN, "azro_str_len");
        assert_eq!(R54_DECLARE, "declare i32 @azro_str_len(ptr, ptr, ptr)");
        assert_eq!(R55_STR_REPEAT, "azro_str_repeat");
        assert_eq!(
            R55_DECLARE,
            "declare i32 @azro_str_repeat(ptr, ptr, i64, ptr)"
        );
        // The methods of a string (AZ-0171): R60 to R62, the next free numbers,
        // and the marker 1.4.
        assert_eq!(R60_STR_UPPER, "azro_str_upper");
        assert_eq!(R60_DECLARE, "declare i32 @azro_str_upper(ptr, ptr, ptr)");
        assert_eq!(R61_STR_SPLIT, "azro_str_split");
        assert_eq!(
            R61_DECLARE,
            "declare i32 @azro_str_split(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R62_STR_FIND, "azro_str_find");
        assert_eq!(
            R62_DECLARE,
            "declare i32 @azro_str_find(ptr, ptr, ptr, ptr)"
        );
        // The code point of a string (AZ-0325): R63, the next free number,
        // and the marker 1.5.
        assert_eq!(R63_STR_ORD, "azro_str_ord");
        assert_eq!(R63_DECLARE, "declare i32 @azro_str_ord(ptr, ptr, ptr)");
        // The string of a code point and the hexadecimal of an int (AZ-0342):
        // R64 and R65, the next free numbers, and the marker 1.6.
        assert_eq!(R64_INT_CHR, "azro_int_chr");
        assert_eq!(R64_DECLARE, "declare i32 @azro_int_chr(ptr, ptr, ptr)");
        assert_eq!(R65_INT_HEX, "azro_int_hex");
        assert_eq!(R65_DECLARE, "declare i32 @azro_int_hex(ptr, ptr, ptr)");
        // R10 (AZ-0343): the marker 1.7; R12 (AZ-0354): the marker 1.8; R11
        // and R15 (AZ-0360): the marker 1.9; R66 (AZ-0372): the marker 1.10;
        // the retirement of R4 and R9: the marker 1.11.
        assert_eq!(ABI_VERSION_1, 65547);
        assert_eq!(R11_DY_UNOP, "azro_dy_unop");
        assert_eq!(R11_DECLARE, "declare i32 @azro_dy_unop(ptr, i32, ptr, ptr)");
        assert_eq!(R15_DY_TRUTHY, "azro_dy_truthy");
        assert_eq!(R15_DECLARE, "declare i32 @azro_dy_truthy(ptr, ptr, ptr)");
        assert_eq!(R10_ERR_TYPE, "azro_err_type");
        assert_eq!(
            R10_DECLARE,
            "declare i32 @azro_err_type(ptr, i32, ptr, ptr)"
        );
        // The operator codes follow the table of 6.1.
        let codes: Vec<i32> = [
            azro_ir::OperatorCode::Add,
            azro_ir::OperatorCode::Sub,
            azro_ir::OperatorCode::Mul,
            azro_ir::OperatorCode::Div,
            azro_ir::OperatorCode::FloorDiv,
            azro_ir::OperatorCode::Mod,
            azro_ir::OperatorCode::Pow,
            azro_ir::OperatorCode::Eq,
            azro_ir::OperatorCode::Ne,
            azro_ir::OperatorCode::Lt,
            azro_ir::OperatorCode::Le,
            azro_ir::OperatorCode::Gt,
            azro_ir::OperatorCode::Ge,
            azro_ir::OperatorCode::BitAnd,
            azro_ir::OperatorCode::BitOr,
            azro_ir::OperatorCode::BitXor,
            azro_ir::OperatorCode::Shl,
            azro_ir::OperatorCode::Shr,
            azro_ir::OperatorCode::In,
            azro_ir::OperatorCode::NotIn,
            azro_ir::OperatorCode::Is,
            azro_ir::OperatorCode::IsNot,
            azro_ir::OperatorCode::Neg,
            azro_ir::OperatorCode::Not,
            azro_ir::OperatorCode::BitNot,
        ]
        .into_iter()
        .map(operator_code)
        .collect();
        assert_eq!(codes, (1..=25).collect::<Vec<i32>>());
        // The conversions of the built-ins (AZ-0165): R56 to R59.
        assert_eq!(R56_DICT_KEYS, "azro_dict_keys");
        assert_eq!(R56_DECLARE, "declare i32 @azro_dict_keys(ptr, ptr, ptr)");
        assert_eq!(R57_TYPE_NAME, "azro_type_name");
        assert_eq!(R57_DECLARE, "declare i32 @azro_type_name(ptr, ptr, ptr)");
        assert_eq!(R58_STR_PARSE_INT, "azro_str_parse_int");
        assert_eq!(
            R58_DECLARE,
            "declare i32 @azro_str_parse_int(ptr, ptr, ptr)"
        );
        assert_eq!(R59_STR_PARSE_FLOAT, "azro_str_parse_float");
        assert_eq!(
            R59_DECLARE,
            "declare i32 @azro_str_parse_float(ptr, ptr, ptr)"
        );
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
        // The tuple (AZ-0159): R45, numbered after the entries of AZ-0157.
        assert_eq!(R45_TUPLE_NEW, "azro_tuple_new");
        assert_eq!(
            R45_DECLARE,
            "declare i32 @azro_tuple_new(ptr, i64, ptr, ptr)"
        );
        // The dict (AZ-0099, slice 4d): R28 to R32.
        assert_eq!(R28_DICT_NEW, "azro_dict_new");
        assert_eq!(
            R28_DECLARE,
            "declare i32 @azro_dict_new(ptr, i64, ptr, ptr, ptr)"
        );
        assert_eq!(R29_DICT_LEN, "azro_dict_len");
        assert_eq!(R29_DECLARE, "declare i32 @azro_dict_len(ptr, ptr, ptr)");
        assert_eq!(R30_DICT_GET, "azro_dict_get");
        assert_eq!(
            R30_DECLARE,
            "declare i32 @azro_dict_get(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R31_DICT_SET, "azro_dict_set");
        assert_eq!(
            R31_DECLARE,
            "declare i32 @azro_dict_set(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R32_DICT_HAS, "azro_dict_has");
        assert_eq!(
            R32_DECLARE,
            "declare i32 @azro_dict_has(ptr, ptr, ptr, ptr)"
        );
        // The comparison of two boxes (AZ-0099, slice 4e): R33 to R36.
        assert_eq!(R33_LIST_HAS, "azro_list_has");
        assert_eq!(
            R33_DECLARE,
            "declare i32 @azro_list_has(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R34_IS_SAME, "azro_is_same");
        assert_eq!(R34_DECLARE, "declare i32 @azro_is_same(ptr, ptr, ptr, ptr)");
        assert_eq!(R35_VALUE_EQ, "azro_value_eq");
        assert_eq!(
            R35_DECLARE,
            "declare i32 @azro_value_eq(ptr, ptr, ptr, ptr)"
        );
        assert_eq!(R36_STR_CONTAINS, "azro_str_contains");
        assert_eq!(R37_NOT_INDEXABLE, "azro_err_not_indexable");
        assert_eq!(LLVM_SQRT_F64, "llvm.sqrt.f64");
        assert_eq!(
            R36_DECLARE,
            "declare i32 @azro_str_contains(ptr, ptr, ptr, ptr)"
        );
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

    /// The list forms (AZ-0099, slice 4b; C1 of VERIFY-41): the plan the
    /// lowering follows names the results of `list.new` and of `list.get`,
    /// which register a handle, and a block parameter an edge passes one of
    /// them to, which may carry it; no other value is named. The rule is the
    /// one of [`azro_ir::strings::string_plan`], which this wrapper follows.
    #[test]
    fn the_plan_names_the_lists_and_their_block_parameters() {
        use azro_ir::{
            Block, FnName, Function, Instruction, Label, Op, Param, SourceLoc, Terminator, Type,
            ValueId,
        };
        let v = |name: &str| ValueId::from(name);
        let ins = |result: &str, ty: Type, op| Instruction {
            result: Some(v(result)),
            ty: Some(ty),
            op,
            loc: SourceLoc::new(1, 1),
        };
        let function = Function {
            name: FnName::from("module"),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![
                Block {
                    label: Label::from("entry"),
                    params: Vec::new(),
                    instrs: vec![
                        ins("k", Type::Int, Op::ConstInt(1)),
                        ins("b", Type::Dynamic, Op::Box { operand: v("k") }),
                        ins(
                            "l",
                            Type::Dynamic,
                            Op::ListNew {
                                elements: vec![v("b")],
                            },
                        ),
                        ins("i", Type::Int, Op::ConstInt(0)),
                        ins(
                            "e",
                            Type::Dynamic,
                            Op::ListGet {
                                list: v("l"),
                                index: v("i"),
                            },
                        ),
                        ins("n", Type::Int, Op::ListLen { list: v("l") }),
                    ],
                    term: Terminator::Jump {
                        target: Label::from("next"),
                        args: vec![v("e"), v("b"), v("n")],
                        loc: SourceLoc::new(1, 1),
                    },
                },
                Block {
                    label: Label::from("next"),
                    params: vec![
                        Param {
                            name: v("next.e"),
                            ty: Type::Dynamic,
                        },
                        Param {
                            name: v("next.b"),
                            ty: Type::Dynamic,
                        },
                        Param {
                            name: v("next.n"),
                            ty: Type::Int,
                        },
                    ],
                    instrs: Vec::new(),
                    term: Terminator::Ret {
                        value: None,
                        loc: SourceLoc::new(1, 1),
                    },
                },
            ],
        };
        let plan = string_plan(&function);
        assert!(plan.managed.contains("l"), "{:?}", plan.managed);
        assert!(plan.managed.contains("e"), "{:?}", plan.managed);
        assert!(plan.managed.contains("next.e"), "{:?}", plan.managed);
        for other in ["k", "b", "i", "n", "next.b", "next.n"] {
            assert!(
                !plan.managed.contains(other),
                "{other} in {:?}",
                plan.managed
            );
        }
        assert_eq!(plan.managed.len(), 3, "{:?}", plan.managed);
        assert!(plan.concatenations.is_empty());
        assert!(plan.strings.is_empty());
    }
}
