//! The services of a string (AZ-0164; the decisions (489) and (490)): R52 to
//! R55, the index, the slice, the length and the repetition. The unit of
//! every one is the Unicode scalar value, never the byte.
//!
//! An operand is a box `AZVK_STR_STATIC` (its borrowed bytes, ABI 3.2) or
//! `AZVK_STR` (the handle of a managed string, 3.3), as R18 and R22 read
//! theirs. A box of another kind is refused before anything is read, by the
//! rule the list and the dict services follow (`list_box` in the runtime): a
//! null pointer, the all-zero box and a kind of the heap no box carries are an
//! internal error, any other kind is the type error `expected str, got <type>`,
//! and R54 alone answers `object of type <type> has no len`, the text of the
//! retired interpreter for `len`. A result is completed in host memory first
//! (nothing collects meanwhile, M3), its length in characters is tested
//! against the limit of a string before anything is allocated (the error 13),
//! then one allocation roots it in a new handle of the calling thread, which
//! the caller releases through R19 on every exit: R51 builds its result the
//! same way, through [`heap::new_string`].

use azro_diagnostics::RuntimeError;

use crate::AzroThread;
use crate::err;
use crate::heap::{self, HeapError, StringOperand};
use crate::kind;
use crate::{AzroValue, element_index, guarded, internal, kind_name, set_error, string_operand};

/// Why a box is no operand of the services of a string.
#[derive(Debug, Clone, Copy)]
enum NotAString {
    /// A null pointer.
    Missing,
    /// The all-zero box, or a kind of the heap no box carries.
    Invalid(u8),
    /// A box of another kind of a value.
    Other(u8),
}

/// The string operand the box `s` holds, for R52 to R55.
///
/// # Safety
///
/// `s` is null or points to a box borrowed for the call whose
/// `AZVK_STR_STATIC` bytes live in the static storage of the program (ABI
/// 3.2).
unsafe fn string_box(s: *const AzroValue) -> Result<StringOperand<'static>, NotAString> {
    // SAFETY: the caller guarantees that `s` is null or a borrowed box.
    let Some(value) = (unsafe { s.as_ref() }) else {
        return Err(NotAString::Missing);
    };
    let kind = value.kind();
    match kind {
        kind::STR_STATIC | kind::STR => {
            // SAFETY: the box is of one of the two kinds of a string, which
            // `string_operand` reads.
            Ok(unsafe { string_operand(s) }.expect("a box of kind str"))
        }
        kind if kind == kind::INVALID || kind >= kind::LIST_STORAGE => {
            Err(NotAString::Invalid(kind))
        }
        kind => Err(NotAString::Other(kind)),
    }
}

/// The text of the type error of R52, R53 and R55 for a box of another kind:
/// the rule of the list and the dict services (`expected list, got <type>`).
fn expected_str(kind: u8) -> String {
    format!("expected str, got {}", kind_name(kind))
}

/// The text of R54 for a box of another kind: that of the retired interpreter
/// for `len`.
fn no_len(kind: u8) -> String {
    format!("object of type {} has no len", kind_name(kind))
}

/// Records the refusal of an operand that is no string box and returns the
/// code: `other` composes the text of a box of another kind of a value.
fn refused(
    ctx: *mut AzroThread,
    service: &str,
    rejection: NotAString,
    other: fn(u8) -> String,
) -> i32 {
    match rejection {
        NotAString::Missing => set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no string box")),
        ),
        NotAString::Invalid(kind) => set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!(
                "{service} received an invalid box of kind {kind}"
            )),
        ),
        NotAString::Other(kind) => set_error(
            ctx,
            err::TYPE,
            RuntimeError::TypeError { msg: other(kind) }.to_string(),
        ),
    }
}

/// Why a service that builds a string stopped before it had one.
#[derive(Debug, Clone, Copy)]
enum Stop {
    /// An index that names no scalar value (R52): the error 17, with the
    /// index as written and the count of scalar values.
    Index { index: i64, len: usize },
    /// A result over the limit of a string (R55): the error 13.
    SizeLimit { limit: usize },
    /// A step of zero (R53): the error 9 of the language reference. The
    /// translation refuses such a step by name, so generated code never
    /// reaches it.
    StepZero,
    /// A string that is not UTF-8, which no literal and no service of the
    /// runtime produces: an internal error.
    NotUtf8,
}

impl Stop {
    /// Stores the error of the stop in the thread state and returns its code.
    fn record(self, ctx: *mut AzroThread) -> i32 {
        let (code, text) = match self {
            Self::Index { index, len } => (err::INDEX, HeapError::Index { index, len }.text()),
            Self::SizeLimit { limit } => (err::SIZE_LIMIT, HeapError::SizeLimit { limit }.text()),
            Self::StepZero => (
                err::VALUE,
                RuntimeError::ValueError {
                    msg: "slice step cannot be zero".to_owned(),
                }
                .to_string(),
            ),
            Self::NotUtf8 => (
                err::INTERNAL,
                internal(format_args!(
                    "a service of a string received a string that is not UTF-8"
                )),
            ),
        };
        set_error(ctx, code, text)
    }
}

/// The bytes of `operand`, borrowed for the call (M2): the static bytes, or
/// those of the managed string its handle names, read through its slot.
fn with_bytes<R>(
    ctx: &mut AzroThread,
    operand: StringOperand<'_>,
    read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    match operand {
        StringOperand::Static(bytes) => Ok(read(bytes)),
        StringOperand::Handle(handle) => heap::with_string_handle(ctx, handle, read),
    }
}

/// Whether `byte` begins a UTF-8 sequence: a byte that does not continue one.
fn leads(byte: u8) -> bool {
    byte & 0xC0 != 0x80
}

/// The count of scalar values of `bytes`: its leading bytes, the formula of
/// R51 and of the heap (`characters_of`), in one pass and without reading a
/// byte twice.
fn scalars_of(bytes: &[u8]) -> usize {
    bytes.iter().filter(|byte| leads(**byte)).count()
}

/// The offset of the first leading byte of `bytes` at or after `from`: the
/// next scalar value, or `None` past the end.
fn next_lead(bytes: &[u8], from: usize) -> Option<usize> {
    (from..bytes.len()).find(|&at| leads(bytes[at]))
}

/// The offset of the last leading byte of `bytes` before `from`: the previous
/// scalar value, or `None` past the start.
fn previous_lead(bytes: &[u8], from: usize) -> Option<usize> {
    (0..from).rev().find(|&at| leads(bytes[at]))
}

/// The offset of the scalar value number `index` of `bytes`, counting from
/// 0, or `None` when the string has fewer.
fn scalar_at(bytes: &[u8], index: i64) -> Option<usize> {
    let index = usize::try_from(index).ok()?;
    bytes
        .iter()
        .enumerate()
        .filter(|(_, byte)| leads(**byte))
        .nth(index)
        .map(|(at, _)| at)
}

/// The offset of the scalar value `by` places away from the one whose leading
/// byte is at `from`: towards the end when `by` is positive and towards the
/// start otherwise; `None` when the string ends first. The walk costs one
/// read per scalar value it crosses, so a slice costs the length of its walk.
fn moved(bytes: &[u8], from: usize, by: i64) -> Option<usize> {
    let mut at = Some(from);
    if by >= 0 {
        for _ in 0..by as usize {
            at = at.and_then(|at| next_lead(bytes, at + 1));
        }
    } else {
        for _ in 0..by.unsigned_abs() {
            at = at.and_then(|at| previous_lead(bytes, at));
        }
    }
    at
}

/// The bytes of the scalar value whose leading byte is at `at` of `bytes`;
/// `Stop::NotUtf8` when they encode none (which no string of the runtime
/// holds: the lexer and every service build valid UTF-8).
fn scalar_bytes(bytes: &[u8], at: usize) -> Result<&[u8], Stop> {
    let len = match bytes[at] {
        0x00..=0x7F => 1,
        0xC0..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF7 => 4,
        _ => return Err(Stop::NotUtf8),
    };
    let end = at
        .checked_add(len)
        .filter(|&end| end <= bytes.len())
        .ok_or(Stop::NotUtf8)?;
    let scalar = bytes.get(at..end).ok_or(Stop::NotUtf8)?;
    match std::str::from_utf8(scalar) {
        Ok(text) => Ok(text.as_bytes()),
        Err(_) => Err(Stop::NotUtf8),
    }
}

/// The bytes of `bytes[start..stop:step]` in scalar values, for the bounds
/// the caller settled as the translation settles them for a list
/// (`slice_bounds`): /// `start` is the first index included and `stop` is excluded (an omitted stop
/// is `n` for a positive step and `-1` for a negative one, so the index 0 is
/// reached then). A bound past
/// the string ends the walk and a slice never raises the error 17; an
/// increment that overflows ends the walk too.
fn slice_bytes(bytes: &[u8], start: i64, stop: i64, step: i64) -> Result<Vec<u8>, Stop> {
    if step == 0 {
        return Err(Stop::StepZero);
    }
    let ascending = step > 0;
    let mut out = Vec::new();
    let mut index = start;
    let mut at = scalar_at(bytes, index);
    while if ascending {
        index < stop
    } else {
        index > stop
    } {
        let Some(position) = at else {
            break;
        };
        let scalar = scalar_bytes(bytes, position)?;
        out.extend_from_slice(scalar);
        let Some(next) = index.checked_add(step) else {
            break;
        };
        index = next;
        at = moved(bytes, position, step);
    }
    Ok(out)
}

/// The bytes of `bytes` repeated `count` times: a negative count gives the
/// empty string, and the length in characters is tested against the limit of
/// a string before anything is built.
fn repeat_bytes(bytes: &[u8], count: i64) -> Result<Vec<u8>, Stop> {
    if count <= 0 || bytes.is_empty() {
        return Ok(Vec::new());
    }
    let characters = scalars_of(bytes)
        .checked_mul(count as usize)
        .filter(|&characters| characters <= heap::STRING_CHAR_LIMIT);
    if characters.is_none() {
        return Err(Stop::SizeLimit {
            limit: heap::STRING_CHAR_LIMIT,
        });
    }
    let total = bytes.len() * count as usize;
    let mut out = Vec::with_capacity(total);
    for _ in 0..count {
        out.extend_from_slice(bytes);
    }
    Ok(out)
}

/// Writes the managed string of `bytes` to `out` as R51 does: the limit in
/// characters is tested before anything is allocated (the error 13), then one
/// allocation roots the string in a new handle of the thread; the box
/// `AZVK_STR`, with its byte length above the kind byte, is written on `AZ_OK`
/// alone.
fn build(ctx: &mut AzroThread, out: *mut AzroValue, bytes: &[u8]) -> i32 {
    if scalars_of(bytes) > heap::STRING_CHAR_LIMIT {
        return set_error(
            ctx,
            err::SIZE_LIMIT,
            HeapError::SizeLimit {
                limit: heap::STRING_CHAR_LIMIT,
            }
            .text(),
        );
    }
    match heap::new_string(ctx, bytes) {
        Ok(string) => {
            let box_ = AzroValue {
                meta: u64::from(kind::STR) | ((bytes.len() as u64) << 8),
                payload: string.handle().bits(),
            };
            // SAFETY: `out` is the caller's 16-byte slot.
            unsafe { *out = box_ };
            err::OK
        }
        Err(error) => error.code(),
    }
}

/// R52, R53 and R55 on `operand`: `body` completes the bytes of the result
/// in host memory (nothing collects meanwhile, M3) and `out` receives the
/// managed string on `AZ_OK` alone. A null `out` is an internal error, as
/// for R24; a handle that names no live slot is refused by the heap (the
/// error 7, or the error 14 on a target without a managed heap).
fn string_result(
    ctx: &mut AzroThread,
    service: &str,
    out: *mut AzroValue,
    operand: StringOperand<'_>,
    body: impl FnOnce(&[u8]) -> Result<Vec<u8>, Stop>,
) -> i32 {
    if out.is_null() {
        return set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received a null out pointer")),
        );
    }
    let built = match with_bytes(ctx, operand, body) {
        Ok(built) => built,
        Err(error) => return error.code(),
    };
    match built {
        Ok(bytes) => build(ctx, out, &bytes),
        Err(stop) => stop.record(ctx),
    }
}

/// R52: `azro_status_t azro_str_get(azro_thread_t* ctx, const azro_value_t* s, int64_t index, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding the one scalar value of `s` at `index`: the unit is the
/// Unicode scalar value and a negative index counts from the end (`-1` is the
/// last one). An index that names no scalar value is `AZ_ERR_INDEX` (17) with
/// the text of the language reference, ``index out of range: <i>, length
/// <n>``, `i` as written and `n` the count of scalar values. The service may
/// collect (its allocation) and raises the errors 13 and 15 as R18 does and
/// the error 14 on a target without a managed heap. The handle of the result
/// belongs to the frame that called, which releases it through R19 on every
/// exit.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_get(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    index: i64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_get", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_get", rejection, expected_str);
            }
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        string_result(
            unsafe { &mut *ctx },
            "azro_str_get",
            out,
            operand,
            |bytes| {
                let len = scalars_of(bytes);
                let Some(position) = element_index(index, len) else {
                    return Err(Stop::Index { index, len });
                };
                // The index is settled in scalar values; the leading byte of that
                // scalar value is where its bytes start.
                let at = scalar_at(bytes, position as i64).ok_or(Stop::NotUtf8)?;
                Ok(scalar_bytes(bytes, at)?.to_vec())
            },
        )
    })
}

/// R53: `azro_status_t azro_str_slice(azro_thread_t* ctx, const azro_value_t* s, int64_t start, int64_t stop, int64_t step, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding the scalar values of `s` from `start` to `stop` by `step`,
/// for the bounds the translation settles as it settles a slice of a list
/// (`slice_bounds`): /// `start` is the first index included and `stop` is excluded (an omitted stop
/// is `n` for a positive step and `-1` for a negative one). A slice
/// never raises the error 17: a bound past the string ends the walk. A step
/// of zero is `AZ_ERR_VALUE` (9), `value error: slice step cannot be zero`,
/// which generated code never meets since the translation refuses it by name.
/// The service may collect and raises the errors 13, 14 and 15 as R18 does.
/// The handle of the result belongs to the frame that called.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_slice(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    start: i64,
    stop: i64,
    step: i64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_slice", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_slice", rejection, expected_str);
            }
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        string_result(
            unsafe { &mut *ctx },
            "azro_str_slice",
            out,
            operand,
            |bytes| slice_bytes(bytes, start, stop, step),
        )
    })
}

/// R54: `azro_status_t azro_str_len(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_INT` of the count of
/// scalar values of `s`: `len("héllo")` is 5. A box of another kind of a
/// value is `AZ_ERR_TYPE` (8) with the text of the retired interpreter,
/// `object of type <type> has no len`. The service allocates nothing and
/// never collects (M3): a static operand is read without the heap, and a
/// managed one through its handle (the error 14 on a target without a managed
/// heap, the error 7 for a handle that names no live slot).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_len(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_len", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => return refused(ctx, "azro_str_len", rejection, no_len),
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_str_len received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let count = match with_bytes(unsafe { &mut *ctx }, operand, scalars_of) {
            Ok(count) => count,
            Err(error) => return error.code(),
        };
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe {
            *out = AzroValue {
                meta: u64::from(kind::INT),
                payload: count as u64,
            };
        }
        err::OK
    })
}

/// R55: `azro_status_t azro_str_repeat(azro_thread_t* ctx, const azro_value_t* s, int64_t count, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding `s` `count` times; `count < 0` gives the empty string. The
/// length of the result in characters is tested against 10,000,000 before
/// anything is allocated (the error 13); the errors 14 and 15 are those of
/// R18. The service may collect. The handle of the result belongs to the
/// frame that called.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_repeat(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    count: i64,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_repeat", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_repeat", rejection, expected_str);
            }
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        string_result(
            unsafe { &mut *ctx },
            "azro_str_repeat",
            out,
            operand,
            |bytes| repeat_bytes(bytes, count),
        )
    })
}
