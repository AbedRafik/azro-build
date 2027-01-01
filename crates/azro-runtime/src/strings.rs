//! The services of a string (AZ-0164; the decisions (489) and (490)): R52 to
//! R55, the index, the slice, the length and the repetition; and the methods
//! of a string value (AZ-0171; the decision (542)): R60 `upper`, R61 `split`
//! and R62 `find`, the rules of the retired interpreter. The unit of every
//! one is the Unicode scalar value, never the byte.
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
//! same way, through [`heap::new_string`]. R61 builds its parts one at a
//! time, each copied to host memory before its allocation, and reads the
//! string and the separator again right before each of them: an allocation
//! may run a pause that moves them (M2).

use azro_diagnostics::RuntimeError;

use crate::AzroThread;
use crate::err;
use crate::explicit::rooted::Rooted;
use crate::heap::{self, HeapError, ManagedList, StringOperand};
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
/// code: `role` names the operand in the internal text, and `other` composes
/// the text of a box of another kind of a value.
fn refused(
    ctx: *mut AzroThread,
    service: &str,
    role: &str,
    rejection: NotAString,
    other: fn(u8) -> String,
) -> i32 {
    match rejection {
        NotAString::Missing => set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no {role} box")),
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
    /// translation refuses by name a step of zero of a slice of a list, which
    /// raises in the translation (`slice_step`); a slice of a string whose
    /// literal step is zero is translated as it stands since AZ-0180, so
    /// generated code reaches this stop and the service answers the error 9
    /// at run time (AZ-0195).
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

/// The bytes of two string operands together, borrowed for the call (M2): a
/// service that reads a string and its separator or its part does so before
/// anything is allocated, and again right before each part of R61 is built.
fn with_two_bytes<R>(
    ctx: &mut AzroThread,
    first: StringOperand<'_>,
    second: StringOperand<'_>,
    read: impl FnOnce(&[u8], &[u8]) -> R,
) -> Result<R, HeapError> {
    match (first, second) {
        (StringOperand::Static(a), StringOperand::Static(b)) => Ok(read(a, b)),
        (StringOperand::Handle(x), StringOperand::Static(b)) => {
            heap::with_string_handle(ctx, x, |a| read(a, b))
        }
        (StringOperand::Static(a), StringOperand::Handle(y)) => {
            heap::with_string_handle(ctx, y, |b| read(a, b))
        }
        (StringOperand::Handle(x), StringOperand::Handle(y)) => {
            heap::with_two_string_handles(ctx, x, y, read)
        }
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

/// The bytes of `bytes` with the case of every scalar value mapped to its
/// uppercase, the `upper` of the retired interpreter (`str::to_uppercase` of
/// the whole text): a scalar value may map to more than one, so the count of
/// scalar values of the result is tested against the limit of a string before
/// the result is built (the error 13).
fn upper_bytes(bytes: &[u8]) -> Result<Vec<u8>, Stop> {
    let text = std::str::from_utf8(bytes).map_err(|_| Stop::NotUtf8)?;
    let mut mapped = 0usize;
    for character in text.chars() {
        mapped = match mapped.checked_add(character.to_uppercase().count()) {
            Some(mapped) => mapped,
            None => {
                return Err(Stop::SizeLimit {
                    limit: heap::STRING_CHAR_LIMIT,
                });
            }
        };
        if mapped > heap::STRING_CHAR_LIMIT {
            return Err(Stop::SizeLimit {
                limit: heap::STRING_CHAR_LIMIT,
            });
        }
    }
    Ok(text.to_uppercase().into_bytes())
}

/// The index, in scalar values, of the first occurrence of `needle` in
/// `bytes`, or `-1`: the `find` of the retired interpreter, which counts the
/// scalar values before the byte position `str::find` answers. An empty
/// part is found at 0, in the empty string too; an occurrence starts at the
/// leading byte of a scalar value, since the part is UTF-8.
fn find_scalar(bytes: &[u8], needle: &[u8]) -> i64 {
    if needle.is_empty() {
        return 0;
    }
    let mut scalars = 0i64;
    for (at, &byte) in bytes.iter().enumerate() {
        if !leads(byte) {
            continue;
        }
        if bytes[at..].starts_with(needle) {
            return scalars;
        }
        scalars += 1;
    }
    -1
}

/// The count of the parts of `bytes` on `separator`: the occurrences of a
/// non-empty separator plus one, as `str::split` answers them; one per scalar
/// value for an empty separator, the `split("")` of the retired interpreter.
fn parts_count(bytes: &[u8], separator: &[u8]) -> usize {
    if separator.is_empty() {
        return scalars_of(bytes);
    }
    bytes
        .windows(separator.len())
        .filter(|window| *window == separator)
        .count()
        + 1
}

/// The next part of `bytes` on `separator` from `cursor`, and the cursor
/// after it; `None` once the parts are exhausted (the cursor of a last part
/// that ran to the end of `bytes` is one past it). The caller copies the part
/// to host memory before it allocates anything (M2).
fn next_part<'a>(bytes: &'a [u8], separator: &[u8], cursor: usize) -> Option<(&'a [u8], usize)> {
    if separator.is_empty() {
        let at = next_lead(bytes, cursor)?;
        let scalar = scalar_bytes(bytes, at).ok()?;
        return Some((scalar, at + scalar.len()));
    }
    if cursor > bytes.len() {
        return None;
    }
    let rest = &bytes[cursor..];
    let end = rest
        .windows(separator.len())
        .position(|window| window == separator);
    Some(match end {
        Some(end) => (&rest[..end], cursor + end + separator.len()),
        None => (rest, bytes.len() + 1),
    })
}

/// R61: the new list of the parts of `string` on `separator`, each a new
/// managed string box, rooted for the caller. The count of parts is read
/// once and tested against the limit of a list before anything is allocated
/// (the error 13); the list is created with the capacity of its count, so no
/// store grows it and no pause falls between the read of a part's handle and
/// its store. Each part is copied to host memory and read again right before
/// its allocation, which may run a pause that moves the string and the
/// separator (M1, M2); the handle of a part ends once the list stores its
/// reference, which keeps it reachable. An error ends the build with nothing
/// rooted (A4).
fn split_list(
    thread: &mut AzroThread,
    string: StringOperand<'_>,
    separator: StringOperand<'_>,
) -> Result<Rooted<ManagedList>, i32> {
    let count =
        with_two_bytes(thread, string, separator, parts_count).map_err(|error| error.code())?;
    if count > heap::COLLECTION_LIMIT {
        return Err(set_error(
            std::ptr::from_mut(thread),
            err::SIZE_LIMIT,
            HeapError::SizeLimit {
                limit: heap::COLLECTION_LIMIT,
            }
            .text(),
        ));
    }
    let list = heap::new_list(thread, count.max(heap::FIRST_LIST_CAPACITY))
        .map_err(|error| error.code())?;
    let mut cursor = 0;
    for _ in 0..count {
        let (part, next) = with_two_bytes(thread, string, separator, |bytes, separator| {
            let (part, next) = next_part(bytes, separator, cursor)
                .expect("the count of parts was read before the list");
            (part.to_vec(), next)
        })
        .map_err(|error| error.code())?;
        cursor = next;
        let built = heap::new_string(thread, &part).map_err(|error| error.code())?;
        let box_ = AzroValue {
            meta: u64::from(kind::STR) | ((part.len() as u64) << 8),
            payload: built.handle().bits(),
        };
        let stored = heap::element_of_box(thread, &box_)
            .and_then(|element| heap::list_append(thread, &list, element));
        // The list keeps the string by its reference: the handle of the part ends here.
        let _ = built.remove(thread);
        if let Err(error) = stored {
            // A4: nothing stays rooted for a list that was not built.
            let _ = list.remove(thread);
            return Err(error.code());
        }
    }
    Ok(list)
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
                return refused(ctx, "azro_str_get", "string", rejection, expected_str);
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
/// which generated code meets since AZ-0180: the translation no longer refuses
/// a literal step of zero of a string by name, and the slice raises here, at
/// run time (AZ-0195).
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
                return refused(ctx, "azro_str_slice", "string", rejection, expected_str);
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
            Err(rejection) => return refused(ctx, "azro_str_len", "string", rejection, no_len),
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
                return refused(ctx, "azro_str_repeat", "string", rejection, expected_str);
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

/// R60: `azro_status_t azro_str_upper(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding `s` with the case of every scalar value mapped to its
/// uppercase, the `upper` of the retired interpreter: `"straße"` gives
/// `"STRASSE"`. The count of scalar values of the result is tested against
/// 10,000,000 before anything is allocated (the error 13); the errors 14 and
/// 15 are those of R18. A box of another kind is `AZ_ERR_TYPE` (8) with
/// `expected str, got <type>`. The service may collect. The handle of the
/// result belongs to the frame that called, which releases it through R19.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_upper(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_upper", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_upper", "string", rejection, expected_str);
            }
        };
        // SAFETY: `ctx` is a live thread state of this runtime.
        string_result(
            unsafe { &mut *ctx },
            "azro_str_upper",
            out,
            operand,
            upper_bytes,
        )
    })
}

/// R61: `azro_status_t azro_str_split(azro_thread_t* ctx, const azro_value_t* s, const azro_value_t* sep, azro_value_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_LIST` of a new managed
/// list holding the parts of `s` between the occurrences of the non-empty
/// separator `sep`, each a new managed string box `AZVK_STR`: `"a,b,c"` on
/// `","` gives `["a", "b", "c"]`, `",a"` gives `["", "a"]`, `""` gives `[""]`.
/// An empty separator gives one part per scalar value, the `split("")` of the
/// retired interpreter; the translation refuses an empty literal by name
/// (AZ-0171), so generated code reaches it through a separator that is empty
/// at run time alone. More than 1,000,000 parts is `AZ_ERR_SIZE_LIMIT` (13)
/// before anything is allocated; an exhausted heap is the error 15 and a
/// target without a managed heap the error 14, with nothing rooted. A box of
/// another kind, for either operand, is `AZ_ERR_TYPE` (8) with `expected str,
/// got <type>`. The service may collect. The handle of the list belongs to
/// the frame that called; the parts are kept by the list.
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` and `sep` point to
/// boxes borrowed for the call; `out` is a caller-owned 16-byte slot, written
/// only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_split(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    sep: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_split", || {
        // SAFETY: `s` and `sep` are null or point to boxes borrowed for the call.
        let string = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_split", "string", rejection, expected_str);
            }
        };
        let separator = match unsafe { string_box(sep) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_split", "separator", rejection, expected_str);
            }
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_str_split received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let list = match split_list(unsafe { &mut *ctx }, string, separator) {
            Ok(list) => list,
            Err(code) => return code,
        };
        let box_ = AzroValue {
            meta: u64::from(kind::LIST),
            payload: list.handle().bits(),
        };
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe { *out = box_ };
        err::OK
    })
}

/// R62: `azro_status_t azro_str_find(azro_thread_t* ctx, const azro_value_t* s, const azro_value_t* needle, int64_t* out)`.
///
/// Writes to `*out`, on `AZ_OK` alone, the index in scalar values of the
/// first occurrence of the part `needle` in `s`, or `-1`: the `find` of the
/// retired interpreter, `len("héllo")` being 5, `find("l")` of it 2. An empty
/// part is found at 0. A box of another kind, for either operand, is
/// `AZ_ERR_TYPE` (8) with `expected str, got <type>`. The service allocates
/// nothing and never collects (M3): a static operand is read without the
/// heap, a managed one through its handle (the error 14 on a target without
/// a managed heap, the error 7 for a handle that names no live slot).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` and `needle` point to
/// boxes borrowed for the call; `out` is a caller-owned 8-byte slot, written
/// only on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_find(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    needle: *const AzroValue,
    out: *mut i64,
) -> i32 {
    guarded(ctx, "azro_str_find", || {
        // SAFETY: `s` and `needle` are null or point to boxes borrowed for the call.
        let string = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_find", "string", rejection, expected_str);
            }
        };
        let needle = match unsafe { string_box(needle) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_find", "needle", rejection, expected_str);
            }
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_str_find received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let found = match with_two_bytes(unsafe { &mut *ctx }, string, needle, find_scalar) {
            Ok(found) => found,
            Err(error) => return error.code(),
        };
        // SAFETY: `out` is the caller's 8-byte slot.
        unsafe { *out = found };
        err::OK
    })
}

/// R63: `azro_status_t azro_str_ord(azro_thread_t* ctx, const azro_value_t* s, int64_t* out)`
/// (AZ-0325).
///
/// Writes to `*out`, on `AZ_OK` alone, the code point of the first scalar
/// value of `s`, as the built-in `ord` of the retired interpreter answers. An
/// empty string is `AZ_ERR_INDEX` (17) with ``index out of range: 0, length
/// 0``, the error of `s[0]` on an empty string; a box of another kind is
/// `AZ_ERR_TYPE` (8) with `expected str, got <type>`. The service allocates
/// nothing and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box
/// borrowed for the call; `out` is the caller's 8-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_ord(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    out: *mut i64,
) -> i32 {
    guarded(ctx, "azro_str_ord", || {
        // SAFETY: `s` is null or points to a box borrowed for the call.
        let operand = match unsafe { string_box(s) } {
            Ok(operand) => operand,
            Err(rejection) => {
                return refused(ctx, "azro_str_ord", "string", rejection, expected_str);
            }
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_str_ord received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let read = match with_bytes(unsafe { &mut *ctx }, operand, first_code_point) {
            Ok(read) => read,
            Err(error) => return error.code(),
        };
        let code = match read {
            Ok(code) => code,
            Err(stop) => return stop.record(ctx),
        };
        // SAFETY: `out` is the caller's 8-byte slot.
        unsafe { *out = code };
        err::OK
    })
}

/// The code point of the first scalar value of `bytes`: the error 17 of an
/// index that names no scalar value when the string is empty.
fn first_code_point(bytes: &[u8]) -> Result<i64, Stop> {
    let len = scalars_of(bytes);
    if len == 0 {
        return Err(Stop::Index { index: 0, len: 0 });
    }
    let at = scalar_at(bytes, 0).ok_or(Stop::NotUtf8)?;
    let scalar = scalar_bytes(bytes, at)?;
    let text = std::str::from_utf8(scalar).map_err(|_| Stop::NotUtf8)?;
    Ok(text.chars().next().map_or(0, |c| u32::from(c) as i64))
}
