//! R57 to R59, the conversions of the built-ins `type`, `int` and `float`
//! (AZ-0165; the decision (497)): the name of the kind of a box, and the
//! conversion of a string box to an `int` or a `float`; R64 and R65, the
//! built-ins `chr` and `hex` (AZ-0342), the string box of the UTF-8 encoding
//! of a code point and of the hexadecimal of an `int` box.

use azro_diagnostics::RuntimeError;

use crate::err;
use crate::heap::{self, HeapError};
use crate::{AzroThread, AzroValue, guarded, internal, kind, record, set_error, type_name_of};

/// R57: `azro_status_t azro_type_name(azro_thread_t* ctx, const azro_value_t* v, azro_value_t* out)`.
///
/// The name of the kind of the box `*v`, as the retired interpreter named it
/// (`int`, `float`, `bool`, `str`, `NoneType`, `list`, `dict`, `tuple`,
/// `function <name>`, `builtin_function <name>`, and the name of its class
/// for a class box or an instance): `*out` receives, on `AZ_OK` alone, the box
/// `AZVK_STR` of a new managed string holding it, built as R51 builds its
/// result; the handle is the caller's, released through R19 on every exit. A
/// null `v` or `out` is `AZ_ERR_INTERNAL` (7); an exhausted heap is the
/// error 15 and a target without a managed heap the error 14. The service
/// allocates on the managed heap and may collect (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `v` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_type_name(
    ctx: *mut AzroThread,
    v: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_type_name", || {
        // SAFETY: `v` points to a box borrowed for the call.
        let Some(value) = (unsafe { v.as_ref() }) else {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_type_name received no box")),
            );
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_type_name received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let name = type_name_of(thread, value);
        match heap::new_string(thread, name.as_bytes()) {
            Ok(string) => {
                let box_ = AzroValue {
                    meta: u64::from(kind::STR) | ((name.len() as u64) << 8),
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

/// R58: `azro_status_t azro_str_parse_int(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
///
/// The conversion of the box `*s` to an `int`, as the built-in `int` of the
/// retired interpreter converts a value: a string (static or managed) is
/// parsed after a trim, an empty text being 0, an `int` first and then a
/// `float` truncated toward zero; a `float` box is truncated the same way
/// (saturating), an `int` box is itself and a `bool` is 1 or 0. `*out`
/// receives the box `AZVK_INT` on `AZ_OK` alone. A text that names no number
/// is `AZ_ERR_TYPE` (8) with ``invalid literal for int: '<text>'``, the text
/// as given, untrimmed; a box of any other kind is the error 8 with
/// `cannot convert <type> to int`. A null `s` or `out` is `AZ_ERR_INTERNAL`
/// (7). Allocates nothing and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_parse_int(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_parse_int", || parse(ctx, s, out, true))
}

/// R59: `azro_status_t azro_str_parse_float(azro_thread_t* ctx, const azro_value_t* s, azro_value_t* out)`.
///
/// The conversion of the box `*s` to a `float`, as the built-in `float` of
/// the retired interpreter converts a value: a string (static or managed) is
/// parsed after a trim; an `int` box becomes its `float`, a `float` box is
/// itself and a `bool` is 1.0 or 0.0. `*out` receives the box `AZVK_FLOAT`
/// on `AZ_OK` alone. A text that names no number is `AZ_ERR_TYPE` (8) with
/// ``invalid literal for float: '<text>'``, the text as given, untrimmed; a
/// box of any other kind is the error 8 with `cannot convert <type> to
/// float`. A null `s` or `out` is `AZ_ERR_INTERNAL` (7). Allocates nothing
/// and never collects (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `s` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_str_parse_float(
    ctx: *mut AzroThread,
    s: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_str_parse_float", || parse(ctx, s, out, false))
}

/// The body shared by R58 and R59: `int` selects the conversion to an `int`.
fn parse(ctx: *mut AzroThread, s: *const AzroValue, out: *mut AzroValue, int: bool) -> i32 {
    // SAFETY: `s` points to a box borrowed for the call.
    let Some(value) = (unsafe { s.as_ref() }) else {
        return set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("a conversion received no box")),
        );
    };
    if out.is_null() {
        return set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("a conversion received a null out pointer")),
        );
    }
    match converted(ctx, value, int) {
        Ok(box_) => {
            // SAFETY: `out` is the caller's 16-byte slot.
            unsafe { *out = box_ };
            err::OK
        }
        Err(code) => code,
    }
}

/// The box `value` converted to an `int` or to a `float`; the refusals are
/// recorded and answered as their code.
fn converted(ctx: *mut AzroThread, value: &AzroValue, int: bool) -> Result<AzroValue, i32> {
    let builtin = if int { "int" } else { "float" };
    // SAFETY: `ctx` is a live thread state of this runtime.
    let thread = unsafe { &mut *ctx };
    match value.kind() {
        kind::STR_STATIC | kind::STR => {
            let text = match text_of(thread, value) {
                Ok(text) => text,
                Err(error) => return Err(record(ctx, error)),
            };
            let parsed = if int {
                int_of_text(&text).map(int_box)
            } else {
                float_of_text(&text).map(float_box)
            };
            parsed.map_err(|()| {
                set_error(
                    ctx,
                    err::TYPE,
                    RuntimeError::TypeError {
                        msg: format!("invalid literal for {builtin}: '{text}'"),
                    }
                    .to_string(),
                )
            })
        }
        kind::FLOAT => Ok(if int {
            int_box(f64::from_bits(value.payload) as i64)
        } else {
            *value
        }),
        kind::INT => Ok(if int {
            *value
        } else {
            float_box(value.payload as i64 as f64)
        }),
        kind::BOOL => Ok(if int {
            int_box(i64::from(value.payload != 0))
        } else {
            float_box(f64::from(value.payload != 0))
        }),
        _ => {
            let ty = type_name_of(thread, value);
            Err(set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError {
                    msg: format!("cannot convert {ty} to {builtin}"),
                }
                .to_string(),
            ))
        }
    }
}

/// The text of the string box `value`, static or managed. A managed string is
/// read through its handle; a handle that names no live string is the
/// refusal of the heap.
fn text_of(ctx: &mut AzroThread, value: &AzroValue) -> Result<String, HeapError> {
    if value.kind() == kind::STR_STATIC {
        let len = (value.meta >> 8) as usize;
        let bytes: &[u8] = if len == 0 {
            &[]
        } else {
            // SAFETY: the bytes of a static string live in the executable's
            // static storage for the whole process (3.2) and are borrowed here.
            unsafe { std::slice::from_raw_parts(value.payload as *const u8, len) }
        };
        return Ok(String::from_utf8_lossy(bytes).into_owned());
    }
    heap::with_string_handle(ctx, value.payload, |bytes| {
        String::from_utf8_lossy(bytes).into_owned()
    })
}

/// The parse of the retired interpreter: the text trimmed, an empty text as
/// 0, an `int` first and then a `float` truncated toward zero; `Err` for a
/// text that names no number.
fn int_of_text(text: &str) -> Result<i64, ()> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(0);
    }
    if let Ok(number) = trimmed.parse::<i64>() {
        return Ok(number);
    }
    if let Ok(number) = trimmed.parse::<f64>() {
        return Ok(number as i64);
    }
    Err(())
}

/// The parse of the retired interpreter for a `float`: the text trimmed;
/// `Err` for a text that names no number (an empty text included).
fn float_of_text(text: &str) -> Result<f64, ()> {
    text.trim().parse::<f64>().map_err(|_| ())
}

fn int_box(value: i64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INT),
        payload: value as u64,
    }
}

fn float_box(value: f64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::FLOAT),
        payload: value.to_bits(),
    }
}

/// R64: `azro_status_t azro_int_chr(azro_thread_t* ctx, const azro_value_t* n, azro_value_t* out)`
/// (AZ-0342).
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding the UTF-8 encoding of the code point of the `int` box `*n`,
/// built as R57 builds its result; the handle is the caller's, released through
/// R19 on every exit. A code point outside `0..=0x10FFFF` or a surrogate is
/// `AZ_ERR_VALUE` (9) with ``chr() arg out of range: <n>``; a box of another
/// kind is `AZ_ERR_TYPE` (8) with ``expected int, got <type>``. A null `n` or
/// `out` is `AZ_ERR_INTERNAL` (7). The service allocates on the managed heap
/// and may collect (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `n` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_int_chr(
    ctx: *mut AzroThread,
    n: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_int_chr", || {
        let code_point = match int_of_box(ctx, "azro_int_chr", n) {
            Ok(value) => value,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_int_chr received a null out pointer")),
            );
        }
        // A negative value, a surrogate and a value over `0x10FFFF` name no
        // scalar value.
        let scalar = u32::try_from(code_point).ok().and_then(char::from_u32);
        let Some(scalar) = scalar else {
            return set_error(
                ctx,
                err::VALUE,
                RuntimeError::ValueError {
                    msg: format!("chr() arg out of range: {code_point}"),
                }
                .to_string(),
            );
        };
        match string_of(ctx, &scalar.to_string()) {
            Ok(box_) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// R65: `azro_status_t azro_int_hex(azro_thread_t* ctx, const azro_value_t* n, azro_value_t* out)`
/// (AZ-0342).
///
/// Writes to `*out`, on `AZ_OK` alone, the box `AZVK_STR` of a new managed
/// string holding `0x` and the lowercase hexadecimal of the magnitude of the
/// `int` box `*n`, a leading `-` for a negative value (`-0xff` for -255), built
/// as R57 builds its result; the handle is the caller's, released through R19
/// on every exit. A box of another kind is `AZ_ERR_TYPE` (8) with ``expected
/// int, got <type>``. A null `n` or `out` is `AZ_ERR_INTERNAL` (7). The service
/// allocates on the managed heap and may collect (M3).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `n` points to a box borrowed
/// for the call; `out` is a caller-owned 16-byte slot, written only on
/// `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_int_hex(
    ctx: *mut AzroThread,
    n: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_int_hex", || {
        let value = match int_of_box(ctx, "azro_int_hex", n) {
            Ok(value) => value,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_int_hex received a null out pointer")),
            );
        }
        let text = if value < 0 {
            format!("-0x{:x}", value.unsigned_abs())
        } else {
            format!("0x{:x}", value)
        };
        match string_of(ctx, &text) {
            Ok(box_) => {
                // SAFETY: `out` is the caller's 16-byte slot.
                unsafe { *out = box_ };
                err::OK
            }
            Err(code) => code,
        }
    })
}

/// The `int` of the box `*n` for R64 and R65, or the code of the refusal it
/// recorded: a null pointer, the all-zero box and a kind of the heap no box
/// carries are an internal error; a box of another kind is the type error
/// ``expected int, got <type>``, as R63 refuses a box of another kind.
fn int_of_box(ctx: *mut AzroThread, service: &str, n: *const AzroValue) -> Result<i64, i32> {
    // SAFETY: `n` is null or points to a box borrowed for the call.
    let Some(value) = (unsafe { n.as_ref() }) else {
        return Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!("{service} received no box")),
        ));
    };
    let kind = value.kind();
    match kind {
        kind::INT => Ok(value.payload as i64),
        kind if kind == kind::INVALID || kind >= kind::LIST_STORAGE => Err(set_error(
            ctx,
            err::INTERNAL,
            internal(format_args!(
                "{service} received an invalid box of kind {kind}"
            )),
        )),
        _ => {
            // SAFETY: `ctx` is a live thread state of this runtime.
            let ty = type_name_of(unsafe { &mut *ctx }, value);
            Err(set_error(
                ctx,
                err::TYPE,
                RuntimeError::TypeError {
                    msg: format!("expected int, got {ty}"),
                }
                .to_string(),
            ))
        }
    }
}

/// The managed string box of `text`, as R57 builds the name of a kind: built
/// on the managed heap and rooted in a new handle of the calling thread.
fn string_of(ctx: *mut AzroThread, text: &str) -> Result<AzroValue, i32> {
    // SAFETY: `ctx` is a live thread state of this runtime.
    let thread = unsafe { &mut *ctx };
    match heap::new_string(thread, text.as_bytes()) {
        Ok(string) => Ok(AzroValue {
            meta: u64::from(kind::STR) | ((text.len() as u64) << 8),
            payload: string.handle().bits(),
        }),
        Err(error) => Err(error.code()),
    }
}
