//! The conversions of the built-ins (R57 to R59, AZ-0165): the name of every
//! kind as the retired interpreter spelled it, the parse of a string to an
//! `int` or a `float` with the texts of the interpreter for a text that names
//! no number, and the refusal of a box of a kind the conversion does not take.

use crate::heap;
use crate::{
    AzroFnDesc, AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_rt_release_handle,
    azro_str_concat, azro_str_parse_float, azro_str_parse_int, azro_type_name, err, kind,
};

fn thread() -> Box<AzroThread> {
    heap::initialize(8 * 1024 * 1024).expect("the heap starts");
    let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
    heap::bind(&mut ctx).expect("the thread binds");
    ctx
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

fn bool_box(value: bool) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::BOOL),
        payload: u64::from(value),
    }
}

fn none_box() -> AzroValue {
    AzroValue {
        meta: u64::from(kind::NONE),
        payload: 0,
    }
}

fn static_box(text: &[u8]) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
        payload: text.as_ptr() as u64,
    }
}

fn zero() -> AzroValue {
    AzroValue {
        meta: 0,
        payload: 0,
    }
}

fn managed_box(ctx: &mut AzroThread, a: &[u8], b: &[u8]) -> AzroValue {
    let mut text = zero();
    // SAFETY: `ctx` is live and bound; the literals are static and `text` is ours.
    let status = unsafe { azro_str_concat(&mut *ctx, &static_box(a), &static_box(b), &mut text) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    text
}

fn release(ctx: &mut AzroThread, handle: u64) {
    // SAFETY: `ctx` is live and bound; the handle names a live slot of it.
    assert_eq!(
        unsafe { azro_rt_release_handle(&mut *ctx, handle) },
        err::OK,
        "{}",
        ctx.text
    );
}

/// A list box of no element, built through R23 and rooted until released.
fn list_box(ctx: &mut AzroThread) -> AzroValue {
    let mut list = zero();
    // SAFETY: `ctx` is live and bound; `list` is ours.
    let status = unsafe { azro_list_new(&mut *ctx, 0, std::ptr::null(), &mut list) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    list
}

/// A tuple box of no element, built through R45 and rooted until released.
fn tuple_box(ctx: &mut AzroThread) -> AzroValue {
    let mut tuple = zero();
    // SAFETY: `ctx` is live and bound; `tuple` is ours.
    let status = unsafe { azro_tuple_new(&mut *ctx, 0, std::ptr::null(), &mut tuple) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    tuple
}

/// A dict box of no entry, built through R28 and rooted until released.
fn dict_box(ctx: &mut AzroThread) -> AzroValue {
    let mut dict = zero();
    // SAFETY: `ctx` is live and bound; `dict` is ours.
    let status =
        unsafe { azro_dict_new(&mut *ctx, 0, std::ptr::null(), std::ptr::null(), &mut dict) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    dict
}

/// R57 on `value`: the text of the managed string it answers; its handle is
/// released, so the thread roots nothing after the read.
fn name_of(ctx: &mut AzroThread, value: &AzroValue) -> String {
    let before = ctx.roots().live_slots();
    let mut out = zero();
    // SAFETY: `ctx` is live and bound; `value` is a live box and `out` is ours.
    let status = unsafe { azro_type_name(&mut *ctx, value, &mut out) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(out.kind(), kind::STR, "a managed string box");
    assert_eq!(
        ctx.roots().live_slots(),
        before + 1,
        "R57 roots its string once"
    );
    let name = heap::with_string_handle(ctx, out.payload, |bytes| {
        String::from_utf8_lossy(bytes).into_owned()
    })
    .expect("the name reads");
    assert_eq!(
        (out.meta >> 8) as usize,
        name.len(),
        "the box carries its length"
    );
    release(ctx, out.payload);
    assert_eq!(ctx.roots().live_slots(), before);
    name
}

/// R58 on `value`: the status and the `int` it answers.
fn int_of(ctx: &mut AzroThread, value: &AzroValue) -> (i32, i64) {
    let mut out = zero();
    // SAFETY: `ctx` is live and bound; `value` is a live box and `out` is ours.
    let status = unsafe { azro_str_parse_int(&mut *ctx, value, &mut out) };
    if status == err::OK {
        assert_eq!(out.kind(), kind::INT);
    }
    (status, out.payload as i64)
}

/// R59 on `value`: the status and the `float` it answers.
fn float_of(ctx: &mut AzroThread, value: &AzroValue) -> (i32, f64) {
    let mut out = zero();
    // SAFETY: `ctx` is live and bound; `value` is a live box and `out` is ours.
    let status = unsafe { azro_str_parse_float(&mut *ctx, value, &mut out) };
    if status == err::OK {
        assert_eq!(out.kind(), kind::FLOAT);
    }
    (status, f64::from_bits(out.payload))
}

/// The names of every kind, as the retired interpreter spelled them.
pub(super) fn names_scenario() {
    let mut ctx = thread();
    assert_eq!(name_of(&mut ctx, &int_box(7)), "int");
    assert_eq!(name_of(&mut ctx, &float_box(1.5)), "float");
    assert_eq!(name_of(&mut ctx, &bool_box(true)), "bool");
    assert_eq!(name_of(&mut ctx, &static_box(b"a")), "str");
    let managed = managed_box(&mut ctx, b"a", b"b");
    assert_eq!(name_of(&mut ctx, &managed), "str");
    release(&mut ctx, managed.payload);
    assert_eq!(name_of(&mut ctx, &none_box()), "NoneType");
    let list = list_box(&mut ctx);
    assert_eq!(name_of(&mut ctx, &list), "list");
    release(&mut ctx, list.payload);
    let dict = dict_box(&mut ctx);
    assert_eq!(name_of(&mut ctx, &dict), "dict");
    release(&mut ctx, dict.payload);
    let tuple = tuple_box(&mut ctx);
    assert_eq!(name_of(&mut ctx, &tuple), "tuple");
    release(&mut ctx, tuple.payload);
    let descriptor = AzroFnDesc {
        name: b"twice".as_ptr(),
        name_len: 5,
        param_count: 0,
        params: std::ptr::null(),
        entry: None,
        env: std::ptr::null_mut(),
        print_name: std::ptr::null(),
        print_name_len: 0,
    };
    let address = (&descriptor as *const AzroFnDesc) as u64;
    let function = AzroValue {
        meta: u64::from(kind::FUNCTION),
        payload: address,
    };
    assert_eq!(name_of(&mut ctx, &function), "function twice");
    let native = AzroValue {
        meta: u64::from(kind::NATIVE_FUNCTION),
        payload: address,
    };
    assert_eq!(name_of(&mut ctx, &native), "builtin_function twice");
    assert_eq!(ctx.pending_error, err::OK);
    assert_eq!(ctx.roots().live_slots(), 0);
}

/// The two parses: the trim, an empty text as 0, the truncation of a `float`,
/// the texts of the refusals, and the refusal of a box of another kind.
pub(super) fn parse_scenario() {
    let mut ctx = thread();
    for (text, expected) in [
        (&b"12"[..], 12),
        (&b" 7 "[..], 7),
        (&b""[..], 0),
        (&b"-3"[..], -3),
        (&b"1.9"[..], 1),
        (&b"-2.7"[..], -2),
        (&b"1e3"[..], 1000),
    ] {
        assert_eq!(int_of(&mut ctx, &static_box(text)), (err::OK, expected));
    }
    let managed = managed_box(&mut ctx, b"1", b"2");
    assert_eq!(int_of(&mut ctx, &managed), (err::OK, 12));
    release(&mut ctx, managed.payload);
    assert_eq!(int_of(&mut ctx, &float_box(1.9)), (err::OK, 1));
    assert_eq!(int_of(&mut ctx, &int_box(5)), (err::OK, 5));
    assert_eq!(int_of(&mut ctx, &bool_box(true)), (err::OK, 1));
    for (text, expected) in [
        (&b"1.5"[..], 1.5),
        (&b" 2.5e1 "[..], 25.0),
        (&b"-0.5"[..], -0.5),
    ] {
        assert_eq!(float_of(&mut ctx, &static_box(text)), (err::OK, expected));
    }
    let managed = managed_box(&mut ctx, b"0.", b"25");
    assert_eq!(float_of(&mut ctx, &managed), (err::OK, 0.25));
    release(&mut ctx, managed.payload);
    assert_eq!(float_of(&mut ctx, &int_box(7)), (err::OK, 7.0));
    assert_eq!(float_of(&mut ctx, &bool_box(false)), (err::OK, 0.0));
    // A text that names no number: the code 8 and the text of the retired
    // interpreter, with the text as given; the slot is not written.
    let list = list_box(&mut ctx);
    macro_rules! refused {
        ($status:expr, $text:literal) => {{
            let status = $status;
            assert_eq!(status.0, err::TYPE);
            assert_eq!(ctx.pending_error, err::TYPE);
            assert_eq!(ctx.text, format!("type error: {}", $text));
        }};
    }
    refused!(
        int_of(&mut ctx, &static_box(b"abc")),
        "invalid literal for int: 'abc'"
    );
    refused!(
        int_of(&mut ctx, &static_box(b" ab ")),
        "invalid literal for int: ' ab '"
    );
    refused!(
        float_of(&mut ctx, &static_box(b"")),
        "invalid literal for float: ''"
    );
    refused!(
        float_of(&mut ctx, &static_box(b"x")),
        "invalid literal for float: 'x'"
    );
    let mut out = AzroValue {
        meta: 7,
        payload: 9,
    };
    // SAFETY: `ctx` is live and bound; `list` is a live box and `out` is ours.
    assert_eq!(
        unsafe { azro_str_parse_int(&mut *ctx, &list, &mut out) },
        err::TYPE
    );
    assert_eq!(ctx.text, "type error: cannot convert list to int");
    assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
    // SAFETY: as above.
    assert_eq!(
        unsafe { azro_str_parse_float(&mut *ctx, &none_box(), &mut out) },
        err::TYPE
    );
    assert_eq!(ctx.text, "type error: cannot convert NoneType to float");
    assert_eq!((out.meta, out.payload), (7, 9));
    // SAFETY: as above; a null operand is an internal error, never a panic.
    assert_eq!(
        unsafe { azro_str_parse_int(&mut *ctx, std::ptr::null(), &mut out) },
        err::INTERNAL
    );
    release(&mut ctx, list.payload);
    assert_eq!(ctx.roots().live_slots(), 0, "a parse roots nothing");
}

use crate::{azro_dict_new, azro_list_new, azro_tuple_new};
