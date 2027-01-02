//! The methods of a string value (AZ-0171): R60 `upper`, R61 `split` and
//! R62 `find` on a thread bound to a heap, run by the hooks of the heap tests
//! — the recording of the corpus case line by line, the index in scalar
//! values, a separator at an end and absent, an empty string, the limits of
//! the two services that build, and a managed operand read through its
//! handle; the refusals need no heap and run in the process of the test
//! binary.

use crate::err;
use crate::{
    AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_int_chr, azro_int_hex, azro_str_find,
    azro_str_ord, azro_str_split, azro_str_upper, kind,
};

fn static_box(text: &[u8]) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
        payload: text.as_ptr() as u64,
    }
}

fn int_box(value: i64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INT),
        payload: value as u64,
    }
}

fn out_slot() -> AzroValue {
    AzroValue {
        meta: 0x1234,
        payload: 0x5678,
    }
}

/// A box of another kind is refused with a recorded text, never a panic: the
/// string, the separator and the part by the rule of the list and the dict
/// services, `expected str, got <type>`; a null pointer and a null `out` are
/// an internal error, and nothing is written.
#[test]
fn the_methods_of_a_string_refuse_a_box_of_another_kind_by_name() {
    let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    let int = int_box(7);
    let text = static_box(b"abc");
    let mut out = out_slot();
    // SAFETY: `ctx` is a live thread state; the operand is a borrowed box and
    // `out` the caller's slot.
    let status = unsafe { azro_str_upper(&mut ctx, &int, &mut out) };
    assert_eq!(
        (status, ctx.text.as_str()),
        (err::TYPE, "type error: expected str, got int")
    );
    assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    // SAFETY: as above; the pointer is null, which the service refuses.
    assert_eq!(
        unsafe { azro_str_upper(&mut ctx, std::ptr::null(), &mut out) },
        err::INTERNAL
    );
    assert_eq!(
        ctx.text,
        "internal error: azro_str_upper received no string box"
    );
    // SAFETY: as above; a separator of another kind, then a null separator.
    let status = unsafe { azro_str_split(&mut ctx, &text, &int, &mut out) };
    assert_eq!(
        (status, ctx.text.as_str()),
        (err::TYPE, "type error: expected str, got int")
    );
    assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    let status = unsafe { azro_str_split(&mut ctx, &text, std::ptr::null(), &mut out) };
    assert_eq!(
        (status, ctx.text.as_str()),
        (
            err::INTERNAL,
            "internal error: azro_str_split received no separator box"
        )
    );
    // SAFETY: as above; a null `out`.
    assert_eq!(
        unsafe { azro_str_split(&mut ctx, &text, &text, std::ptr::null_mut()) },
        err::INTERNAL
    );
    assert_eq!(
        ctx.text,
        "internal error: azro_str_split received a null out pointer"
    );
    let mut index = 5;
    // SAFETY: as above; a part of another kind, a null part, a null `out`.
    let status = unsafe { azro_str_find(&mut ctx, &text, &int, &mut index) };
    assert_eq!(
        (status, ctx.text.as_str(), index),
        (err::TYPE, "type error: expected str, got int", 5)
    );
    assert_eq!(
        unsafe { azro_str_find(&mut ctx, &text, std::ptr::null(), &mut index) },
        err::INTERNAL
    );
    assert_eq!(
        ctx.text,
        "internal error: azro_str_find received no needle box"
    );
    assert_eq!(
        unsafe { azro_str_find(&mut ctx, &text, &text, std::ptr::null_mut()) },
        err::INTERNAL
    );
    assert_eq!(
        ctx.text,
        "internal error: azro_str_find received a null out pointer"
    );
}

/// R60 to R62 on `"abc"`, `"héllo"` and a string built by R55, the recording
/// of the corpus case line by line; the two limits of a result (the error
/// 13) before anything is allocated.
#[cfg(all(unix, feature = "managed-heap"))]
pub(super) fn methods_scenario() {
    use crate::heap;
    use crate::{azro_rt_release_handle, azro_str_repeat};

    /// A thread bound as the mutator of a heap of 32 MiB: the source of the
    /// limit of `upper` is a string of 10 MB.
    fn thread() -> Box<AzroThread> {
        heap::initialize(32 * 1024 * 1024).expect("the heap starts");
        let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
        heap::bind(&mut ctx).expect("the thread binds");
        ctx
    }

    fn release(ctx: &mut AzroThread, string: &AzroValue) {
        // SAFETY: `ctx` is live and bound; the payload names a live slot.
        assert_eq!(
            unsafe { azro_rt_release_handle(ctx, string.payload) },
            err::OK,
            "{}",
            ctx.text
        );
    }

    /// The bytes of a string box through its (frame or global) handle.
    fn bytes_of(ctx: &mut AzroThread, string: &AzroValue) -> Vec<u8> {
        heap::with_string_handle(ctx, string.payload, <[u8]>::to_vec).expect("the string reads")
    }

    fn slots(ctx: &AzroThread) -> usize {
        ctx.roots().live_slots()
    }

    /// R60 on `s`, then the release of its handle.
    fn upper(ctx: &mut AzroThread, s: &AzroValue) -> (i32, Vec<u8>) {
        let before = slots(ctx);
        let mut out = out_slot();
        // SAFETY: `ctx` is live and bound; `s` is a box and `out` the caller's slot.
        let status = unsafe { azro_str_upper(ctx, s, &mut out) };
        if status != err::OK {
            assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
            return (status, Vec::new());
        }
        assert_eq!(out.kind(), kind::STR);
        assert_eq!(slots(ctx), before + 1, "R60 roots one handle");
        let bytes = bytes_of(ctx, &out);
        assert_eq!((out.meta >> 8) as usize, bytes.len());
        release(ctx, &out);
        assert_eq!(slots(ctx), before);
        (status, bytes)
    }

    /// R61 on `s` with the separator `separator`: the parts of its list, each
    /// a string box read through R25 under a new handle and released, then the
    /// release of the handle of the list.
    fn split(ctx: &mut AzroThread, s: &AzroValue, separator: &AzroValue) -> (i32, Vec<Vec<u8>>) {
        let before = slots(ctx);
        let mut out = out_slot();
        // SAFETY: as above.
        let status = unsafe { azro_str_split(ctx, s, separator, &mut out) };
        if status != err::OK {
            assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
            return (status, Vec::new());
        }
        assert_eq!(out.kind(), kind::LIST);
        assert_eq!(
            slots(ctx),
            before + 1,
            "R61 roots the handle of the list alone"
        );
        let mut count = 0u64;
        // SAFETY: as above.
        assert_eq!(
            unsafe { crate::azro_list_len(ctx, &out, &mut count) },
            err::OK
        );
        let mut parts = Vec::new();
        for index in 0..count as i64 {
            let mut part = out_slot();
            // SAFETY: as above.
            assert_eq!(
                unsafe { crate::azro_list_get(ctx, &out, index, &mut part) },
                err::OK
            );
            assert_eq!(part.kind(), kind::STR, "each part is a string box");
            let bytes = bytes_of(ctx, &part);
            assert_eq!((part.meta >> 8) as usize, bytes.len());
            release(ctx, &part);
            parts.push(bytes);
        }
        release(ctx, &out);
        assert_eq!(slots(ctx), before);
        (status, parts)
    }

    /// R62 on `s` with the part `needle`: the status and the index it wrote.
    fn find(ctx: &mut AzroThread, s: &AzroValue, needle: &AzroValue) -> (i32, i64) {
        let before = slots(ctx);
        let mut index = i64::MIN;
        // SAFETY: as above; `index` is the caller's slot.
        let status = unsafe { azro_str_find(ctx, s, needle, &mut index) };
        assert_eq!(slots(ctx), before, "R62 roots nothing");
        (status, index)
    }

    /// A string built by R55, its box kept: the caller releases it.
    fn repeat(ctx: &mut AzroThread, s: &AzroValue, count: i64) -> AzroValue {
        let mut out = out_slot();
        // SAFETY: as above.
        assert_eq!(unsafe { azro_str_repeat(ctx, s, count, &mut out) }, err::OK);
        out
    }

    let mut ctx = thread();
    // The recording of the corpus case `syntax_string_methods`: `? "abc".upper()`
    // prints `ABC`; `? "a,b,c".split(",")` prints `['a', 'b', 'c']`; `?
    // "abc".find("b")` prints `1`.
    let abc = static_box(b"abc");
    let comma = static_box(b",");
    let empty = static_box(b"");
    assert_eq!(upper(&mut ctx, &abc), (err::OK, b"ABC".to_vec()));
    assert_eq!(
        split(&mut ctx, &static_box(b"a,b,c"), &comma),
        (err::OK, vec![b"a".to_vec(), b"b".to_vec(), b"c".to_vec()])
    );
    assert_eq!(find(&mut ctx, &abc, &static_box(b"b")), (err::OK, 1));

    // `upper` maps the case of every scalar value: an accented letter, a
    // letter with its dot that loses it in the uppercase, a sharp s that
    // maps to two, a non-letter, the empty string.
    assert_eq!(
        upper(&mut ctx, &static_box(b"h\xc3\xa9llo d\xc3\xa9j\xc3\xa0")),
        (err::OK, b"H\xc3\x89LLO D\xc3\x89J\xc3\x80".to_vec())
    );
    assert_eq!(
        upper(&mut ctx, &static_box(b"i\xcc\x87 stra\xc3\x9fe 1")),
        (err::OK, b"I\xcc\x87 STRASSE 1".to_vec())
    );
    assert_eq!(upper(&mut ctx, &empty), (err::OK, Vec::new()));

    // `split`: a separator at each end, twice in a row, alone and absent;
    // the empty string; the unit the scalar value.
    let parts = |parts: &[&[u8]]| parts.iter().map(|part| part.to_vec()).collect::<Vec<_>>();
    assert_eq!(
        split(&mut ctx, &static_box(b",a"), &comma),
        (err::OK, parts(&[b"", b"a"]))
    );
    assert_eq!(
        split(&mut ctx, &static_box(b"a,"), &comma),
        (err::OK, parts(&[b"a", b""]))
    );
    assert_eq!(
        split(&mut ctx, &static_box(b","), &comma),
        (err::OK, parts(&[b"", b""]))
    );
    assert_eq!(
        split(&mut ctx, &static_box(b"a,,b"), &comma),
        (err::OK, parts(&[b"a", b"", b"b"]))
    );
    assert_eq!(split(&mut ctx, &abc, &comma), (err::OK, parts(&[b"abc"])));
    assert_eq!(split(&mut ctx, &empty, &comma), (err::OK, parts(&[b""])));
    assert_eq!(
        split(&mut ctx, &static_box(b"h\xc3\xa9llo"), &static_box(b"l")),
        (err::OK, parts(&[b"h\xc3\xa9", b"", b"o"]))
    );
    assert_eq!(
        split(&mut ctx, &static_box(b"a.b.c"), &static_box(b".")),
        (err::OK, parts(&[b"a", b"b", b"c"]))
    );
    // A separator longer than the string, and a multi-byte separator.
    assert_eq!(
        split(&mut ctx, &static_box(b"ab"), &static_box(b",,")),
        (err::OK, parts(&[b"ab"]))
    );
    assert_eq!(
        split(
            &mut ctx,
            &static_box(b"a\xc3\xa9\xc3\xa9b"),
            &static_box(b"\xc3\xa9\xc3\xa9")
        ),
        (err::OK, parts(&[b"a", b"b"]))
    );
    // An empty separator gives one part per scalar value, the `split("")` of
    // the retired interpreter.
    assert_eq!(
        split(&mut ctx, &static_box(b"h\xc3\xa9llo"), &empty),
        (err::OK, parts(&[b"h", b"\xc3\xa9", b"l", b"l", b"o"]))
    );
    assert_eq!(split(&mut ctx, &empty, &empty), (err::OK, Vec::new()));

    // `find` answers the first index in scalar values or -1: the empty part
    // is found at 0, in the empty string too; a part longer than the string
    // and a part past the end are absent.
    let hello = static_box(b"h\xc3\xa9llo");
    assert_eq!(find(&mut ctx, &hello, &static_box(b"l")), (err::OK, 2));
    assert_eq!(find(&mut ctx, &hello, &static_box(b"o")), (err::OK, 4));
    assert_eq!(find(&mut ctx, &hello, &static_box(b"llo")), (err::OK, 2));
    assert_eq!(find(&mut ctx, &hello, &static_box(b"z")), (err::OK, -1));
    assert_eq!(find(&mut ctx, &hello, &empty), (err::OK, 0));
    assert_eq!(
        find(&mut ctx, &hello, &static_box(b"h\xc3\xa9l")),
        (err::OK, 0)
    );
    assert_eq!(find(&mut ctx, &empty, &empty), (err::OK, 0));
    assert_eq!(find(&mut ctx, &empty, &static_box(b"a")), (err::OK, -1));
    assert_eq!(
        find(&mut ctx, &hello, &static_box(b"h\xc3\xa9llo!")),
        (err::OK, -1)
    );
    assert_eq!(find(&mut ctx, &abc, &static_box(b"abc")), (err::OK, 0));
    assert_eq!(find(&mut ctx, &abc, &static_box(b"c")), (err::OK, 2));
    assert_eq!(find(&mut ctx, &abc, &static_box(b"cd")), (err::OK, -1));
    assert_eq!(
        find(&mut ctx, &static_box(b"abca"), &static_box(b"a")),
        (err::OK, 0)
    );

    // A managed operand, a managed separator and a managed part, built by
    // R55 and read through their handles (M2): under the hook every
    // allocation runs a pause, and R61 reads its string again before each
    // of its parts.
    let built = repeat(&mut ctx, &static_box(b"a,ba,b"), 1);
    let sharp = repeat(&mut ctx, &static_box(b"\xc3\x9f"), 1);
    let separators = repeat(&mut ctx, &comma, 1);
    assert_eq!(upper(&mut ctx, &built), (err::OK, b"A,BA,B".to_vec()));
    assert_eq!(upper(&mut ctx, &sharp), (err::OK, b"SS".to_vec()));
    assert_eq!(
        split(&mut ctx, &built, &separators),
        (err::OK, parts(&[b"a", b"ba", b"b"]))
    );
    assert_eq!(
        split(&mut ctx, &static_box(b"a,b\xc3\x9f,c"), &sharp),
        (err::OK, parts(&[b"a,b", b",c"]))
    );
    assert_eq!(
        split(&mut ctx, &sharp, &static_box(b"S")),
        (err::OK, parts(&[b"\xc3\x9f"]))
    );
    assert_eq!(find(&mut ctx, &built, &separators), (err::OK, 1));
    assert_eq!(find(&mut ctx, &built, &sharp), (err::OK, -1));
    assert_eq!(
        find(&mut ctx, &static_box(b"a\xc3\x9fb"), &sharp),
        (err::OK, 1)
    );
    assert_eq!(find(&mut ctx, &sharp, &sharp), (err::OK, 0));
    release(&mut ctx, &built);
    release(&mut ctx, &sharp);
    release(&mut ctx, &separators);
    assert_eq!(slots(&ctx), 0);

    // The limit of `upper` (the error 13) before anything is allocated: a
    // string of 5,000,001 sharp s maps to 10,000,002 scalar values, over
    // the limit of a string; the source stays rooted and alone.
    let source = repeat(&mut ctx, &static_box(b"\xc3\x9f"), 5_000_001);
    assert_eq!(slots(&ctx), 1);
    assert_eq!(upper(&mut ctx, &source), (err::SIZE_LIMIT, Vec::new()));
    assert_eq!(ctx.text, "size limit exceeded: 10000000");
    assert_eq!(slots(&ctx), 1, "the limit roots nothing");
    release(&mut ctx, &source);
    // The limit of `split`: 1,000,001 commas give 1,000,002 parts, over the
    // limit of a list.
    let commas = repeat(&mut ctx, &comma, 1_000_001);
    assert_eq!(
        split(&mut ctx, &commas, &comma),
        (err::SIZE_LIMIT, Vec::new())
    );
    assert_eq!(ctx.text, "size limit exceeded: 1000000");
    assert_eq!(slots(&ctx), 1, "the limit roots nothing");
    release(&mut ctx, &commas);
    assert_eq!(slots(&ctx), 0);
}

/// R63 (AZ-0325): the code point of the first scalar value, the calls of the
/// recording of `string_escape_forms` line by line; an empty string is the
/// error 17 of `s[0]` on an empty string; a box of another kind is refused by
/// name; a null `out` is an internal error, and nothing is written then.
#[test]
fn the_code_point_of_the_first_scalar_value_is_recorded() {
    let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    let mut code = i64::MIN;
    let ord = |ctx: &mut AzroThread, text: &[u8], code: &mut i64| {
        // SAFETY: `ctx` is a live thread state; the operand is a borrowed box
        // and `code` the caller's slot.
        unsafe { azro_str_ord(ctx, &static_box(text), code) }
    };
    for (text, expected) in [
        (&b"\x08"[..], 8),
        (&b"\x0c"[..], 12),
        (&b"\x0b"[..], 11),
        (&b"\x00"[..], 0),
        (&b"\x7F"[..], 127),
        ("\u{FF}".as_bytes(), 255),
        ("\u{FFFF}".as_bytes(), 65_535),
        ("\u{10FFFF}".as_bytes(), 1_114_111),
        ("\u{E9}".as_bytes(), 233),
        ("A\u{E9}b".as_bytes(), 65),
        ("\u{41}B".as_bytes(), 65),
        ("Ada \u{E9}".as_bytes(), 65),
    ] {
        assert_eq!(ord(&mut ctx, text, &mut code), err::OK, "{text:?}");
        assert_eq!(code, expected, "{text:?}");
    }
    assert_eq!(ord(&mut ctx, b"", &mut code), err::INDEX);
    assert!(
        ctx.text.ends_with("index out of range: 0, length 0"),
        "{}",
        ctx.text
    );
    let int = int_box(7);
    // SAFETY: as above.
    assert_eq!(
        unsafe { azro_str_ord(&mut ctx, &int, &mut code) },
        err::TYPE
    );
    assert_eq!(ctx.text, "type error: expected str, got int");
    // SAFETY: as above; `out` is null, which the service refuses.
    assert_eq!(
        unsafe { azro_str_ord(&mut ctx, &static_box(b"abc"), std::ptr::null_mut()) },
        err::INTERNAL
    );
}

/// R64 and R65 (AZ-0342) need no heap for what they refuse: a box of another
/// kind is the type error `expected int, got <type>`, a code point outside
/// `0..=0x10FFFF` or a surrogate is the value error of the retired interpreter
/// with the code point as given, a null pointer, the all-zero box and a null
/// `out` are an internal error, and nothing is written in any case.
#[test]
fn a_code_point_and_an_int_refuse_a_box_of_another_kind_and_a_code_point_out_of_range() {
    let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    let mut out = out_slot();
    let bool_ = AzroValue {
        meta: u64::from(kind::BOOL),
        payload: 1,
    };
    for service in [azro_int_chr, azro_int_hex] {
        for (other, expected) in [
            (static_box(b"65"), "expected int, got str"),
            (bool_, "expected int, got bool"),
        ] {
            // SAFETY: `ctx` is a live thread state; the operand is a borrowed
            // box and `out` the caller's slot.
            assert_eq!(
                (
                    unsafe { service(&mut ctx, &other, &mut out) },
                    ctx.text.as_str()
                ),
                (err::TYPE, format!("type error: {expected}").as_str()),
                "{expected}"
            );
            assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
        }
        // SAFETY: as above; the pointer is null, the box is the all-zero box,
        // and `out` is null: three internal errors.
        assert_eq!(
            unsafe { service(&mut ctx, std::ptr::null(), &mut out) },
            err::INTERNAL
        );
        let zero = AzroValue {
            meta: 0,
            payload: 0,
        };
        assert_eq!(unsafe { service(&mut ctx, &zero, &mut out) }, err::INTERNAL);
        assert_eq!(
            unsafe { service(&mut ctx, &int_box(1), std::ptr::null_mut()) },
            err::INTERNAL
        );
        assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    }
    for (code_point, expected) in [
        (-1, "chr() arg out of range: -1"),
        (1_114_112, "chr() arg out of range: 1114112"),
        (55_296, "chr() arg out of range: 55296"),
        (57_343, "chr() arg out of range: 57343"),
        (i64::MAX, "chr() arg out of range: 9223372036854775807"),
    ] {
        // SAFETY: `ctx` is a live thread state; the operand is a borrowed box
        // and `out` the caller's slot.
        assert_eq!(
            (
                unsafe { azro_int_chr(&mut ctx, &int_box(code_point), &mut out) },
                ctx.text.as_str()
            ),
            (err::VALUE, format!("value error: {expected}").as_str()),
            "{code_point}"
        );
        assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    }
}

/// R64 and R65 on a thread bound to the managed heap: the UTF-8 encoding of
/// an ASCII, a two-, a three- and a four-byte code point, and `0x` with the
/// lowercase hexadecimal of the magnitude, negative with a leading `-`; each
/// result is a managed string box rooted once, carrying its length, and the
/// release of its handle roots nothing.
#[cfg(all(unix, feature = "managed-heap"))]
#[test]
fn the_utf8_encoding_of_a_code_point_and_the_hexadecimal_of_an_int_are_built() {
    use crate::heap;

    /// A thread bound as the mutator of the heap of the process, which
    /// starts once.
    fn bound() -> Box<AzroThread> {
        static STARTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        assert!(
            *STARTED.get_or_init(|| heap::initialize(8 * 1024 * 1024).is_ok()),
            "the heap starts"
        );
        let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
        heap::bind(&mut ctx).expect("the thread binds");
        ctx
    }

    /// The service on the box of `value`, its bytes, then the release.
    fn built(
        ctx: &mut AzroThread,
        service: unsafe extern "C" fn(*mut AzroThread, *const AzroValue, *mut AzroValue) -> i32,
        value: i64,
    ) -> Vec<u8> {
        let before = ctx.roots().live_slots();
        let mut out = out_slot();
        // SAFETY: `ctx` is live and bound; the operand is a box and `out` ours.
        let status = unsafe { service(ctx, &int_box(value), &mut out) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(out.kind(), kind::STR, "a managed string box");
        assert_eq!(ctx.roots().live_slots(), before + 1, "one handle is rooted");
        let bytes =
            heap::with_string_handle(ctx, out.payload, <[u8]>::to_vec).expect("the string reads");
        assert_eq!(
            (out.meta >> 8) as usize,
            bytes.len(),
            "the box carries its length"
        );
        // SAFETY: `ctx` is live and bound; the payload names a live slot.
        assert_eq!(
            unsafe { crate::azro_rt_release_handle(ctx, out.payload) },
            err::OK,
            "{}",
            ctx.text
        );
        assert_eq!(
            ctx.roots().live_slots(),
            before,
            "the release roots nothing"
        );
        bytes
    }

    let mut ctx = bound();
    for (code_point, expected) in [
        (0, &b"\x00"[..]),
        (65, b"A"),
        (127, b"\x7F"),
        (233, "\u{E9}".as_bytes()),
        (0x7FF, "\u{7FF}".as_bytes()),
        (0x20AC, "\u{20AC}".as_bytes()),
        (65_535, "\u{FFFF}".as_bytes()),
        (65_536, "\u{10000}".as_bytes()),
        (0x10FFFF, "\u{10FFFF}".as_bytes()),
    ] {
        assert_eq!(
            built(&mut ctx, azro_int_chr, code_point),
            expected,
            "{code_point}"
        );
    }
    for (value, expected) in [
        (0, &b"0x0"[..]),
        (9, b"0x9"),
        (10, b"0xa"),
        (255, b"0xff"),
        (4096, b"0x1000"),
        (i64::MAX, b"0x7fffffffffffffff"),
        (-1, b"-0x1"),
        (-255, b"-0xff"),
        (i64::MIN, b"-0x8000000000000000"),
    ] {
        assert_eq!(built(&mut ctx, azro_int_hex, value), expected, "{value}");
    }
}
