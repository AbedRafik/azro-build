//! The services of a string (AZ-0164): R52 to R55 on a thread bound to a
//! heap, run by the hooks of the heap tests; the refusals need no heap and run
//! in the process of the test binary.

use crate::err;
use crate::{AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_str_get, azro_str_len, kind};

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
/// rule of the list and the dict services for R52, R53 and R55, the text of
/// the retired interpreter for `len` (R54); a null pointer, the all-zero box
/// and a kind of the heap are an internal error, and nothing is written.
#[test]
fn the_string_services_refuse_a_box_of_another_kind_by_name() {
    let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    let int = int_box(7);
    let invalid = AzroValue {
        meta: 0,
        payload: 0,
    };
    let storage = AzroValue {
        meta: u64::from(kind::LIST_STORAGE),
        payload: 1,
    };
    for (operand, text) in [
        (&int, "type error: expected str, got int"),
        (
            &invalid,
            "internal error: azro_str_get received an invalid box of kind 0",
        ),
        (
            &storage,
            "internal error: azro_str_get received an invalid box of kind 24",
        ),
    ] {
        let mut out = out_slot();
        // SAFETY: `ctx` is a live thread state; the operand is a borrowed box
        // and `out` the caller's slot.
        let status = unsafe { azro_str_get(&mut ctx, operand, 0, &mut out) };
        assert_eq!(
            (status, ctx.text.as_str()),
            (
                if text.starts_with("type error") {
                    err::TYPE
                } else {
                    err::INTERNAL
                },
                text
            )
        );
        assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    }
    let mut out = out_slot();
    // SAFETY: as above; the pointer is null, which the service refuses.
    assert_eq!(
        unsafe { azro_str_len(&mut ctx, std::ptr::null(), &mut out) },
        err::INTERNAL
    );
    assert_eq!(
        ctx.text,
        "internal error: azro_str_len received no string box"
    );
    assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
    // SAFETY: as above.
    let status = unsafe { azro_str_len(&mut ctx, &int, &mut out) };
    assert_eq!(
        (status, ctx.text.as_str()),
        (err::TYPE, "type error: object of type int has no len")
    );
    assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
}

/// R52 to R55 on `"héllo"`, the recordings of `slice_string`, and a string
/// built by R53 and one built by R55 rooted by a global slot alone across a
/// pause.
#[cfg(all(unix, feature = "managed-heap"))]
pub(super) fn services_scenario() {
    use crate::heap;
    use crate::{azro_rt_global_register, azro_rt_release_handle, azro_str_repeat, azro_str_slice};

    /// A thread bound as the mutator of a heap of 8 MiB.
    fn thread() -> Box<AzroThread> {
        heap::initialize(8 * 1024 * 1024).expect("the heap starts");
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

    /// R52 on `s`, then the release of its handle.
    fn get(ctx: &mut AzroThread, s: &AzroValue, index: i64) -> (i32, Vec<u8>) {
        let before = ctx.roots().live_slots();
        let mut out = out_slot();
        // SAFETY: `ctx` is live and bound; `s` is a box and `out` the caller's slot.
        let status = unsafe { azro_str_get(ctx, s, index, &mut out) };
        if status != err::OK {
            assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
            return (status, Vec::new());
        }
        assert_eq!(out.kind(), kind::STR);
        assert_eq!((out.meta >> 8) as usize, bytes_of(ctx, &out).len());
        assert_eq!(ctx.roots().live_slots(), before + 1, "R52 roots one handle");
        release(ctx, &out);
        assert_eq!(ctx.roots().live_slots(), before);
        (status, {
            let mut again = out_slot();
            // SAFETY: as above.
            assert_eq!(unsafe { azro_str_get(ctx, s, index, &mut again) }, err::OK);
            let bytes = bytes_of(ctx, &again);
            release(ctx, &again);
            bytes
        })
    }

    /// R53 on `s`, then the release of its handle.
    fn slice(ctx: &mut AzroThread, s: &AzroValue, start: i64, stop: i64, step: i64) -> Vec<u8> {
        let before = ctx.roots().live_slots();
        let mut out = out_slot();
        // SAFETY: as above.
        let status = unsafe { azro_str_slice(ctx, s, start, stop, step, &mut out) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(out.kind(), kind::STR);
        let bytes = bytes_of(ctx, &out);
        assert_eq!((out.meta >> 8) as usize, bytes.len());
        assert_eq!(ctx.roots().live_slots(), before + 1, "R53 roots one handle");
        release(ctx, &out);
        assert_eq!(ctx.roots().live_slots(), before);
        bytes
    }

    /// R55 on `s`, its box kept: the caller releases it.
    fn repeat(ctx: &mut AzroThread, s: &AzroValue, count: i64) -> AzroValue {
        let before = ctx.roots().live_slots();
        let mut out = out_slot();
        // SAFETY: as above.
        let status = unsafe { azro_str_repeat(ctx, s, count, &mut out) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(out.kind(), kind::STR);
        assert_eq!(ctx.roots().live_slots(), before + 1, "R55 roots one handle");
        out
    }

    let mut ctx = thread();
    let text = static_box(b"h\xc3\xa9llo");
    let length = |ctx: &mut AzroThread, s: &AzroValue| {
        let before = ctx.roots().live_slots();
        let mut out = out_slot();
        // SAFETY: as above.
        let status = unsafe { azro_str_len(ctx, s, &mut out) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(out.kind(), kind::INT);
        assert_eq!(ctx.roots().live_slots(), before, "R54 roots nothing");
        out.payload as i64
    };
    assert_eq!(length(&mut ctx, &text), 5);
    // The index from the start and from the end, the unit the scalar value.
    for (index, scalar) in [
        (0, &b"h"[..]),
        (1, &b"\xc3\xa9"[..]),
        (4, &b"o"[..]),
        (-1, &b"o"[..]),
        (-5, &b"h"[..]),
    ] {
        let (status, bytes) = get(&mut ctx, &text, index);
        assert_eq!((status, bytes.as_slice()), (err::OK, scalar));
    }
    // The error 17, with the index as written and the count of scalar values.
    for (index, message) in [
        (5, "index out of range: 5, length 5"),
        (-6, "index out of range: -6, length 5"),
    ] {
        let (status, _) = get(&mut ctx, &text, index);
        assert_eq!(status, err::INDEX);
        assert_eq!(ctx.text, message);
    }
    // The recordings of `slice_string`: `s[1:3]`, `s[-3:]`, `s[::-1]`.
    assert_eq!(slice(&mut ctx, &text, 1, 3, 1), b"\xc3\xa9l");
    assert_eq!(slice(&mut ctx, &text, 2, 5, 1), b"llo");
    assert_eq!(slice(&mut ctx, &text, 4, -1, -1), b"oll\xc3\xa9h");
    // The omitted bounds and the clamping: the whole, every other one, a
    // backwards walk from 4 down to 2 included, and bounds out of range.
    assert_eq!(slice(&mut ctx, &text, 0, 5, 1), b"h\xc3\xa9llo");
    assert_eq!(slice(&mut ctx, &text, 0, 5, 2), b"hlo");
    assert_eq!(slice(&mut ctx, &text, 4, 1, -1), b"oll");
    assert_eq!(slice(&mut ctx, &text, 10, 20, 1), b"");
    assert_eq!(slice(&mut ctx, &text, -1, -1, -1), b"");
    assert_eq!(slice(&mut ctx, &text, 0, 0, 1), b"");
    // A step of zero is refused, never looped on.
    let mut out = out_slot();
    // SAFETY: `ctx` is live and bound; `text` is a box and `out` the caller's slot.
    assert_eq!(
        unsafe { azro_str_slice(&mut *ctx, &text, 0, 5, 0, &mut out) },
        err::VALUE
    );
    assert_eq!(ctx.text, "value error: slice step cannot be zero");
    assert_eq!(
        ctx.roots().live_slots(),
        0,
        "the step of zero roots nothing"
    );
    // The repetition, with a negative count and an empty operand.
    let twice = repeat(&mut ctx, &static_box(b"\xc3\xa9"), 2);
    assert_eq!(bytes_of(&mut ctx, &twice), b"\xc3\xa9\xc3\xa9");
    release(&mut ctx, &twice);
    let thrice = repeat(&mut ctx, &static_box(b"ab"), 3);
    assert_eq!(bytes_of(&mut ctx, &thrice), b"ababab");
    assert_eq!(length(&mut ctx, &thrice), 6);
    // A managed operand: the services read it through its handle (M2).
    assert_eq!(slice(&mut ctx, &thrice, 1, 5, 2), b"bb");
    let (status, bytes) = get(&mut ctx, &thrice, 2);
    assert_eq!((status, bytes.as_slice()), (err::OK, &b"a"[..]));
    let empty = repeat(&mut ctx, &static_box(b"ab"), -5);
    assert_eq!(bytes_of(&mut ctx, &empty), b"");
    release(&mut ctx, &empty);
    let none = repeat(&mut ctx, &static_box(b""), i64::MAX);
    assert_eq!(bytes_of(&mut ctx, &none), b"");
    release(&mut ctx, &none);
    // A result over the limit is the error 13 before anything is allocated.
    let mut out = out_slot();
    // SAFETY: as above.
    assert_eq!(
        unsafe { azro_str_repeat(&mut *ctx, &static_box(b"ab"), 6_000_000, &mut out) },
        err::SIZE_LIMIT
    );
    assert_eq!(ctx.text, "size limit exceeded: 10000000");
    assert_eq!(
        ctx.roots().live_slots(),
        1,
        "the repetition of `ababab` stays"
    );
    // A string built by R53 and one built by R55, rooted by a global slot
    // alone across a pause, read back through it and by the services.
    let reversed = {
        let mut out = out_slot();
        // SAFETY: as above.
        assert_eq!(
            unsafe { azro_str_slice(&mut *ctx, &text, 4, -1, -1, &mut out) },
            err::OK
        );
        out
    };
    let mut reversed_global = 0u64;
    let mut thrice_global = 0u64;
    // SAFETY: `ctx` is live and bound; the handle names a live slot.
    assert_eq!(
        unsafe { azro_rt_global_register(&mut *ctx, reversed.payload, &mut reversed_global) },
        err::OK,
        "{}",
        ctx.text
    );
    release(&mut ctx, &reversed);
    // SAFETY: as above.
    assert_eq!(
        unsafe { azro_rt_global_register(&mut *ctx, thrice.payload, &mut thrice_global) },
        err::OK,
        "{}",
        ctx.text
    );
    release(&mut ctx, &thrice);
    assert_eq!(ctx.roots().live_slots(), 0);
    let binding = AzroValue {
        meta: reversed.meta,
        payload: reversed_global,
    };
    let repeated = AzroValue {
        meta: thrice.meta,
        payload: thrice_global,
    };
    let before = heap::global_load(&mut ctx, reversed_global).expect("the reference");
    assert!(heap::collect(&mut ctx).expect("the collection runs"));
    let after = heap::global_load(&mut ctx, reversed_global).expect("the reference");
    assert_ne!(before, after, "the string is moved by the pause");
    assert!(heap::is_live(after));
    assert_eq!(bytes_of(&mut ctx, &binding), b"oll\xc3\xa9h");
    assert_eq!(length(&mut ctx, &binding), 5);
    let (status, bytes) = get(&mut ctx, &binding, 1);
    assert_eq!((status, bytes.as_slice()), (err::OK, &b"l"[..]));
    assert_eq!(bytes_of(&mut ctx, &repeated), b"ababab");
    assert_eq!(length(&mut ctx, &repeated), 6);
    // The slot of the pending error keeps the error 13 of the refusal above:
    // a successful service clears nothing.
    assert_eq!(ctx.pending_error, err::SIZE_LIMIT);
    heap::global_release(&mut ctx, reversed_global).expect("the release");
    heap::global_release(&mut ctx, thrice_global).expect("the release");
}
