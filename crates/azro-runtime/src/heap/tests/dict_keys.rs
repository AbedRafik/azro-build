//! The snapshot of the keys of a dict (R56, AZ-0165): a dict built at run
//! time answers a new list of its keys in the order of its entries; a key
//! that carries a handle comes back under a handle of its own; a key stored
//! after the snapshot does not enter it; keys that are strings built at run
//! time read back after a pause, the dict that held them being gone; a box
//! of another kind is refused.

use crate::heap;
use crate::{
    AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_dict_keys, azro_dict_len, azro_dict_new,
    azro_dict_set, azro_list_get, azro_list_len, azro_rt_release_handle, azro_str_concat, err,
    kind,
};

/// A thread bound as the mutator of a heap of 8 MiB.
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

/// A dict of the pairs (static key, int value), built through R28.
fn dict_of(ctx: &mut AzroThread, pairs: &[(&[u8], i64)]) -> AzroValue {
    let keys: Vec<AzroValue> = pairs.iter().map(|(text, _)| static_box(text)).collect();
    let values: Vec<AzroValue> = pairs.iter().map(|(_, value)| int_box(*value)).collect();
    let mut dict = zero();
    // SAFETY: `ctx` is live and bound; the boxes are local and `dict` is ours.
    let status = unsafe {
        azro_dict_new(
            &mut *ctx,
            pairs.len() as u64,
            keys.as_ptr(),
            values.as_ptr(),
            &mut dict,
        )
    };
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(dict.kind(), kind::DICT);
    dict
}

/// A managed string `a` followed by `b`, built through R18: a box `AZVK_STR`
/// carrying a handle the caller releases.
fn concat(ctx: &mut AzroThread, a: &[u8], b: &[u8]) -> AzroValue {
    let mut text = zero();
    // SAFETY: `ctx` is live and bound; the literals are static and `text` is ours.
    let status = unsafe { azro_str_concat(&mut *ctx, &static_box(a), &static_box(b), &mut text) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(text.kind(), kind::STR);
    text
}

/// R56 on `dict`: the status, the box it answers and the length of the list.
fn keys_of(ctx: &mut AzroThread, dict: &AzroValue) -> (i32, AzroValue, u64) {
    let mut keys = zero();
    // SAFETY: `ctx` is live and bound; `dict` is a live box and `keys` is ours.
    let status = unsafe { azro_dict_keys(&mut *ctx, dict, &mut keys) };
    if status != err::OK {
        return (status, keys, 0);
    }
    let mut len = 0u64;
    // SAFETY: `ctx` is live and bound; `keys` is a live list box.
    let read = unsafe { azro_list_len(&mut *ctx, &keys, &mut len) };
    assert_eq!(read, err::OK, "{}", ctx.text);
    (status, keys, len)
}

/// The element `index` of the list `list`, read through R25.
fn element_at(ctx: &mut AzroThread, list: &AzroValue, index: u64) -> AzroValue {
    let mut element = zero();
    // SAFETY: `ctx` is live and bound; `list` is a live list box and `element`
    // is ours.
    let status = unsafe { azro_list_get(&mut *ctx, list, index as i64, &mut element) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    element
}

/// Releases `handle` through R19.
fn release(ctx: &mut AzroThread, handle: u64) {
    // SAFETY: `ctx` is live and bound; the handle names a live slot of it.
    assert_eq!(
        unsafe { azro_rt_release_handle(&mut *ctx, handle) },
        err::OK,
        "{}",
        ctx.text
    );
}

/// The bytes of the managed string the box `text` names, read through its
/// handle for the call.
fn bytes_of(ctx: &mut AzroThread, text: &AzroValue) -> Vec<u8> {
    heap::with_string_handle(ctx, text.payload, |bytes| bytes.to_vec()).expect("the string reads")
}

pub(super) fn snapshot_scenario() {
    let mut ctx = thread();
    let pairs: [(&[u8], i64); 3] = [(&b"a"[..], 1), (&b"b"[..], 2), (&b"c"[..], 3)];
    let dict = dict_of(&mut ctx, &pairs);
    assert_eq!(ctx.roots().live_slots(), 1, "the dict roots its handle");
    // A dict of three keys answers a list of three: a new list, in the order
    // of the dict's entries, whose keys are the static strings the dict was
    // built from.
    let (status, keys, len) = keys_of(&mut ctx, &dict);
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(keys.kind(), kind::LIST);
    assert_eq!(len, 3);
    assert_eq!(ctx.roots().live_slots(), 2, "R56 roots its list once");
    assert_ne!(keys.payload, dict.payload, "the list is a new box");
    // The order is the dict's own (the order of its storage slots, as R3
    // prints them), not the order of the insertions: the keys are compared
    // as a set of boxes.
    let mut read: Vec<(u64, u64)> = Vec::new();
    for index in 0..len {
        let key = element_at(&mut ctx, &keys, index);
        assert_eq!(key.kind(), kind::STR_STATIC);
        read.push((key.meta, key.payload));
    }
    let mut expected: Vec<(u64, u64)> = pairs
        .iter()
        .map(|(text, _)| {
            let expected = static_box(text);
            (expected.meta, expected.payload)
        })
        .collect();
    read.sort();
    expected.sort();
    assert_eq!(read, expected, "the keys of the dict, in its own order");
    // A key that carries a handle: the managed string is stored under its
    // reference and comes back from the snapshot under a handle of its own,
    // never the handle of the box that was stored.
    let managed = concat(&mut ctx, b"ke", b"y");
    // SAFETY: `ctx` is live and bound; the boxes are live.
    let status = unsafe { azro_dict_set(&mut *ctx, &dict, &managed, &int_box(4)) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    release(&mut ctx, managed.payload);
    let (status, snapshot, len) = keys_of(&mut ctx, &dict);
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(len, 4, "{}", ctx.text);
    let mut seen_managed = 0;
    for index in 0..len {
        let key = element_at(&mut ctx, &snapshot, index);
        if key.kind() == kind::STR {
            seen_managed += 1;
            assert_ne!(key.payload, managed.payload);
            assert_eq!(bytes_of(&mut ctx, &key), b"key");
            release(&mut ctx, key.payload);
        }
    }
    assert_eq!(seen_managed, 1, "one key carries a handle");
    // The snapshot is fixed: a key stored afterwards stays outside it.
    // SAFETY: `ctx` is live and bound; the boxes are live.
    let status = unsafe { azro_dict_set(&mut *ctx, &dict, &static_box(b"late"), &int_box(9)) };
    assert_eq!(status, err::OK, "{}", ctx.text);
    let mut count = 0u64;
    // SAFETY: `ctx` is live and bound; `dict` is a live dict box.
    let read = unsafe { azro_dict_len(&mut *ctx, &dict, &mut count) };
    assert_eq!(read, err::OK, "{}", ctx.text);
    assert_eq!(count, 5);
    let mut still = 0u64;
    // SAFETY: as above; `snapshot` is a live list box.
    let read = unsafe { azro_list_len(&mut *ctx, &snapshot, &mut still) };
    assert_eq!(read, err::OK, "{}", ctx.text);
    assert_eq!(still, 4, "the snapshot does not follow the dict");
    // Keys that are strings built at run time: the dict is released, a
    // pause runs, and the snapshot still reads them back.
    let built = dict_of(&mut ctx, &[(&b"seed"[..], 0)]);
    for (left, right, value) in [(&b"o"[..], &b"ne"[..], 1), (&b"t"[..], &b"wo"[..], 2)] {
        let key = concat(&mut ctx, left, right);
        // SAFETY: `ctx` is live and bound; the boxes are live.
        let status = unsafe { azro_dict_set(&mut *ctx, &built, &key, &int_box(value)) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        release(&mut ctx, key.payload);
    }
    let (status, strings, len) = keys_of(&mut ctx, &built);
    assert_eq!(status, err::OK, "{}", ctx.text);
    assert_eq!(len, 3);
    release(&mut ctx, built.payload);
    assert!(heap::collect(&mut ctx).expect("the collection runs"));
    let mut texts: Vec<Vec<u8>> = Vec::new();
    for index in 0..len {
        let key = element_at(&mut ctx, &strings, index);
        if key.kind() == kind::STR {
            // A key built at run time: read through its new handle, which
            // is released after the read.
            texts.push(bytes_of(&mut ctx, &key));
            release(&mut ctx, key.payload);
        } else {
            // The static seed key: read from static storage, no handle.
            assert_eq!(key.kind(), kind::STR_STATIC);
            let len = (key.meta >> 8) as usize;
            // SAFETY: the bytes of a static string live in static storage for
            // the whole process (3.2).
            texts.push(
                unsafe { std::slice::from_raw_parts(key.payload as *const u8, len) }.to_vec(),
            );
        }
    }
    texts.sort();
    assert_eq!(
        texts,
        vec![b"one".to_vec(), b"seed".to_vec(), b"two".to_vec()]
    );
    assert_eq!(ctx.pending_error, err::OK);
    release(&mut ctx, strings.payload);
    release(&mut ctx, snapshot.payload);
    release(&mut ctx, keys.payload);
    release(&mut ctx, dict.payload);
    assert_eq!(ctx.roots().live_slots(), 0, "every handle is released");
}

/// R56 refuses a box of another kind by the refusal of the dict services,
/// never a panic, and writes nothing to the slot.
pub(super) fn refusal_scenario() {
    let mut ctx = thread();
    let mut out = AzroValue {
        meta: 7,
        payload: 9,
    };
    let dict = dict_of(&mut ctx, &[(&b"a"[..], 1)]);
    // SAFETY: `ctx` is live and bound; the boxes are local and `out` is ours.
    assert_eq!(
        unsafe { azro_dict_keys(&mut *ctx, &int_box(1), &mut out) },
        err::TYPE
    );
    assert_eq!(ctx.text, "type error: expected dict, got int");
    assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
    // SAFETY: `ctx` is live and bound; `out` is ours.
    assert_eq!(
        unsafe { azro_dict_keys(&mut *ctx, &zero(), &mut out) },
        err::INTERNAL
    );
    assert_eq!((out.meta, out.payload), (7, 9));
    // SAFETY: `ctx` is live and bound; `dict` is a live dict box and `out` is ours.
    assert_eq!(
        unsafe { azro_dict_keys(&mut *ctx, &dict, std::ptr::null_mut()) },
        err::INTERNAL
    );
    release(&mut ctx, dict.payload);
    assert_eq!(ctx.roots().live_slots(), 0, "a refusal roots nothing");
}
