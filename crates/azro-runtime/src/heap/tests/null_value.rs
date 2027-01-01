//! The null value at the services of the runtime: the null is never truthy
//! (the table of R15, AZ-0170), read through a filter whose entry answers
//! it; the null is refused under `==` by R35 with the text of the retired
//! interpreter, two nulls and a null beside a value of another kind (AZ-0212).

use std::ffi::c_void;

use crate::heap;
use crate::{
    AzroEntry, AzroFnDesc, AzroKwarg, AzroParam, AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH,
    azro_list_len, azro_list_map, azro_list_new, azro_value_eq, err, kind,
};

fn thread() -> Box<AzroThread> {
    heap::initialize(8 * 1024 * 1024).expect("the heap starts");
    let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
    heap::bind(&mut ctx).expect("the thread binds");
    ctx
}

/// The box `AZVK_NONE`, as `const.none` lowers it: a constant aggregate of
/// the kind and a zero, allocated nowhere.
fn none_box() -> AzroValue {
    AzroValue {
        meta: u64::from(kind::NONE),
        payload: 0,
    }
}

fn int_box(value: i64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INT),
        payload: value as u64,
    }
}

/// The list `[1, 2, 3]` as a box.
fn list(ctx: &mut AzroThread) -> AzroValue {
    let elements = [int_box(1), int_box(2), int_box(3)];
    let mut list = AzroValue {
        meta: 0,
        payload: 0,
    };
    // SAFETY: `ctx` is live and owned by the caller; `elements` is live for the call.
    let status = unsafe { azro_list_new(ctx, elements.len() as u64, elements.as_ptr(), &mut list) };
    assert_eq!(status, 0);
    list
}

unsafe extern "C" fn null_answer(
    _ctx: *mut AzroThread,
    _argc: u64,
    _argv: *const AzroValue,
    _kwargc: u64,
    _kwargv: *const AzroKwarg,
) -> AzroValue {
    none_box()
}

unsafe extern "C" fn one_answer(
    _ctx: *mut AzroThread,
    _argc: u64,
    _argv: *const AzroValue,
    _kwargc: u64,
    _kwargv: *const AzroKwarg,
) -> AzroValue {
    int_box(1)
}

/// The descriptor of an entry of one parameter, leaked for the process.
fn descriptor(name: &'static [u8], entry: AzroEntry) -> &'static AzroFnDesc {
    let param: &'static AzroParam = Box::leak(Box::new(AzroParam {
        name: b"x".as_ptr(),
        name_len: 1,
        has_default: 0,
        reserved: [0; 7],
    }));
    Box::leak(Box::new(AzroFnDesc {
        name: name.as_ptr(),
        name_len: name.len() as u64,
        param_count: 1,
        params: param as *const AzroParam,
        entry: Some(entry),
        env: std::ptr::null_mut::<c_void>(),
    }))
}

/// The number of elements a filter keeps when its entry answers `entry`.
fn kept(ctx: &mut AzroThread, list: &AzroValue, descriptor: &'static AzroFnDesc) -> u64 {
    let callback = AzroValue {
        meta: u64::from(kind::FUNCTION),
        payload: descriptor as *const AzroFnDesc as u64,
    };
    let mut built = AzroValue {
        meta: 0,
        payload: 0,
    };
    // SAFETY: `ctx` is live and owned by the caller; the list, the callback
    // and the result are live.
    let status = unsafe { azro_list_map(ctx, list, &callback, 1, &mut built) };
    assert_eq!(status, 0);
    let mut len = 7;
    // SAFETY: `built` is the list a successful call wrote.
    assert_eq!(unsafe { azro_list_len(ctx, &built, &mut len) }, 0);
    len
}

/// The null value is never truthy (the table of R15): a filter whose entry
/// answers the null keeps no element, where an entry answering `1` keeps
/// every one.
#[test]
fn the_null_value_is_never_truthy() {
    let mut ctx = thread();
    let list = list(&mut ctx);
    let null = descriptor(b"null_answer", null_answer);
    assert_eq!(kept(&mut ctx, &list, null), 0);
    let one = descriptor(b"one_answer", one_answer);
    assert_eq!(kept(&mut ctx, &list, one), 3);
}

/// Values of other kinds as boxes: an `int`, a `bool`, a `float` and a list.
fn other_boxes(ctx: &mut AzroThread) -> [AzroValue; 4] {
    let bool = AzroValue {
        meta: u64::from(kind::BOOL),
        payload: 1,
    };
    let float = AzroValue {
        meta: u64::from(kind::FLOAT),
        payload: 2.5_f64.to_bits(),
    };
    [int_box(5), bool, float, list(ctx)]
}

/// Two null boxes are refused by R35 as recorded (AZ-0212): the error 8, the
/// text of the retired interpreter naming `NoneType` twice, and nothing
/// written: the null never reaches `true`.
#[test]
fn two_null_boxes_are_refused_by_r35_as_recorded() {
    let mut ctx = thread();
    let (p, q) = (none_box(), none_box());
    let mut equal = 9u8;
    // SAFETY: `ctx` is live and owned by the test; the boxes are live.
    let status = unsafe { azro_value_eq(&mut *ctx, &p, &q, &mut equal) };
    assert_eq!(
        (status, equal),
        (err::TYPE, 9),
        "nothing is written on a refusal"
    );
    assert_eq!(
        ctx.text,
        "type error: unsupported operand types for Eq: NoneType and NoneType"
    );
}

/// A null operand beside a value of another kind is refused with the two
/// names in the order of the operands: the rule of the recorded errors of
/// `==` (`bool and int`, `instance and int`); no corpus case records it.
#[test]
fn a_null_beside_a_value_of_another_kind_is_refused_with_both_names() {
    let mut ctx = thread();
    let null = none_box();
    let names = ["int", "bool", "float", "list"];
    for (other, name) in other_boxes(&mut ctx).into_iter().zip(names) {
        let mut equal = 0u8;
        // SAFETY: `ctx` is live and owned by the test; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &null, &other, &mut equal) };
        assert_eq!(status, err::TYPE, "{name}");
        assert_eq!(
            ctx.text,
            format!("type error: unsupported operand types for Eq: NoneType and {name}")
        );
        // SAFETY: `ctx` is live and owned by the test; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &other, &null, &mut equal) };
        assert_eq!(status, err::TYPE, "{name}");
        assert_eq!(
            ctx.text,
            format!("type error: unsupported operand types for Eq: {name} and NoneType")
        );
        assert_eq!(equal, 0, "nothing is written on a refusal");
    }
}
