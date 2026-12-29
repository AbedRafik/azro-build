//! The tests of the managed heap.
//!
//! A process holds one collector, so every scenario that needs a heap runs in
//! a process of its own: the test starts the test binary again with
//! [`SCENARIO`] set to its name, and the child runs the scenario and exits.
//! A scenario may also set the variables of the environment of its process.

use std::process::Command;

use crate::AzroThread;
use crate::DEFAULT_MAX_CALL_DEPTH;
use crate::explicit::rooted::{ManagedRef, RootHandle};
use crate::explicit::status::Status;

use super::HeapError;

const SCENARIO: &str = "AZRO_HEAP_SCENARIO";

/// Runs `scenario` in a child process, or runs it here when this is the child
/// started for `name`.
fn in_child_process(name: &str, scenario: fn()) {
    in_child_process_with(name, &[], scenario);
}

/// Runs `scenario` in a child process whose environment also holds `env`,
/// or runs it here when this is the child started for `name`.
fn in_child_process_with(name: &str, env: &[(&str, &str)], scenario: fn()) {
    if std::env::var(SCENARIO).ok().as_deref() == Some(name) {
        scenario();
        std::process::exit(0);
    }
    let mut command = Command::new(std::env::current_exe().expect("the test binary"));
    command
        .args([
            "--exact",
            &format!("heap::tests::{name}"),
            "--nocapture",
            "--test-threads=1",
        ])
        .env(SCENARIO, name);
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().expect("the child process starts");
    assert!(
        output.status.success(),
        "the scenario {name} failed in its process ({})\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(all(unix, feature = "managed-heap"))]
mod scenarios {
    use super::super::ManagedString;
    use super::*;
    use crate::err;
    use crate::heap;

    const HEAP_BYTES: usize = 8 * 1024 * 1024;
    const TINY_HEAP_BYTES: usize = 1024 * 1024;

    /// A thread bound as the mutator of a heap of `heap_bytes`.
    fn bound(heap_bytes: usize) -> Box<AzroThread> {
        heap::initialize(heap_bytes).expect("the heap starts");
        let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
        heap::bind(&mut ctx).expect("the thread binds");
        ctx
    }

    fn reference_of<T>(
        ctx: &mut AzroThread,
        rooted: &crate::explicit::rooted::Rooted<T>,
    ) -> ManagedRef {
        rooted.load(ctx).expect("the handle names a live slot")
    }

    fn bytes_of(
        ctx: &mut AzroThread,
        string: &crate::explicit::rooted::Rooted<ManagedString>,
    ) -> Vec<u8> {
        heap::with_string_bytes(ctx, string, |bytes| bytes.to_vec()).expect("the string reads")
    }

    #[test]
    fn string_allocated_rooted_and_read_back() {
        in_child_process("string_allocated_rooted_and_read_back", || {
            let mut ctx = bound(HEAP_BYTES);
            let text = b"hello, managed heap";
            let string = heap::new_string(&mut ctx, text).expect("the string is allocated");
            assert_eq!(ctx.pending_error, err::OK);
            assert_eq!(ctx.roots().live_slots(), 1);
            assert_eq!(string.as_box().kind(), crate::kind::REF);
            assert_eq!(bytes_of(&mut ctx, &string), text);
            assert!(heap::is_live(reference_of(&mut ctx, &string)));
            let empty = heap::new_string(&mut ctx, b"").expect("an empty string");
            assert_eq!(bytes_of(&mut ctx, &empty), b"");
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            assert_eq!(empty.remove(&mut ctx), Status::Ok);
        });
    }

    /// The handle names a slot the collector rewrites: after the pause the
    /// reference is the object's new address, and the bytes are the same.
    #[test]
    fn rooted_string_survives_a_forced_collection() {
        in_child_process("rooted_string_survives_a_forced_collection", || {
            let mut ctx = bound(HEAP_BYTES);
            let text = "azro".repeat(300);
            let string =
                heap::new_string(&mut ctx, text.as_bytes()).expect("the string is allocated");
            let before = reference_of(&mut ctx, &string);
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            let after = reference_of(&mut ctx, &string);
            assert_ne!(
                before, after,
                "a young object rooted at a pause is evacuated"
            );
            assert_eq!(bytes_of(&mut ctx, &string), text.as_bytes());
            assert!(heap::is_live(after));
            assert!(!heap::is_live(before), "the old copy is dead");
            assert!(heap::collect(&mut ctx).expect("a second collection runs"));
            assert_eq!(bytes_of(&mut ctx, &string), text.as_bytes());
            assert_eq!(ctx.pending_error, err::OK);
            assert_eq!(string.remove(&mut ctx), Status::Ok);
        });
    }

    #[test]
    fn removed_handle_lets_the_collection_reclaim() {
        in_child_process("removed_handle_lets_the_collection_reclaim", || {
            let mut ctx = bound(HEAP_BYTES);
            let string =
                heap::new_string(&mut ctx, b"garbage soon").expect("the string is allocated");
            let reference = reference_of(&mut ctx, &string);
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(heap::is_live(reference));
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            assert_eq!(ctx.roots().live_slots(), 0);
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(!heap::is_live(reference));
            assert_eq!(ctx.pending_error, err::OK);
        });
    }

    #[test]
    fn acyclic_pair_survives_and_is_reclaimed_together() {
        in_child_process("acyclic_pair_survives_and_is_reclaimed_together", || {
            let mut ctx = bound(HEAP_BYTES);
            let text = b"the element";
            let string = heap::new_string(&mut ctx, text).expect("the string is allocated");
            let element = reference_of(&mut ctx, &string);
            let list = heap::new_list(&mut ctx, Some(element)).expect("the list is allocated");
            heap::collect(&mut ctx).expect("the collection runs");
            // The handle slot and the field were both rewritten to the moved object.
            assert_eq!(
                heap::load_slot(reference_of(&mut ctx, &list)).expect("the slot reads"),
                Some(reference_of(&mut ctx, &string))
            );
            assert_eq!(bytes_of(&mut ctx, &string), text);
            let list_reference = reference_of(&mut ctx, &list);
            let element = reference_of(&mut ctx, &string);
            assert_eq!(list.remove(&mut ctx), Status::Ok);
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(!heap::is_live(list_reference));
            assert!(!heap::is_live(element));
        });
    }

    /// Two containers that name each other hold a reference count each; only
    /// the tracing of a full pause finds the pair unreachable.
    #[test]
    fn cycle_is_reclaimed_by_a_full_pause() {
        in_child_process("cycle_is_reclaimed_by_a_full_pause", || {
            let mut ctx = bound(HEAP_BYTES);
            let first = heap::new_list(&mut ctx, None).expect("the first container");
            let second = heap::new_list(&mut ctx, None).expect("the second container");
            let a = reference_of(&mut ctx, &first);
            let b = reference_of(&mut ctx, &second);
            heap::store_slot(&mut ctx, a, Some(b)).expect("the store");
            heap::store_slot(&mut ctx, b, Some(a)).expect("the store");
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(heap::is_live(reference_of(&mut ctx, &first)));
            assert_eq!(first.remove(&mut ctx), Status::Ok);
            assert_eq!(second.remove(&mut ctx), Status::Ok);
            heap::collect(&mut ctx).expect("the full pause runs");
            assert!(!heap::is_live(a));
            assert!(!heap::is_live(b));
            assert_eq!(ctx.pending_error, err::OK);
        });
    }

    #[test]
    fn garbage_loop_under_a_tiny_heap_never_runs_out_of_memory() {
        in_child_process(
            "garbage_loop_under_a_tiny_heap_never_runs_out_of_memory",
            || {
                let mut ctx = bound(TINY_HEAP_BYTES);
                let mut text = [0u8; 64];
                for round in 0..40_000 {
                    text[0] = round as u8;
                    let string = heap::new_string(&mut ctx, &text)
                        .expect("the loop never exhausts the heap");
                    assert_eq!(
                        heap::with_string_bytes(&mut ctx, &string, |bytes| bytes.len()),
                        Ok(64)
                    );
                    assert_eq!(string.remove(&mut ctx), Status::Ok);
                }
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    #[test]
    fn request_larger_than_the_heap_is_the_error_15() {
        in_child_process("request_larger_than_the_heap_is_the_error_15", || {
            let mut ctx = bound(TINY_HEAP_BYTES);
            let huge = vec![7u8; 4 * TINY_HEAP_BYTES];
            let error = heap::new_string(&mut ctx, &huge).expect_err("the heap cannot hold it");
            assert_eq!(error, HeapError::OutOfMemory);
            assert_eq!(err::OUT_OF_MEMORY, 15);
            assert_eq!(ctx.pending_error, 15);
            assert_eq!(ctx.roots().live_slots(), 0);
            // The heap still serves after the refusal.
            let small = heap::new_string(&mut ctx, b"still served").expect("the heap still serves");
            assert_eq!(
                heap::with_string_bytes(&mut ctx, &small, |bytes| bytes == b"still served"),
                Ok(true)
            );
        });
    }

    #[test]
    fn shutdown_joins_the_workers_under_the_watchdog() {
        in_child_process("shutdown_joins_the_workers_under_the_watchdog", || {
            let mut ctx = bound(TINY_HEAP_BYTES);
            let string =
                heap::new_string(&mut ctx, b"collected before the end").expect("the string");
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            heap::unbind(&mut ctx);
            let started = std::time::Instant::now();
            heap::shutdown().expect("the workers stop");
            assert!(started.elapsed().as_secs() < 10, "within the watchdog");
            drop(ctx);
            let mut late = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
            assert_eq!(heap::collect(&mut late), Err(HeapError::Unavailable));
            assert_eq!(late.pending_error, err::INTERNAL);
        });
    }

    // The services of a managed string (R18, R19 and R3 on a managed string).

    /// A box of kind `AZVK_STR_STATIC` over `text`, as generated code builds
    /// one (3.3): the byte length above the kind byte, the address in the
    /// payload.
    fn static_box(text: &[u8]) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    /// R18 on two boxes, through the service of the ABI.
    fn concat_boxes(
        ctx: &mut AzroThread,
        a: &crate::AzroValue,
        b: &crate::AzroValue,
    ) -> (i32, crate::AzroValue) {
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` and the boxes are live and owned by the caller; `out`
        // is its own 16-byte slot.
        let status = unsafe { crate::azro_str_concat(ctx, a as *const _, b as *const _, &mut out) };
        (status, out)
    }

    /// The string a box of kind `AZVK_STR` names, read through its handle.
    fn bytes_of_box(ctx: &mut AzroThread, value: &crate::AzroValue) -> Vec<u8> {
        assert_eq!(value.meta, u64::from(crate::kind::STR));
        heap::with_string_handle(ctx, value.payload, |bytes| bytes.to_vec())
            .expect("the handle names a live string")
    }

    /// R18 on two static strings: the result is rooted in one new slot, reads
    /// back as the concatenation, and the empty strings concatenate to the
    /// empty string; R19 ends the root.
    #[test]
    fn concatenation_of_two_static_strings_reads_back() {
        in_child_process("concatenation_of_two_static_strings_reads_back", || {
            let mut ctx = bound(HEAP_BYTES);
            let (status, out) = concat_boxes(
                &mut ctx,
                &static_box(b"hello, "),
                &static_box(b"managed heap"),
            );
            assert_eq!(status, err::OK);
            assert_eq!(ctx.pending_error, err::OK);
            assert_eq!(ctx.roots().live_slots(), 1);
            assert_eq!(bytes_of_box(&mut ctx, &out), b"hello, managed heap");
            let empty = static_box(b"");
            let (status, out_empty) = concat_boxes(&mut ctx, &empty, &empty);
            assert_eq!(status, err::OK);
            assert_eq!(bytes_of_box(&mut ctx, &out_empty), b"");
            assert_eq!(ctx.roots().live_slots(), 2);
            // R19: each handle once; the slots leave the root structure.
            // SAFETY: `ctx` is live and owned by this scenario.
            unsafe {
                assert_eq!(
                    crate::azro_rt_release_handle(&mut *ctx, out.payload),
                    err::OK
                );
                assert_eq!(
                    crate::azro_rt_release_handle(&mut *ctx, out_empty.payload),
                    err::OK
                );
            }
            assert_eq!(ctx.roots().live_slots(), 0);
            assert_eq!(ctx.pending_error, err::OK);
        });
    }

    /// R18 on a static and a managed string, in both orders: the managed
    /// operand is read through its handle, also after a forced collection has
    /// moved it, and the operand itself is unchanged.
    #[test]
    fn concatenation_of_a_static_and_a_managed_string() {
        in_child_process("concatenation_of_a_static_and_a_managed_string", || {
            let mut ctx = bound(HEAP_BYTES);
            let (_, first) = concat_boxes(&mut ctx, &static_box(b"ab"), &static_box(b"cd"));
            let before = ctx
                .roots()
                .load(RootHandle::from_bits(first.payload))
                .expect("the slot");
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            assert_ne!(
                ctx.roots()
                    .load(RootHandle::from_bits(first.payload))
                    .expect("the slot"),
                before
            );
            assert_eq!(bytes_of_box(&mut ctx, &first), b"abcd");

            let (status, second) = concat_boxes(&mut ctx, &first, &static_box(b"ef"));
            assert_eq!(status, err::OK);
            let (status, third) = concat_boxes(&mut ctx, &static_box(b"x"), &second);
            assert_eq!(status, err::OK);
            assert_eq!(bytes_of_box(&mut ctx, &second), b"abcdef");
            assert_eq!(bytes_of_box(&mut ctx, &third), b"xabcdef");
            assert_eq!(bytes_of_box(&mut ctx, &first), b"abcd");
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            assert_eq!(bytes_of_box(&mut ctx, &third), b"xabcdef");
            assert_eq!(ctx.roots().live_slots(), 3);
            for handle in [first, second, third] {
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, handle.payload) },
                    err::OK
                );
            }
            assert_eq!(ctx.roots().live_slots(), 0);
            assert_eq!(ctx.pending_error, err::OK);
        });
    }

    /// A released handle is not live: the object is reclaimed by the next
    /// collection, the handle names no slot afterwards (R19 refuses it with
    /// the code 7), and the handle that names no slot releases nothing.
    #[test]
    fn a_released_handle_is_not_live() {
        in_child_process("a_released_handle_is_not_live", || {
            let mut ctx = bound(HEAP_BYTES);
            let (_, string) = concat_boxes(&mut ctx, &static_box(b"soon "), &static_box(b"free"));
            let reference = ctx
                .roots()
                .load(RootHandle::from_bits(string.payload))
                .expect("the slot");
            assert!(heap::is_live(reference));
            // SAFETY: `ctx` is live and owned by this scenario.
            unsafe {
                assert_eq!(crate::azro_rt_release_handle(&mut *ctx, 0), err::OK);
                assert_eq!(
                    crate::azro_rt_release_handle(&mut *ctx, string.payload),
                    err::OK
                );
            }
            assert_eq!(ctx.roots().live_slots(), 0);
            assert_eq!(
                ctx.roots().load(RootHandle::from_bits(string.payload)),
                Err(Status::UnknownHandle)
            );
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(!heap::is_live(reference));
            // A root is released exactly once: the second release is refused.
            // SAFETY: `ctx` is live and owned by this scenario.
            assert_eq!(
                unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                err::INTERNAL
            );
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert!(
                ctx.text
                    .ends_with("the handle names no live slot (UnknownHandle)"),
                "{}",
                ctx.text
            );
            // A print through the released handle is refused the same way.
            // SAFETY: `ctx` is live and owned by this scenario; the box is local.
            assert_eq!(
                unsafe { crate::azro_io_print_value(&mut *ctx, &string) },
                err::INTERNAL
            );
            assert_eq!(ctx.roots().live_slots(), 0);
        });
    }

    /// A loop that concatenates under a tiny heap keeps one growing string
    /// live and releases the previous one at each round: the heap collects
    /// the strings the loop drops and the loop goes on until one result does
    /// not fit the heap, which is the error 15 and nothing else. Afterwards
    /// the heap still serves.
    #[test]
    fn concatenation_loop_under_a_tiny_heap_collects_then_answers_the_error_15() {
        in_child_process(
            "concatenation_loop_under_a_tiny_heap_collects_then_answers_the_error_15",
            || {
                let mut ctx = bound(TINY_HEAP_BYTES);
                let (_, mut current) = concat_boxes(&mut ctx, &static_box(b"x"), &static_box(b"x"));
                let mut rounds = 0;
                let failure = loop {
                    rounds += 1;
                    let (status, next) = concat_boxes(&mut ctx, &current, &current);
                    if status != err::OK {
                        break (status, next);
                    }
                    // SAFETY: `ctx` is live and owned by this scenario.
                    assert_eq!(
                        unsafe { crate::azro_rt_release_handle(&mut *ctx, current.payload) },
                        err::OK
                    );
                    current = next;
                    assert_eq!(ctx.roots().live_slots(), 1, "one string is live at a time");
                    assert_eq!(
                        bytes_of_box(&mut ctx, &current).len(),
                        2usize << rounds.min(62),
                        "the string doubles at each round"
                    );
                };
                assert_eq!(failure.0, err::OUT_OF_MEMORY);
                assert_eq!(failure.1.meta, 7, "the slot is written only on AZ_OK");
                assert_eq!(ctx.pending_error, 15);
                assert_eq!(ctx.text, "memory error: out of memory");
                assert!(
                    rounds >= 10,
                    "{rounds} rounds: the heap collected before it was full"
                );
                let length = bytes_of_box(&mut ctx, &current).len();
                assert!(length >= 1024, "the last string has {length} bytes");
                // The heap still serves after the refusal.
                let (status, small) =
                    concat_boxes(&mut ctx, &static_box(b"still "), &static_box(b"served"));
                assert_eq!(status, err::OK);
                assert_eq!(bytes_of_box(&mut ctx, &small), b"still served");
                assert_eq!(ctx.roots().live_slots(), 2);
            },
        );
    }

    /// A result longer than the limit of the language is the error 13 before
    /// anything is allocated; the limit counts characters, not bytes, and a
    /// result of exactly the limit is built.
    #[test]
    fn concatenation_over_the_character_limit_is_the_error_13() {
        in_child_process(
            "concatenation_over_the_character_limit_is_the_error_13",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let six = vec![b'a'; 6 * 1000 * 1000];
                let five = vec![b'a'; 5 * 1000 * 1000];
                let (status, out) = concat_boxes(&mut ctx, &static_box(&six), &static_box(&six));
                assert_eq!(status, err::SIZE_LIMIT);
                assert_eq!(err::SIZE_LIMIT, 13);
                assert_eq!(out.meta, 7, "the slot is written only on AZ_OK");
                assert_eq!(ctx.pending_error, 13);
                assert_eq!(ctx.text, "size limit exceeded: 10000000");
                assert_eq!(ctx.roots().live_slots(), 0, "nothing was allocated");
                // Exactly the limit: built.
                let (status, limit) =
                    concat_boxes(&mut ctx, &static_box(&five), &static_box(&five));
                assert_eq!(status, err::OK);
                assert_eq!(ctx.pending_error, 0);
                assert_eq!(
                    bytes_of_box(&mut ctx, &limit).len(),
                    heap::STRING_CHAR_LIMIT
                );
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, limit.payload) },
                    err::OK
                );
                // Five million characters of two bytes each, twice: ten
                // million characters, twenty million bytes, under the limit.
                let two_bytes = "é".repeat(5 * 1000 * 1000).into_bytes();
                let (status, wide) =
                    concat_boxes(&mut ctx, &static_box(&two_bytes), &static_box(&two_bytes));
                assert_eq!(status, err::OK);
                assert_eq!(
                    bytes_of_box(&mut ctx, &wide).len(),
                    2 * heap::STRING_CHAR_LIMIT
                );
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, wide.payload) },
                    err::OK
                );
                assert_eq!(ctx.roots().live_slots(), 0);
            },
        );
    }

    /// R3 prints a managed string through its handle: the bytes and one
    /// line, with nothing else on the error stream; a box of another kind,
    /// an integer, is refused by R18 and R3 alike.
    #[test]
    fn the_print_service_prints_a_managed_string_through_its_handle() {
        in_child_process(
            "the_print_service_prints_a_managed_string_through_its_handle",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let (status, string) =
                    concat_boxes(&mut ctx, &static_box(b"printed "), &static_box(b"natively"));
                assert_eq!(status, err::OK);
                // SAFETY: `ctx` is live and owned by this scenario; the box is local.
                assert_eq!(
                    unsafe { crate::azro_io_print_value(&mut *ctx, &string) },
                    err::OK
                );
                assert_eq!(ctx.pending_error, err::OK);
                let int = crate::AzroValue {
                    meta: 1,
                    payload: 7,
                };
                let (status, _) = concat_boxes(&mut ctx, &int, &static_box(b"x"));
                assert_eq!(status, err::INTERNAL);
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert!(
                    ctx.text
                        .ends_with("azro_str_concat received an operand that is not a string")
                );
                assert_eq!(ctx.roots().live_slots(), 1);
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                    err::OK
                );
            },
        );
    }

    /// With the test hook of the heap on, every allocation is preceded by a
    /// forced collection: the strings built earlier are moved, and the
    /// concatenation still reads them through their handles.
    #[test]
    fn concatenation_under_a_collection_before_every_allocation() {
        in_child_process_with(
            "concatenation_under_a_collection_before_every_allocation",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            || {
                assert!(heap::collect_before_alloc());
                let mut ctx = bound(HEAP_BYTES);
                let (_, first) = concat_boxes(&mut ctx, &static_box(b"ab"), &static_box(b"cd"));
                let before = ctx
                    .roots()
                    .load(RootHandle::from_bits(first.payload))
                    .expect("the slot");
                // The allocation of `second` collects first and moves `first`.
                let (status, second) = concat_boxes(&mut ctx, &first, &static_box(b"ef"));
                assert_eq!(status, err::OK);
                let after = ctx
                    .roots()
                    .load(RootHandle::from_bits(first.payload))
                    .expect("the slot");
                assert_ne!(
                    before, after,
                    "the pause before the allocation moved the operand"
                );
                assert!(!heap::is_live(before));
                assert_eq!(bytes_of_box(&mut ctx, &first), b"abcd");
                assert_eq!(bytes_of_box(&mut ctx, &second), b"abcdef");
                let (_, third) = concat_boxes(&mut ctx, &static_box(b"x"), &second);
                assert_eq!(bytes_of_box(&mut ctx, &third), b"xabcdef");
                assert_eq!(ctx.roots().live_slots(), 3);
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }
}

/// On a target without MMTk the heap fails closed: no entry reaches a
/// collector, and each stores the error of an unsupported target.
#[cfg(not(all(unix, feature = "managed-heap")))]
#[test]
fn heap_fails_closed_on_an_unsupported_target() {
    use super::{HEAP_SUPPORTED, ManagedString};
    use crate::err;
    use crate::explicit::rooted::Rooted;

    assert!(!HEAP_SUPPORTED);
    assert!(!super::heap_supported());
    assert_eq!(
        super::initialize(super::DEFAULT_HEAP_BYTES),
        Err(HeapError::UnsupportedTarget)
    );
    let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    assert_eq!(super::bind(&mut ctx), Err(HeapError::UnsupportedTarget));
    assert_eq!(ctx.pending_error, err::UNSUPPORTED);
    assert_eq!(ctx.pending_error, 14);
    assert!(ctx.text.starts_with("unsupported in slice 0: "));
    let string = Rooted::<ManagedString>::register(&mut ctx, ManagedRef::from_bits(8));
    assert!(matches!(
        super::new_string(&mut ctx, b"x"),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::with_string_bytes(&mut ctx, &string, |_| 1),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::new_list(&mut ctx, None),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::store_slot(&mut ctx, ManagedRef::from_bits(8), None),
        Err(HeapError::UnsupportedTarget)
    ));
    assert_eq!(
        super::load_slot(ManagedRef::from_bits(8)),
        Err(HeapError::UnsupportedTarget)
    );
    assert_eq!(super::collect(&mut ctx), Err(HeapError::UnsupportedTarget));
    assert!(!super::is_live(ManagedRef::from_bits(8)));
    super::unbind(&mut ctx);
    assert_eq!(super::shutdown(), Ok(()));

    // The services of a managed string raise the error 14 there: R18 leaves
    // the slot of its result untouched, R19 accepts the handle that names
    // no slot and refuses any other, and R3 cannot read a box of kind 17.
    let text = b"static";
    let static_box = crate::AzroValue {
        meta: u64::from(crate::kind::STR_STATIC) | ((text.len() as u64) << 8),
        payload: text.as_ptr() as u64,
    };
    let mut out = crate::AzroValue {
        meta: 7,
        payload: 9,
    };
    // SAFETY: `ctx` and the box are live and owned by this test; `out` is its
    // own 16-byte slot.
    unsafe {
        assert_eq!(
            crate::azro_str_concat(&mut ctx, &static_box, &static_box, &mut out),
            err::UNSUPPORTED
        );
    }
    assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
    assert_eq!(ctx.pending_error, 14);
    assert!(ctx.text.starts_with("unsupported in slice 0: "));
    assert!(matches!(
        super::concat(
            &mut ctx,
            super::StringOperand::Static(b"a"),
            super::StringOperand::Handle(8)
        ),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::with_string_handle(&mut ctx, 8, |_| 1),
        Err(HeapError::UnsupportedTarget)
    ));
    assert_eq!(super::release(&mut ctx, super::NO_HANDLE), Ok(()));
    assert_eq!(
        super::release(&mut ctx, 8),
        Err(HeapError::UnsupportedTarget)
    );
    assert_eq!(ctx.pending_error, err::UNSUPPORTED);
    // SAFETY: `ctx` is live and owned by this test.
    unsafe {
        assert_eq!(crate::azro_rt_release_handle(&mut ctx, 0), err::OK);
        assert_eq!(crate::azro_rt_release_handle(&mut ctx, 8), err::UNSUPPORTED);
        let managed = crate::AzroValue {
            meta: u64::from(crate::kind::STR),
            payload: 8,
        };
        assert_eq!(
            crate::azro_io_print_value(&mut ctx, &managed),
            err::INTERNAL
        );
    }
    assert_eq!(ctx.pending_error, err::INTERNAL);
}
