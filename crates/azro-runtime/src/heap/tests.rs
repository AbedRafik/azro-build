//! The tests of the managed heap.
//!
//! A process holds one collector, so every scenario that needs a heap runs in
//! a process of its own: the test starts the test binary again with
//! [`SCENARIO`] set to its name, and the child runs the scenario and exits.

use std::process::Command;

use crate::AzroThread;
use crate::DEFAULT_MAX_CALL_DEPTH;
use crate::explicit::rooted::ManagedRef;
use crate::explicit::status::Status;

use super::HeapError;

const SCENARIO: &str = "AZRO_HEAP_SCENARIO";

/// Runs `scenario` in a child process, or runs it here when this is the child
/// started for `name`.
fn in_child_process(name: &str, scenario: fn()) {
    if std::env::var(SCENARIO).ok().as_deref() == Some(name) {
        scenario();
        std::process::exit(0);
    }
    let output = Command::new(std::env::current_exe().expect("the test binary"))
        .args([
            "--exact",
            &format!("heap::tests::{name}"),
            "--nocapture",
            "--test-threads=1",
        ])
        .env(SCENARIO, name)
        .output()
        .expect("the child process starts");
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
}
