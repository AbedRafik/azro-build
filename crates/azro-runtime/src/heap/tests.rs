//! The tests of the managed heap.
//!
//! A process holds one collector, so every scenario that needs a heap runs in
//! a process of its own: the test starts the test binary again with
//! [`SCENARIO`] set to its name, and the child runs the scenario and exits.
//! A scenario may also set the variables of the environment of its process;
//! the start of R1 under a variable of the heap size runs in a process of its
//! own too, since R1 ends the process when it refuses the value.

use std::process::Command;

use crate::ABI_VERSION_1;
use crate::AzroThread;
use crate::DEFAULT_MAX_CALL_DEPTH;
use crate::azro_rt_init;
use crate::explicit::rooted::ManagedRef;
// Used by the scenarios alone, which exist on a target with a heap.
#[cfg(all(unix, feature = "managed-heap"))]
use crate::explicit::rooted::RootHandle;
#[cfg(all(unix, feature = "managed-heap"))]
use crate::explicit::status::Status;

use super::HeapError;

const SCENARIO: &str = "AZRO_HEAP_SCENARIO";

mod strings;

#[cfg(all(unix, feature = "managed-heap"))]
mod lifecycle;
#[cfg(all(unix, feature = "managed-heap"))]
mod minimum;
#[cfg(all(unix, feature = "managed-heap"))]
mod null_value;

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
        // The child ends here, before the harness prints its summary: the
        // marker tells the parent that the scenario ran to its end.
        println!("scenario {name} ran");
        std::process::exit(0);
    }
    let output = child_command(name, &format!("heap::tests::scenarios::{name}"), env)
        .output()
        .expect("the child process starts");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains(&format!("scenario {name} ran")),
        "the scenario {name} failed in its process ({})\n{}\n{}",
        output.status,
        stdout,
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The command that runs the test binary again on the test `path` (its exact
/// name), with [`SCENARIO`] set to `name` and `env` added to its environment.
fn child_command(name: &str, path: &str, env: &[(&str, &str)]) -> Command {
    let mut command = Command::new(std::env::current_exe().expect("the test binary"));
    command.args(["--exact", path, "--nocapture", "--test-threads=1"]);
    command.env(SCENARIO, name);
    for (key, value) in env {
        command.env(key, value);
    }
    command
}

/// The start of R1 under `env`, in a process of its own: the child calls R1
/// and must not return from it. The process ends with status 16, the code
/// `AZ_ERR_CONFIG` of the error of the configuration (decision (116)), and
/// one line on stderr, `error: configuration error: <detail>`.
fn r1_refuses(name: &str, env: &[(&str, &str)], expected: &str) {
    if std::env::var(SCENARIO).ok().as_deref() == Some(name) {
        // SAFETY: R1 is called as a program calls it: once, before any other
        // service, on this thread.
        let ctx = unsafe { azro_rt_init(ABI_VERSION_1) };
        // Not reached when R1 refuses the environment.
        panic!("R1 returned a state ({ctx:p}) for the environment {env:?}");
    }
    let output = child_command(name, &format!("heap::tests::{name}"), env)
        .output()
        .expect("the child process starts");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(16),
        "the start fails with status 16, the code of the configuration error\n{stderr}"
    );
    assert!(
        stderr.contains(&format!("error: configuration error: {expected}")),
        "the diagnostic of R1 is missing\n{stderr}"
    );
    assert_eq!(stderr.lines().count(), 1, "R1 writes one line\n{stderr}");
}

/// `AZRO_HEAP_BYTES` names a size in a format: a value that is not a number
/// of bytes ends the start of the program before the collector exists, on
/// every target, with a diagnostic that names the variable and the value.
#[test]
fn a_heap_size_that_is_not_a_number_of_bytes_ends_the_start() {
    r1_refuses(
        "a_heap_size_that_is_not_a_number_of_bytes_ends_the_start",
        &[(super::HEAP_BYTES_ENV, "abc")],
        "AZRO_HEAP_BYTES=abc: not a number of bytes: expected an integer, or \
         an integer followed by k, m or g (each a power of two)",
    );
}

/// A heap below the minimum of the collector is refused at R1, never handed
/// to the collector, which would hang at its first allocation.
#[test]
fn a_heap_size_below_the_minimum_ends_the_start() {
    let below = super::MIN_HEAP_BYTES - 1;
    r1_refuses(
        "a_heap_size_below_the_minimum_ends_the_start",
        &[(super::HEAP_BYTES_ENV, &below.to_string())],
        &format!(
            "AZRO_HEAP_BYTES={below}: a heap of {below} bytes is below the \
             minimum of {} bytes",
            super::MIN_HEAP_BYTES
        ),
    );
}

/// A value that counts more bytes than the address space of the target can
/// hold ends the start as well.
#[test]
fn a_heap_size_beyond_the_address_space_ends_the_start() {
    r1_refuses(
        "a_heap_size_beyond_the_address_space_ends_the_start",
        &[(super::HEAP_BYTES_ENV, "18446744073709551616")],
        "AZRO_HEAP_BYTES=18446744073709551616: more bytes than this target \
         can address",
    );
}

#[cfg(all(unix, feature = "managed-heap"))]
mod scenarios {
    use super::super::ManagedString;
    use super::*;
    use crate::err;
    use crate::explicit::rooted::Rooted;
    use crate::heap;

    const HEAP_BYTES: usize = 8 * 1024 * 1024;
    const TINY_HEAP_BYTES: usize = 1024 * 1024;

    /// Three strings of a quarter of the smallest heap, kept (76 KiB at 304
    /// KiB): the shape of the two tests of AZ-0173 that follow, one child
    /// process each (a second start of the heap in one process is not what a
    /// program does). Three strings of 80 KiB are served from 308 KiB alone.
    fn three_large_strings() -> (
        Box<AzroThread>,
        Vec<crate::explicit::rooted::Rooted<ManagedString>>,
    ) {
        let mut ctx = bound(heap::MIN_HEAP_BYTES);
        let len = heap::MIN_HEAP_BYTES / 4;
        let mut kept = Vec::new();
        for _ in 0..3 {
            kept.push(
                heap::new_string(&mut ctx, &vec![b'x'; len])
                    .expect("a string of a quarter of the smallest heap is served"),
            );
        }
        (ctx, kept)
    }

    /// AZ-0173: a collection the runtime requests over large objects that
    /// fill the smallest heap ends at once, and the small allocation that
    /// finds no block after it is refused with the error 15 at once. Before
    /// the guard the request of a large object never returned; these two
    /// steps are the pause itself over large objects alone.
    #[test]
    fn a_collection_and_a_small_allocation_over_large_objects_end_at_once() {
        in_child_process(
            "a_collection_and_a_small_allocation_over_large_objects_end_at_once",
            || {
                let (mut ctx, _kept) = three_large_strings();
                assert_eq!(
                    heap::collect(&mut ctx),
                    Ok(true),
                    "the collection over large objects alone ends"
                );
                let error = heap::new_string(&mut ctx, b"small")
                    .expect_err("no block is left for a small string");
                assert_eq!(error, HeapError::OutOfMemory);
                assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
            },
        );
    }

    /// AZ-0173: the same pause ends under the hook of the heap, which
    /// collects before every allocation.
    #[test]
    fn a_collection_and_a_small_allocation_over_large_objects_end_at_once_under_the_hook() {
        in_child_process_with(
            "a_collection_and_a_small_allocation_over_large_objects_end_at_once_under_the_hook",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            || {
                let (mut ctx, _kept) = three_large_strings();
                assert!(heap::collect(&mut ctx).expect("the collection runs"));
                let error = heap::new_string(&mut ctx, b"small")
                    .expect_err("no block is left for a small string");
                assert_eq!(error, HeapError::OutOfMemory);
            },
        );
    }

    /// AZ-0173: a large object (above 16 KiB, the large-object space) that
    /// the heap cannot hold while it keeps live data is refused with the
    /// error 15 at once, by the guard of the runtime before MMTk is asked
    /// (`imp::large_object_fits`): asked of MMTk on a full heap, the request
    /// never returns at the pinned revision, for the collector collects
    /// again and again. A regression of the guard hangs these tests instead
    /// of failing them. `expected` says per round whether a request is
    /// served.
    fn large_requests(
        name: &str,
        heap_bytes: usize,
        sizes: &[usize],
        expected: &[bool],
        drop_previous: bool,
    ) {
        let started = std::time::Instant::now();
        let mut ctx = bound(heap_bytes);
        let mut kept: Vec<crate::explicit::rooted::Rooted<ManagedString>> = Vec::new();
        assert_eq!(sizes.len(), expected.len(), "{name}");
        for (round, (len, served)) in sizes.iter().zip(expected).enumerate() {
            let t = std::time::Instant::now();
            let result = heap::new_string(&mut ctx, &vec![b'x'; *len]);
            if *served {
                let string = result.unwrap_or_else(|error| {
                    panic!("{name}, round {round}: {len} bytes: {error:?}")
                });
                if drop_previous {
                    for previous in kept.drain(..) {
                        assert_eq!(previous.remove(&mut ctx), Status::Ok);
                    }
                }
                kept.push(string);
                assert_eq!(ctx.pending_error, err::OK, "{name}, round {round}");
            } else {
                let error =
                    result.expect_err(&format!("{name}, round {round}: {len} bytes were served"));
                assert_eq!(error, HeapError::OutOfMemory, "{name}, round {round}");
                assert_eq!(
                    ctx.pending_error,
                    err::OUT_OF_MEMORY,
                    "{name}, round {round}"
                );
            }
            println!("{name}, round {round}: {len} bytes in {t:?}");
        }
        // The heap still serves what fits.
        let small = heap::new_string(&mut ctx, b"still served")
            .expect("the heap still serves a small string");
        assert_eq!(
            heap::with_string_bytes(&mut ctx, &small, |bytes| bytes == b"still served"),
            Ok(true)
        );
        println!("{name}: ended in {:?}", started.elapsed());
    }

    /// AZ-0173: a string of 128 KiB alone is served on the smallest heap.
    #[test]
    fn a_string_of_128_kib_is_served_on_the_smallest_heap() {
        in_child_process("a_string_of_128_kib_is_served_on_the_smallest_heap", || {
            large_requests("alone", heap::MIN_HEAP_BYTES, &[128 * 1024], &[true], false);
        });
    }

    /// AZ-0173: a large object asked while the smallest heap keeps live
    /// data the collection cannot reclaim is refused at once: the shape that
    /// hung, a string of 128 KiB live and then a request of 256 KiB.
    #[test]
    fn a_large_object_the_smallest_heap_cannot_hold_is_refused_at_once() {
        in_child_process(
            "a_large_object_the_smallest_heap_cannot_hold_is_refused_at_once",
            || {
                large_requests(
                    "doubling",
                    heap::MIN_HEAP_BYTES,
                    &[64 * 1024, 128 * 1024, 256 * 1024],
                    &[true, true, false],
                    true,
                );
            },
        );
    }

    /// AZ-0173: the same under the hook, which collects before every
    /// allocation.
    #[test]
    fn a_large_object_the_smallest_heap_cannot_hold_is_refused_at_once_under_the_hook() {
        in_child_process_with(
            "a_large_object_the_smallest_heap_cannot_hold_is_refused_at_once_under_the_hook",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            || {
                large_requests(
                    "doubling under the hook",
                    heap::MIN_HEAP_BYTES,
                    &[64 * 1024, 128 * 1024, 256 * 1024],
                    &[true, true, false],
                    true,
                );
            },
        );
    }

    /// AZ-0173: the same on a heap of 1 MiB, a string of 512 KiB live and
    /// a request of 1 MiB: the refusal is not a matter of the smallest heap.
    #[test]
    fn a_large_object_a_full_heap_of_any_size_cannot_hold_is_refused_at_once() {
        in_child_process(
            "a_large_object_a_full_heap_of_any_size_cannot_hold_is_refused_at_once",
            || {
                large_requests(
                    "a mebibyte",
                    1024 * 1024,
                    &[512 * 1024, 1024 * 1024],
                    &[true, false],
                    true,
                );
            },
        );
    }

    /// AZ-0173: large strings kept live until the heap is over, under the
    /// hook: each request over the heap is refused at once.
    #[test]
    fn large_strings_kept_live_are_refused_once_the_heap_is_full_under_the_hook() {
        in_child_process_with(
            "large_strings_kept_live_are_refused_once_the_heap_is_full_under_the_hook",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            || {
                large_requests(
                    "kept live under the hook",
                    heap::MIN_HEAP_BYTES,
                    &[100 * 1024; 4],
                    &[true, true, false, false],
                    false,
                );
            },
        );
    }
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

    /// A static string box of `text`, as generated code holds a literal.
    fn static_str(text: &'static str) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    /// R42 hands the text of a pending error back as a built string and
    /// clears the slot; R43 then brings the error back with its code.
    fn take_scenario() {
        let mut ctx = bound(HEAP_BYTES);
        let value = static_str("negative");
        // SAFETY: `ctx` is a live thread state bound to the heap; `value` is
        // borrowed for the call.
        assert_eq!(
            unsafe { crate::azro_err_raise_value(&mut *ctx, &value) },
            err::TYPE
        );
        let mut out = crate::AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `out` is a 16-byte slot of the caller.
        assert_eq!(
            unsafe { crate::azro_err_take(&mut *ctx, &mut out) },
            err::OK,
            "{}",
            ctx.text
        );
        assert_eq!(ctx.pending_error, err::OK);
        assert_eq!(ctx.text, "");
        assert_eq!(out.kind(), crate::kind::STR);
        let read = heap::with_string_handle(&mut ctx, out.payload, <[u8]>::to_vec)
            .expect("the taken string is live");
        assert_eq!(read, b"type error: negative");
        // SAFETY: `out` is the string box R42 built.
        assert_eq!(
            unsafe { crate::azro_err_restore(&mut *ctx, err::TYPE, &out) },
            err::TYPE
        );
        assert_eq!(ctx.pending_error, err::TYPE);
        assert_eq!(ctx.text, "type error: negative");
        // SAFETY: the payload of `out` is the slot R42 rooted.
        assert_eq!(
            unsafe { crate::azro_rt_release_handle(&mut *ctx, out.payload) },
            err::OK
        );
    }

    #[test]
    fn the_take_hands_the_text_back_as_a_managed_string_and_clears_the_slot() {
        in_child_process(
            "the_take_hands_the_text_back_as_a_managed_string_and_clears_the_slot",
            take_scenario,
        );
    }

    /// With nothing pending, R42 records the internal error and leaves the
    /// slot of the caller untouched. The thread is bound to the heap: without
    /// the guard the take would build the empty string and answer `AZ_OK`.
    #[test]
    fn the_take_with_nothing_pending_is_an_internal_error_and_leaves_the_slot_untouched() {
        in_child_process(
            "the_take_with_nothing_pending_is_an_internal_error_and_leaves_the_slot_untouched",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let mut out = crate::AzroValue {
                    meta: 0x1234,
                    payload: 0x5678,
                };
                // SAFETY: `ctx` is a live thread state bound to the heap; `out` is
                // a 16-byte slot of the caller.
                assert_eq!(
                    unsafe { crate::azro_err_take(&mut *ctx, &mut out) },
                    err::INTERNAL
                );
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert_eq!((out.meta, out.payload), (0x1234, 0x5678));
                assert_eq!(ctx.roots().live_slots(), 0);
            },
        );
    }

    /// The same take under the hook that collects before every allocation:
    /// the entry holds no managed object across the allocation of its result.
    #[test]
    fn the_take_allocates_its_string_under_a_collection_before_every_allocation() {
        in_child_process_with(
            "the_take_allocates_its_string_under_a_collection_before_every_allocation",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            take_scenario,
        );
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
            // A new object holds no reference count until a pause sees it
            // rooted (the birth rule): it is live for the collector after
            // that pause, at the address the pause gave it.
            assert!(!heap::is_live(reference_of(&mut ctx, &string)));
            heap::collect(&mut ctx).expect("the collection runs");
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
            // The old copy is a forwarding pointer to the new one; MMTk
            // reports a forwarded copy as live until its block is recycled,
            // so the oracle of a reclamation is the current address.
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
            heap::collect(&mut ctx).expect("the collection runs");
            // The address the first pause gave the object: a rooted object
            // moves there, and it is the address the next pause reclaims.
            let reference = reference_of(&mut ctx, &string);
            assert!(heap::is_live(reference));
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            assert_eq!(ctx.roots().live_slots(), 0);
            heap::collect(&mut ctx).expect("the collection runs");
            assert!(!heap::is_live(reference));
            assert_eq!(ctx.pending_error, err::OK);
        });
    }

    /// An element kept alive only by the reference word of a storage survives
    /// a pause after its own handle is released, and the list and its element
    /// are reclaimed together (T3 of the review of VERIFY-18).
    #[test]
    fn acyclic_pair_survives_and_is_reclaimed_together() {
        in_child_process("acyclic_pair_survives_and_is_reclaimed_together", || {
            let mut ctx = bound(HEAP_BYTES);
            let text = b"the element";
            let string = heap::new_string(&mut ctx, text).expect("the string is allocated");
            let list = heap::new_list(&mut ctx, 4).expect("the list is allocated");
            let element =
                heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &string));
            assert_eq!(heap::list_append(&mut ctx, &list, element), Ok(None));
            heap::collect(&mut ctx).expect("the collection runs");
            // The handle slot and the reference word were both rewritten to
            // the moved objects.
            assert_eq!(
                heap::list_get(&mut ctx, &list, 0).expect("the element reads"),
                heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &string))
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

    /// Two lists that contain each other hold a reference count each; only
    /// the tracing of a full pause finds the pair unreachable.
    #[test]
    fn cycle_is_reclaimed_by_a_full_pause() {
        in_child_process("cycle_is_reclaimed_by_a_full_pause", || {
            let mut ctx = bound(HEAP_BYTES);
            let first = heap::new_list(&mut ctx, 4).expect("the first list");
            let second = heap::new_list(&mut ctx, 4).expect("the second list");
            let a = reference_of(&mut ctx, &first);
            let b = reference_of(&mut ctx, &second);
            // The store of each reference word runs the write barrier of LXR,
            // which reaches the per-field side metadata through the address
            // of the slot.
            heap::list_append(
                &mut ctx,
                &first,
                heap::Element::referenced(crate::kind::LIST, b),
            )
            .expect("the first store");
            heap::list_append(
                &mut ctx,
                &second,
                heap::Element::referenced(crate::kind::LIST, a),
            )
            .expect("the second store");
            heap::collect(&mut ctx).expect("the collection runs");
            // The addresses the pause gave the two containers.
            let a = reference_of(&mut ctx, &first);
            let b = reference_of(&mut ctx, &second);
            assert!(heap::is_live(a) && heap::is_live(b));
            assert_eq!(
                heap::list_get(&mut ctx, &first, 0).expect("reads"),
                heap::Element::referenced(crate::kind::LIST, b)
            );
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
            assert_eq!(
                heap::collect(&mut late),
                Err(HeapError::Unavailable { cause: None })
            );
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

    /// The string a box of kind `AZVK_STR` names, read through its handle;
    /// the box carries its byte length above the kind byte, as R18 writes it
    /// (3.3: the length in bits 8 to 63 of `meta`, as the box
    /// `AZVK_STR_STATIC` carries it).
    fn bytes_of_box(ctx: &mut AzroThread, value: &crate::AzroValue) -> Vec<u8> {
        assert_eq!(value.kind(), crate::kind::STR);
        let bytes = heap::with_string_handle(ctx, value.payload, |bytes| bytes.to_vec())
            .expect("the handle names a live string");
        assert_eq!((value.meta >> 8) as usize, bytes.len());
        bytes
    }

    /// R22 on two boxes, through the service of the ABI.
    fn cmp_boxes(ctx: &mut AzroThread, a: &crate::AzroValue, b: &crate::AzroValue) -> i64 {
        // SAFETY: `ctx` and the boxes are live and owned by the caller.
        unsafe { crate::azro_str_cmp(ctx, a as *const _, b as *const _) }
    }

    /// The six predicates of the language on an order: `==`, `!=`, `<`,
    /// `<=`, `>` and `>=` are the order compared with 0.
    fn predicates(order: i64) -> [bool; 6] {
        [
            order == 0,
            order != 0,
            order < 0,
            order <= 0,
            order > 0,
            order >= 0,
        ]
    }

    /// A built string: R18 on the two static boxes `left` and `right`.
    fn built(ctx: &mut AzroThread, left: &[u8], right: &[u8]) -> crate::AzroValue {
        let (status, out) = concat_boxes(ctx, &static_box(left), &static_box(right));
        assert_eq!(status, err::OK);
        out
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

    /// R12 concatenates two string boxes through R18 and repeats a string
    /// through R55 (AZ-0354; B-74): the result is a managed string whose
    /// handle the caller releases through R19; 1,000 calls leave the root
    /// structure of the thread at its count before the calls.
    #[test]
    fn dy_binop_concatenates_repeats_and_releases() {
        in_child_process("dy_binop_concatenates_repeats_and_releases", || {
            let mut ctx = bound(HEAP_BYTES);
            let before = ctx.roots().live_slots();
            let left = static_box(b"ab");
            let right = static_box(b"cd");
            let three = crate::AzroValue {
                meta: u64::from(crate::kind::INT),
                payload: 3,
            };
            let zero = || crate::AzroValue {
                meta: 0,
                payload: 0,
            };
            for _ in 0..1000 {
                // SAFETY: `ctx` is live and owned by this scenario; the boxes
                // are local and the slots are 16 bytes of this frame.
                unsafe {
                    let mut out = zero();
                    assert_eq!(
                        crate::azro_dy_binop(&mut *ctx, crate::op::ADD, &left, &right, &mut out),
                        err::OK
                    );
                    assert_eq!(out.kind(), crate::kind::STR);
                    assert_eq!(bytes_of_box(&mut ctx, &out), b"abcd");
                    assert_eq!(ctx.roots().live_slots(), before + 1, "the result is rooted");
                    assert_eq!(
                        crate::azro_rt_release_handle(&mut *ctx, out.payload),
                        err::OK
                    );
                    let mut out = zero();
                    assert_eq!(
                        crate::azro_dy_binop(&mut *ctx, crate::op::MUL, &left, &three, &mut out),
                        err::OK
                    );
                    assert_eq!(bytes_of_box(&mut ctx, &out), b"ababab");
                    assert_eq!(
                        crate::azro_rt_release_handle(&mut *ctx, out.payload),
                        err::OK
                    );
                }
            }
            assert_eq!(ctx.roots().live_slots(), before);
        });
    }

    /// R15 on the three collections (AZ-0360): a list, a tuple or a dict is
    /// truthy when it is not empty; the count is read through the handle of
    /// the box, as R24 and R29 read it. The service roots nothing, and a box
    /// whose handle names no live collection is the error 7 of the heap.
    #[test]
    fn dy_truthy_reads_the_collections_through_their_handles() {
        in_child_process(
            "dy_truthy_reads_the_collections_through_their_handles",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let int = crate::AzroValue {
                    meta: u64::from(crate::kind::INT),
                    payload: 1,
                };
                // R15 on `value`: the status and the byte it wrote.
                let truthy = |ctx: &mut AzroThread, value: &crate::AzroValue| {
                    let mut byte = 0x5a;
                    // SAFETY: `ctx` is live and owned by this scenario; the box
                    // is local and `byte` is a byte of this frame.
                    let status = unsafe { crate::azro_dy_truthy(ctx, value, &mut byte) };
                    (status, byte)
                };
                let one = std::slice::from_ref(&int);
                for (name, none, some) in [
                    ("list", list_new(&mut ctx, &[]), list_new(&mut ctx, one)),
                    ("tuple", tuple_new(&mut ctx, &[]), tuple_new(&mut ctx, one)),
                    (
                        "dict",
                        dict_new(&mut ctx, &[], &[]),
                        dict_new(&mut ctx, one, one),
                    ),
                ] {
                    assert_eq!(none.0, err::OK, "{name}");
                    assert_eq!(some.0, err::OK, "{name}");
                    let (status, byte) = truthy(&mut ctx, &none.1);
                    assert_eq!(
                        (status, byte),
                        (err::OK, 0),
                        "{name}: an empty collection is falsy"
                    );
                    let before = ctx.roots().live_slots();
                    let (status, byte) = truthy(&mut ctx, &some.1);
                    assert_eq!(
                        (status, byte),
                        (err::OK, 1),
                        "{name}: a collection of one element is truthy"
                    );
                    assert_eq!(ctx.roots().live_slots(), before, "R15 roots nothing");
                    // A handle released names no live collection: the error 7.
                    assert_eq!(release(&mut ctx, some.1.payload), err::OK);
                    let (status, _) = truthy(&mut ctx, &some.1);
                    assert_eq!(status, err::INTERNAL, "{name}: a stale handle");
                    assert_eq!(release(&mut ctx, none.1.payload), err::OK);
                }
                assert_eq!(ctx.roots().live_slots(), 0);
            },
        );
    }

    /// The dynamic concatenation (AZ-0343; D4 of the plan of the dynamic
    /// values): a function called 1,000 times tests the kind byte of its
    /// unproved operand, concatenates through R18 on the string arm and
    /// releases the handle of the result through R19 at its exit, as the plan
    /// of the releases makes every exit do; on another kind it raises through
    /// R10, which roots nothing. The root structure of the thread ends at its
    /// count before the calls: no handle of a result stays rooted and none is
    /// released twice (the error 7 of R19).
    #[test]
    fn dynamic_concat_releases() {
        in_child_process("dynamic_concat_releases", || {
            let mut ctx = bound(HEAP_BYTES);
            let before = ctx.roots().live_slots();
            let left = static_box(b"x");
            let string = static_box(b"ab");
            let int = crate::AzroValue {
                meta: u64::from(crate::kind::INT),
                payload: 1,
            };
            for n in 0..1000 {
                let operand = if n % 2 == 0 { &string } else { &int };
                // The kind test of the string arm: `AZVK_STR_STATIC` or
                // `AZVK_STR` (3.3 of the ABI; the lowering reads the kind byte
                // alone).
                if matches!(operand.kind(), crate::kind::STR_STATIC | crate::kind::STR) {
                    let (status, out) = concat_boxes(&mut ctx, &left, operand);
                    assert_eq!(status, err::OK, "the string arm concatenates");
                    assert_eq!(bytes_of_box(&mut ctx, &out), b"xab");
                    assert_eq!(ctx.roots().live_slots(), before + 1, "the result is rooted");
                    // The exit of the function releases the handle once.
                    // SAFETY: `ctx` is live and owned by this scenario.
                    unsafe {
                        assert_eq!(
                            crate::azro_rt_release_handle(&mut *ctx, out.payload),
                            err::OK
                        );
                    }
                } else {
                    // The other arm: R10 raises the type error, and the exit
                    // releases the slot of the concatenation, which ran not
                    // and holds no handle.
                    // SAFETY: `ctx` is live and owned by this scenario; the
                    // boxes are local.
                    let status =
                        unsafe { crate::azro_err_type(&mut *ctx, crate::op::ADD, &left, operand) };
                    assert_eq!(status, err::TYPE);
                    assert_eq!(
                        ctx.text,
                        "type error: unsupported operator on str and int: Add"
                    );
                    // SAFETY: `ctx` is live and owned by this scenario.
                    unsafe {
                        assert_eq!(crate::azro_rt_release_handle(&mut *ctx, 0), err::OK);
                    }
                    // A program would end with the error; the scenario goes on.
                    ctx.pending_error = err::OK;
                }
                assert_eq!(ctx.roots().live_slots(), before, "iteration {n}");
            }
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

    // R22, the comparison of two string boxes (AZ-0140).

    /// R22 on two managed strings: two objects of equal content compare
    /// equal, a box and its copy compare equal, and two different strings
    /// give the order of their bytes in both directions; the six predicates
    /// of the order are the comparisons of the interpreter on the two texts;
    /// the service writes no error and roots nothing.
    #[test]
    fn comparison_of_two_managed_strings_reads_both_through_their_handles() {
        in_child_process(
            "comparison_of_two_managed_strings_reads_both_through_their_handles",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let same = built(&mut ctx, b"ab", b"cd");
                let equal = built(&mut ctx, b"a", b"bcd");
                assert_ne!(same.payload, equal.payload, "two objects");
                assert_eq!(cmp_boxes(&mut ctx, &same, &equal), 0);
                assert_eq!(cmp_boxes(&mut ctx, &equal, &same), 0);
                // A box and its copy: one handle, one object.
                let copy = same;
                assert_eq!(cmp_boxes(&mut ctx, &same, &copy), 0);
                // The six orders, on pairs whose order is -1, 0 and 1.
                for (left, right) in [
                    (&b"ab"[..], &b"abc"[..]),
                    (&b"abc"[..], &b"ab"[..]),
                    (&b"b"[..], &b"a"[..]),
                    (&b""[..], &b"a"[..]),
                    (&b""[..], &b""[..]),
                    (&b"\xC3\xA9"[..], &b"z"[..]),
                    (&b"ab\0"[..], &b"ab"[..]),
                ] {
                    let a = built(&mut ctx, left, b"");
                    let b = built(&mut ctx, right, b"");
                    let order = cmp_boxes(&mut ctx, &a, &b);
                    let expected = match left.cmp(right) {
                        std::cmp::Ordering::Less => -1,
                        std::cmp::Ordering::Equal => 0,
                        std::cmp::Ordering::Greater => 1,
                    };
                    assert_eq!(order, expected, "{left:?} and {right:?}");
                    assert_eq!(
                        cmp_boxes(&mut ctx, &b, &a),
                        -expected,
                        "the order is antisymmetric"
                    );
                    let truth = [
                        left == right,
                        left != right,
                        left < right,
                        left <= right,
                        left > right,
                        left >= right,
                    ];
                    assert_eq!(predicates(order), truth, "{left:?} and {right:?}");
                }
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    /// R22 on a built and a static string, in both positions: the managed
    /// operand is read through its handle and the static one from its box;
    /// the empty string compares as the empty string, built or static.
    #[test]
    fn comparison_of_a_built_and_a_static_string_reads_both() {
        in_child_process(
            "comparison_of_a_built_and_a_static_string_reads_both",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let built_abc = built(&mut ctx, b"a", b"bc");
                assert_eq!(cmp_boxes(&mut ctx, &built_abc, &static_box(b"abd")), -1);
                assert_eq!(cmp_boxes(&mut ctx, &static_box(b"abd"), &built_abc), 1);
                assert_eq!(cmp_boxes(&mut ctx, &built_abc, &static_box(b"abc")), 0);
                assert_eq!(cmp_boxes(&mut ctx, &static_box(b"abc"), &built_abc), 0);
                assert_eq!(cmp_boxes(&mut ctx, &built_abc, &static_box(b"ab")), 1);
                // The empty string: built from two empty statics.
                let empty = built(&mut ctx, b"", b"");
                assert_eq!(cmp_boxes(&mut ctx, &empty, &static_box(b"")), 0);
                assert_eq!(cmp_boxes(&mut ctx, &static_box(b""), &empty), 0);
                assert_eq!(cmp_boxes(&mut ctx, &empty, &static_box(b"a")), -1);
                assert_eq!(cmp_boxes(&mut ctx, &static_box(b"a"), &empty), 1);
                assert_eq!(cmp_boxes(&mut ctx, &empty, &built_abc), -1);
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    /// A moving collection between the building and the comparison: the
    /// objects move, the handles do not, and R22 reads the strings through
    /// the handles at the call, so the order is the one before the pause.
    #[test]
    fn comparison_of_managed_strings_survives_a_moving_collection() {
        in_child_process(
            "comparison_of_managed_strings_survives_a_moving_collection",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let less = built(&mut ctx, b"ab", b"");
                let greater = built(&mut ctx, b"ab", b"c");
                let before = [
                    cmp_boxes(&mut ctx, &less, &greater),
                    cmp_boxes(&mut ctx, &greater, &less),
                    cmp_boxes(&mut ctx, &less, &less),
                ];
                assert_eq!(before, [-1, 1, 0]);
                let address = |ctx: &AzroThread, value: &crate::AzroValue| {
                    ctx.roots().load(RootHandle::from_bits(value.payload))
                };
                let old_less = address(&ctx, &less);
                let old_greater = address(&ctx, &greater);
                assert!(heap::collect(&mut ctx).expect("the collection runs"));
                assert_ne!(address(&ctx, &less), old_less, "the object moved");
                assert_ne!(address(&ctx, &greater), old_greater);
                // A copy of a box made before the pause names the same slot.
                let copy = less;
                assert_eq!(cmp_boxes(&mut ctx, &less, &greater), before[0]);
                assert_eq!(cmp_boxes(&mut ctx, &greater, &less), before[1]);
                assert_eq!(cmp_boxes(&mut ctx, &copy, &less), 0);
                assert_eq!(cmp_boxes(&mut ctx, &less, &static_box(b"ab")), 0);
                assert_eq!(cmp_boxes(&mut ctx, &greater, &static_box(b"ab")), 1);
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    /// R22 refuses what generated code never passes: a handle that names no
    /// live slot (the code 7, the order 0), a box of a kind that is not a
    /// string (the code 8), and a box of kind `AZVK_STR` whose handle names
    /// an object of another kind (the code 7). The service allocates nothing
    /// and roots nothing on either path.
    #[test]
    fn comparison_refuses_a_released_handle_and_a_box_that_is_not_a_string() {
        in_child_process(
            "comparison_refuses_a_released_handle_and_a_box_that_is_not_a_string",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let string = built(&mut ctx, b"a", b"b");
                let other = crate::AzroValue {
                    meta: u64::from(crate::kind::INT),
                    payload: 1,
                };
                assert_eq!(cmp_boxes(&mut ctx, &string, &other), 0);
                assert_eq!(ctx.pending_error, err::TYPE);
                assert_eq!(cmp_boxes(&mut ctx, &other, &string), 0);
                assert_eq!(ctx.pending_error, err::TYPE);
                assert_eq!(ctx.roots().live_slots(), 1);
                // A handle to a list container, in a box of kind `AZVK_STR`.
                let list = heap::new_list(&mut ctx, 4).expect("the list");
                let wrong = crate::AzroValue {
                    meta: u64::from(crate::kind::STR) | (1 << 8),
                    payload: list.handle().bits(),
                };
                assert_eq!(cmp_boxes(&mut ctx, &string, &wrong), 0);
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert!(ctx.text.ends_with("it cannot read: internal error: the managed heap failed: a handle to a string names another kind"), "{}", ctx.text);
                assert_eq!(list.remove(&mut ctx), Status::Ok);
                // The released handle: the slot is gone, the box still names it.
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                    err::OK
                );
                assert_eq!(cmp_boxes(&mut ctx, &string, &static_box(b"ab")), 0);
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert_eq!(cmp_boxes(&mut ctx, &static_box(b"ab"), &string), 0);
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert_eq!(ctx.roots().live_slots(), 0);
                // The all-zero handle names no slot.
                let none = crate::AzroValue {
                    meta: u64::from(crate::kind::STR),
                    payload: heap::NO_HANDLE,
                };
                assert_eq!(cmp_boxes(&mut ctx, &none, &none), 0);
                assert_eq!(ctx.pending_error, err::INTERNAL);
            },
        );
    }

    /// A released handle is not live: the object is reclaimed by the next
    /// collection, the handle names no slot afterwards (R19 refuses it with
    /// the code 7), and the handle that names no slot releases nothing.
    #[test]
    fn a_released_handle_is_not_live() {
        in_child_process("a_released_handle_is_not_live", || {
            let mut ctx = bound(HEAP_BYTES);
            let (_, string) = concat_boxes(&mut ctx, &static_box(b"soon "), &static_box(b"free"));
            heap::collect(&mut ctx).expect("the collection runs");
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
                // A heap that holds a string of the limit: ten million bytes.
                let mut ctx = bound(64 * 1024 * 1024);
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
                // A successful service leaves the pending error unchanged
                // (6.1): the refusal above is still recorded in the thread.
                assert_eq!(status, err::OK);
                assert_eq!(ctx.pending_error, 13);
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

    /// T1 of the review of VERIFY-18: live data fills the heap. Every string
    /// stays rooted, so a pause cannot reclaim anything; the pause that runs
    /// before the refusal is seen through the first string, which it moved,
    /// and every string survives it. The refusal is the error 15. (The
    /// scenario `request_larger_than_the_heap_is_the_error_15` takes the
    /// other path: a request larger than the heap is refused before any
    /// collection.)
    ///
    /// The scenario runs in every build. In a debug build of MMTk itself the
    /// dead-cycle sweeper overwrites the header word of a dead string with
    /// `0xdead` before it asks the binding for the size of the object
    /// (`SweepDeadCycles::process_dead_object`, mmtk-core
    /// `plan/lxr/gc_work/mature_sweeping.rs` at the pinned revision), and the
    /// size of an object is in that word: the assertion of `get_current_size`
    /// then stops a GC worker, and the runtime aborts. The workspace manifest
    /// turns the debug assertions of the `mmtk` package off in the dev profile
    /// (`[profile.dev.package.mmtk] debug-assertions = false`, inherited by
    /// the test profile), so MMTk writes nothing there in a debug build
    /// either, as in a release build.
    #[test]
    fn live_data_fills_the_heap_and_the_error_15_follows_a_collection() {
        in_child_process(
            "live_data_fills_the_heap_and_the_error_15_follows_a_collection",
            || {
                let mut ctx = bound(TINY_HEAP_BYTES);
                let text = [b'l'; 4096];
                let (status, first) =
                    concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                assert_eq!(status, err::OK, "a string of 8 KiB");
                let mut strings = vec![first];
                let failure = loop {
                    let (status, next) =
                        concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                    if status != err::OK {
                        break status;
                    }
                    strings.push(next);
                    assert!(strings.len() < 200, "the loop exhausts a heap of 1 MiB");
                };
                assert_eq!(failure, err::OUT_OF_MEMORY);
                assert_eq!(ctx.pending_error, 15);
                assert_eq!(ctx.text, "memory error: out of memory");
                assert!(
                    strings.len() >= 16,
                    "{} strings of 8 KiB are live",
                    strings.len()
                );
                // The pause before the refusal moved the first string.
                let now = ctx
                    .roots()
                    .load(RootHandle::from_bits(first.payload))
                    .expect("the slot");
                assert_ne!(
                    now,
                    ManagedRef::from_bits(0),
                    "the handle still names the first string"
                );
                assert!(heap::is_live(now));
                for string in &strings {
                    let bytes = bytes_of_box(&mut ctx, string);
                    assert_eq!(bytes.len(), 2 * text.len());
                    assert!(bytes.iter().all(|byte| *byte == b'l'));
                }
                // The pause after the refusal keeps them all: they are rooted.
                heap::collect(&mut ctx).expect("a collection runs after the refusal");
                assert_eq!(ctx.roots().live_slots(), strings.len());
                for string in strings {
                    // SAFETY: `ctx` is live and owned by this scenario.
                    assert_eq!(
                        unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                        err::OK
                    );
                }
                heap::collect(&mut ctx).expect("the strings are reclaimed");
                assert!(!heap::is_live(now));
                let (status, _) =
                    concat_boxes(&mut ctx, &static_box(b"still "), &static_box(b"served"));
                assert_eq!(status, err::OK, "the heap serves again");
            },
        );
    }

    /// T2 of the review of VERIFY-18 (condition C1): a critical OOM, the
    /// operating system unable to give the heap memory, ends in an abort,
    /// since MMTk executes `unreachable!()` once the callback returns for
    /// that kind; the heap OOM returns, and the entry answers the error 15.
    /// The real critical path cannot be driven here: the decision is tested
    /// on the two kinds, and the abort in a process of its own.
    #[test]
    fn a_critical_out_of_memory_aborts_and_a_heap_out_of_memory_recovers() {
        use std::os::unix::process::{CommandExt, ExitStatusExt};

        use mmtk::util::alloc::AllocationError;
        assert_eq!(
            heap::out_of_memory_decision(&AllocationError::MmapOutOfMemory),
            heap::OutOfMemory::Abort
        );
        assert_eq!(
            heap::out_of_memory_decision(&AllocationError::HeapOutOfMemory),
            heap::OutOfMemory::Recover
        );
        // The abort ends the process with the signal of an abort.
        if std::env::var(SCENARIO).ok().as_deref()
            == Some("a_critical_out_of_memory_aborts_and_a_heap_out_of_memory_recovers")
        {
            heap::abort_critical_out_of_memory();
        }
        let mut child = Command::new(std::env::current_exe().expect("the test binary"));
        child
            .args([
                "--exact",
                "heap::tests::scenarios::a_critical_out_of_memory_aborts_and_a_heap_out_of_memory_recovers",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(
                SCENARIO,
                "a_critical_out_of_memory_aborts_and_a_heap_out_of_memory_recovers",
            );
        // The child aborts on purpose. It starts with core dumps turned off,
        // so a run of the suite leaves no core file in the tree of the
        // package, where a commit would stage it.
        // SAFETY: between the fork and the exec the closure does nothing but
        // lower one resource limit of the child, through two system calls
        // that are safe to make there.
        unsafe {
            child.pre_exec(|| {
                let mut limit = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                if libc::getrlimit(libc::RLIMIT_CORE, &mut limit) != 0 || {
                    limit.rlim_cur = 0;
                    libc::setrlimit(libc::RLIMIT_CORE, &limit) != 0
                } {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        let output = child.output().expect("the child process starts");
        assert!(!output.status.success(), "the child aborted");
        assert_eq!(output.status.signal(), Some(6), "SIGABRT");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(
                "the operating system cannot give the managed heap more memory; aborting"
            ),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    /// T4 of the review of VERIFY-18: a string above 16 KiB takes the
    /// large-object path of the plan, since the Immix allocator refuses that
    /// size: built by R18 and by `new_string`, read back equal, and kept
    /// through a forced collection.
    #[test]
    fn a_string_above_sixteen_kib_takes_the_large_object_path() {
        in_child_process(
            "a_string_above_sixteen_kib_takes_the_large_object_path",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let small = heap::new_string(&mut ctx, b"small").expect("a small string");
                let a = [b'a'; 10_000];
                let b = [b'b'; 10_000];
                let (status, wide) = concat_boxes(&mut ctx, &static_box(&a), &static_box(&b));
                assert_eq!(status, err::OK);
                let bytes = bytes_of_box(&mut ctx, &wide);
                assert_eq!(bytes.len(), 20_000);
                assert!(bytes[..10_000].iter().all(|byte| *byte == b'a'));
                assert!(bytes[10_000..].iter().all(|byte| *byte == b'b'));
                let huge = vec![7u8; 100_000];
                let string = heap::new_string(&mut ctx, &huge).expect("a string of 100 KiB");
                assert_eq!(bytes_of(&mut ctx, &string), huge);
                heap::collect(&mut ctx).expect("the collection runs");
                assert_eq!(bytes_of_box(&mut ctx, &wide).len(), 20_000);
                assert_eq!(bytes_of(&mut ctx, &string), huge);
                assert!(heap::is_live(reference_of(&mut ctx, &string)));
                // The boundary: 16 KiB exactly stays on the Immix path and
                // 16 KiB and one byte takes the other; both are served.
                for len in [16 * 1024 - 8, 16 * 1024 - 8 + 1, 16 * 1024, 16 * 1024 + 1] {
                    let text = vec![b'x'; len];
                    let string = heap::new_string(&mut ctx, &text).expect("the string");
                    assert_eq!(bytes_of(&mut ctx, &string).len(), len);
                    assert_eq!(string.remove(&mut ctx), Status::Ok);
                }
                assert_eq!(ctx.pending_error, err::OK);
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, wide.payload) },
                    err::OK
                );
                assert_eq!(string.remove(&mut ctx), Status::Ok);
                assert_eq!(small.remove(&mut ctx), Status::Ok);
            },
        );
    }

    // The chunk map of the Immix space and the pauses of the plan.

    /// A collection requested before the first allocation of the process is
    /// deferred: the Immix space holds no chunk yet, and MMTk cannot schedule
    /// a pause over an empty chunk map (`generate_tasks_batched` iterates
    /// with a step of zero, `util/heap/chunk_map.rs` at the pinned revision).
    /// The request answers `false` and leaves no error. The first allocation
    /// of the process is preceded by one allocation in the Immix space,
    /// whatever its own space is, so the request that follows it runs; here
    /// the first allocation of the program is a large object.
    #[test]
    fn a_collection_requested_before_the_first_allocation_is_deferred() {
        in_child_process(
            "a_collection_requested_before_the_first_allocation_is_deferred",
            || {
                let mut ctx = bound(HEAP_BYTES);
                assert_eq!(heap::collect(&mut ctx), Ok(false));
                assert_eq!(heap::collect(&mut ctx), Ok(false));
                assert_eq!(ctx.pending_error, err::OK);
                assert_eq!(ctx.roots().live_slots(), 0);
                // The first allocation goes to the large-object space: the
                // pause requested after it still runs.
                let a = [b'a'; 20_000];
                let (status, wide) = concat_boxes(&mut ctx, &static_box(&a), &static_box(&a));
                assert_eq!(status, err::OK);
                assert!(heap::collect(&mut ctx).expect("the collection runs"));
                assert_eq!(bytes_of_box(&mut ctx, &wide).len(), 40_000);
                assert_eq!(ctx.pending_error, err::OK);
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, wide.payload) },
                    err::OK
                );
            },
        );
    }

    /// Large objects alone under a tiny heap: none of the allocations of the
    /// program goes to the Immix space, and the pauses the large-object space
    /// requests still run, since the first allocation of the process makes
    /// the chunk map of Immix non-empty. A loop that drops each large string
    /// runs far past the point where a heap that never collected would be
    /// exhausted.
    #[test]
    fn large_objects_alone_are_collected_under_a_tiny_heap() {
        in_child_process(
            "large_objects_alone_are_collected_under_a_tiny_heap",
            || {
                let mut ctx = bound(TINY_HEAP_BYTES);
                let text = [b'L'; 20_000];
                // A heap of 1 MiB holds about twenty-five strings of 40 KiB.
                let rounds = 200;
                let mut previous: Option<crate::AzroValue> = None;
                for _ in 0..rounds {
                    let (status, next) =
                        concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                    assert_eq!(status, err::OK, "the heap collects the dropped strings");
                    assert_eq!(bytes_of_box(&mut ctx, &next).len(), 2 * text.len());
                    if let Some(previous) = previous {
                        // SAFETY: `ctx` is live and owned by this scenario.
                        assert_eq!(
                            unsafe { crate::azro_rt_release_handle(&mut *ctx, previous.payload) },
                            err::OK
                        );
                    }
                    previous = Some(next);
                    assert_eq!(ctx.roots().live_slots(), 1, "one string is live at a time");
                }
                assert_eq!(ctx.pending_error, err::OK);
                if let Some(previous) = previous {
                    // SAFETY: `ctx` is live and owned by this scenario.
                    assert_eq!(
                        unsafe { crate::azro_rt_release_handle(&mut *ctx, previous.payload) },
                        err::OK
                    );
                }
            },
        );
    }

    /// Live large objects alone fill the heap: every string is rooted and
    /// none is in the Immix space, and the refusal is still the error 15
    /// after the collection the large-object space requested. While they are
    /// live there is no page left for the block the Immix space would need,
    /// so even a small string is refused; once they are released and the
    /// next pause has reclaimed them, the heap serves again.
    #[test]
    fn live_large_objects_alone_fill_the_heap_with_the_error_15() {
        in_child_process(
            "live_large_objects_alone_fill_the_heap_with_the_error_15",
            || {
                let mut ctx = bound(TINY_HEAP_BYTES);
                let text = [b'L'; 20_000];
                let mut strings = Vec::new();
                let failure = loop {
                    let (status, next) =
                        concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                    if status != err::OK {
                        break status;
                    }
                    strings.push(next);
                    assert!(strings.len() < 64, "the loop exhausts a heap of 1 MiB");
                };
                assert_eq!(failure, err::OUT_OF_MEMORY);
                assert_eq!(ctx.pending_error, 15);
                assert_eq!(ctx.text, "memory error: out of memory");
                assert!(
                    strings.len() >= 8,
                    "{} strings of 40 KiB are live",
                    strings.len()
                );
                for string in &strings {
                    let bytes = bytes_of_box(&mut ctx, string);
                    assert_eq!(bytes.len(), 2 * text.len());
                    assert!(bytes.iter().all(|byte| *byte == b'L'));
                }
                // Even a small string is refused while the heap is full.
                let (status, _) =
                    concat_boxes(&mut ctx, &static_box(b"still "), &static_box(b"served"));
                assert_eq!(status, err::OUT_OF_MEMORY, "no page is free");
                assert_eq!(ctx.roots().live_slots(), strings.len());
                for string in &strings {
                    // SAFETY: `ctx` is live and owned by this scenario.
                    assert_eq!(
                        unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                        err::OK
                    );
                }
                assert_eq!(ctx.roots().live_slots(), 0);
                heap::collect(&mut ctx).expect("the strings are reclaimed");
                // The heap serves again.
                let (status, small) =
                    concat_boxes(&mut ctx, &static_box(b"still "), &static_box(b"served"));
                assert_eq!(status, err::OK, "the heap serves again");
                assert_eq!(bytes_of_box(&mut ctx, &small), b"still served");
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, small.payload) },
                    err::OK
                );
            },
        );
    }

    /// T8 of the review of VERIFY-18 (condition C2): a second `bind` of a
    /// thread state that is bound already is refused with the error 7 and
    /// leaves the one mutator in place; the unbind of a thread that was
    /// never bound does nothing; the heap still serves and a pause still
    /// ends after the refusal.
    #[test]
    fn a_second_bind_is_refused_and_the_unbind_of_a_never_bound_thread_is_a_no_op() {
        in_child_process(
            "a_second_bind_is_refused_and_the_unbind_of_a_never_bound_thread_is_a_no_op",
            || {
                let mut ctx = bound(HEAP_BYTES);
                assert_eq!(heap::number_of_mutators(), 1);
                let error = heap::bind(&mut ctx).expect_err("the thread is bound already");
                assert_eq!(
                    error,
                    HeapError::Runtime(
                        "the thread is bound to the managed heap already".to_owned()
                    )
                );
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert_eq!(heap::number_of_mutators(), 1);
                let mut never = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
                heap::unbind(&mut never);
                assert_eq!(never.pending_error, err::OK);
                // The heap serves, and the pause ends: one mutator, parked once.
                let string = heap::new_string(&mut ctx, b"bound once").expect("the string");
                assert!(heap::collect(&mut ctx).expect("the collection runs"));
                assert_eq!(bytes_of(&mut ctx, &string), b"bound once");
                assert_eq!(string.remove(&mut ctx), Status::Ok);
            },
        );
    }

    /// T10 of the review of VERIFY-18: the entries of the heap answer the
    /// error 7, never a panic, for a handle that names no live slot, a handle
    /// to an object of another kind and a null reference.
    #[test]
    fn the_entries_refuse_a_removed_handle_a_wrong_kind_and_a_null_reference_with_the_error_7() {
        in_child_process(
            "the_entries_refuse_a_removed_handle_a_wrong_kind_and_a_null_reference_with_the_error_7",
            || {
                let mut ctx = bound(HEAP_BYTES);
                let (_, string) = concat_boxes(&mut ctx, &static_box(b"a"), &static_box(b"b"));
                let stale = RootHandle::from_bits(string.payload);
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                    err::OK
                );
                // A removed handle.
                assert!(matches!(
                    heap::with_string_handle(&mut ctx, string.payload, |_| 1),
                    Err(HeapError::Runtime(_))
                ));
                assert_eq!(ctx.pending_error, err::INTERNAL);
                assert!(matches!(
                    heap::concat(
                        &mut ctx,
                        heap::StringOperand::Handle(string.payload),
                        heap::StringOperand::Static(b"c"),
                    ),
                    Err(HeapError::Runtime(_))
                ));
                assert_eq!(
                    ctx.roots().live_slots(),
                    0,
                    "the failed concatenation rooted nothing"
                );
                // A handle to an object of another kind: a list container.
                let list = heap::new_list(&mut ctx, 4).expect("the list");
                let list_handle = list.handle().bits();
                assert!(matches!(
                    heap::with_string_handle(&mut ctx, list_handle, |_| 1),
                    Err(HeapError::Runtime(_))
                ));
                let list_reference = reference_of(&mut ctx, &list);
                // A wrapper of the string type over the same slot: the kind
                // is read from the object, not from the wrapper.
                let wrongly_typed = crate::explicit::rooted::Rooted::<ManagedString>::register(
                    &mut ctx,
                    list_reference,
                );
                assert!(matches!(
                    heap::with_string_bytes(&mut ctx, &wrongly_typed, |_| 1),
                    Err(HeapError::Runtime(_))
                ));
                assert_eq!(wrongly_typed.remove(&mut ctx), Status::Ok);
                assert_eq!(list.remove(&mut ctx), Status::Ok);
                // A null reference.
                let null = ManagedRef::from_bits(0);
                assert!(matches!(heap::load_slot(null), Err(HeapError::Runtime(_))));
                // The all-zero handle names no slot: a release of it is not
                // an error, and the other entries refuse it.
                assert!(matches!(
                    heap::with_string_handle(&mut ctx, heap::NO_HANDLE, |_| 1),
                    Err(HeapError::Runtime(_))
                ));
                assert_eq!(heap::release(&mut ctx, heap::NO_HANDLE), Ok(()));
                assert!(!heap::is_live(null));
                // A handle of another generation of a reused slot.
                assert!(matches!(
                    heap::with_string_handle(&mut ctx, stale.bits() + (1 << 32), |_| 1),
                    Err(HeapError::Runtime(_))
                ));
                assert_eq!(ctx.roots().live_slots(), 0);
                assert_eq!(ctx.pending_error, err::INTERNAL);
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
                let mut ctx = bound(HEAP_BYTES);
                assert!(heap::collect_before_alloc());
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
                assert_eq!(bytes_of_box(&mut ctx, &first), b"abcd");
                assert_eq!(bytes_of_box(&mut ctx, &second), b"abcdef");
                let (_, third) = concat_boxes(&mut ctx, &static_box(b"x"), &second);
                assert_eq!(bytes_of_box(&mut ctx, &third), b"xabcdef");
                assert_eq!(ctx.roots().live_slots(), 3);
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    /// The size of the heap comes from the environment of the program, which
    /// R1 alone reads: with `AZRO_HEAP_BYTES=1m` the heap R1 starts holds
    /// 512 KiB and refuses 2 MiB with the error 15, where the default of
    /// 256 MiB serves both.
    #[test]
    fn the_heap_size_of_the_environment_reaches_the_collector() {
        in_child_process_with(
            "the_heap_size_of_the_environment_reaches_the_collector",
            &[(heap::HEAP_BYTES_ENV, "1m")],
            || {
                // SAFETY: R1 is called as a program calls it: once, before
                // any other service, on this thread.
                let ctx = unsafe { crate::azro_rt_init(crate::ABI_VERSION_1) };
                // SAFETY: `ctx` is the pointer R1 returned; it is live until
                // R2 below, on this thread.
                let ctx = unsafe { &mut *ctx };
                let half = vec![7u8; 512 * 1024];
                let string = heap::new_string(ctx, &half).expect("half of the heap");
                assert_eq!(bytes_of(ctx, &string), half);
                assert_eq!(string.remove(ctx), Status::Ok);
                let twice = vec![7u8; 2 * 1024 * 1024];
                let error = heap::new_string(ctx, &twice).expect_err("larger than the heap");
                assert_eq!(error, HeapError::OutOfMemory);
                assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
                assert_eq!(ctx.text, "memory error: out of memory");
                // SAFETY: `ctx` is the pointer R1 returned; R2 ends it.
                unsafe { crate::azro_rt_shutdown(ctx) };
            },
        );
    }

    /// The heap refuses a size below its minimum itself, whoever asks: the
    /// refusal comes before the collector exists, names the minimum, and
    /// leaves the heap uninitialised, so the next size is served.
    #[test]
    fn a_size_below_the_minimum_is_refused_before_the_collector_exists() {
        in_child_process(
            "a_size_below_the_minimum_is_refused_before_the_collector_exists",
            || {
                let below = heap::MIN_HEAP_BYTES - 4096;
                assert_eq!(
                    heap::initialize(below),
                    Err(HeapError::HeapTooSmall {
                        requested: below,
                        minimum: heap::MIN_HEAP_BYTES,
                    })
                );
                assert_eq!(heap::number_of_mutators(), 0, "no collector was started");
                let mut ctx = bound(heap::MIN_HEAP_BYTES);
                let string = heap::new_string(&mut ctx, b"served").expect("the string");
                assert!(heap::collect(&mut ctx).expect("the collection runs"));
                assert_eq!(bytes_of(&mut ctx, &string), b"served");
                assert_eq!(ctx.pending_error, err::OK);
            },
        );
    }

    /// The smallest heap the collector serves, at [`heap::MIN_HEAP_BYTES`]: a
    /// string is allocated and survives a collection; a loop of garbage is
    /// reclaimed by the pauses the heap requests by itself; a large object is
    /// served after that churn and in a loop of its own; live data that fills
    /// the heap, small or large, is refused with the error 15; and the heap
    /// serves again. Below this size the collector at the pinned revision
    /// never ends a pause for some of these workloads (the mutator parked,
    /// the GC workers spinning), which is why every smaller size is refused.
    #[test]
    fn the_smallest_heap_allocates_and_collects() {
        in_child_process("the_smallest_heap_allocates_and_collects", || {
            let mut ctx = bound(heap::MIN_HEAP_BYTES);
            let text = b"smallest";
            let string = heap::new_string(&mut ctx, text).expect("the string is allocated");
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            assert_eq!(bytes_of(&mut ctx, &string), text);
            assert!(heap::is_live(reference_of(&mut ctx, &string)));
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            // Garbage: one string live at a time, far more allocated than the
            // heap holds, so the pauses the heap requests reclaim it.
            let mut keep: Option<crate::explicit::rooted::Rooted<ManagedString>> = None;
            for round in 0..20_000u32 {
                let next =
                    heap::new_string(&mut ctx, &[round as u8; 64]).expect("the loop allocates");
                if let Some(previous) = keep.replace(next) {
                    assert_eq!(previous.remove(&mut ctx), Status::Ok);
                }
            }
            if let Some(previous) = keep.take() {
                assert_eq!(previous.remove(&mut ctx), Status::Ok);
            }
            // A large object after the churn, then a loop of large objects
            // with churn of small strings: one of each live at a time.
            let text = [b'L'; 20_000];
            let (status, wide) = concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
            assert_eq!(status, err::OK, "a large object after the churn");
            assert_eq!(bytes_of_box(&mut ctx, &wide).len(), 2 * text.len());
            // SAFETY: `ctx` is live and owned by this scenario.
            assert_eq!(
                unsafe { crate::azro_rt_release_handle(&mut *ctx, wide.payload) },
                err::OK
            );
            let mut keep: Option<crate::AzroValue> = None;
            for round in 0..400u32 {
                let (status, next) = concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                assert_eq!(status, err::OK, "a large object in the loop, round {round}");
                let small =
                    heap::new_string(&mut ctx, &[round as u8; 64]).expect("the small string");
                assert_eq!(small.remove(&mut ctx), Status::Ok);
                if let Some(previous) = keep.replace(next) {
                    // SAFETY: `ctx` is live and owned by this scenario.
                    assert_eq!(
                        unsafe { crate::azro_rt_release_handle(&mut *ctx, previous.payload) },
                        err::OK
                    );
                }
            }
            if let Some(previous) = keep.take() {
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, previous.payload) },
                    err::OK
                );
            }
            // Live large objects fill the heap: the refusal is the error 15.
            let mut strings = Vec::new();
            let failure = loop {
                let (status, next) = concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                if status != err::OK {
                    break status;
                }
                strings.push(next);
                assert!(strings.len() < 100, "the loop exhausts the heap");
            };
            assert_eq!(failure, err::OUT_OF_MEMORY);
            assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
            for string in &strings {
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                    err::OK
                );
            }
            heap::collect(&mut ctx).expect("the strings are reclaimed");
            // Live small strings fill the heap as well.
            let text = [b'l'; 4096];
            let (status, first) = concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
            assert_eq!(status, err::OK, "a string of 8 KiB");
            let mut strings = vec![first];
            let failure = loop {
                let (status, next) = concat_boxes(&mut ctx, &static_box(&text), &static_box(&text));
                if status != err::OK {
                    break status;
                }
                strings.push(next);
                assert!(strings.len() < 100, "the loop exhausts the heap");
            };
            assert_eq!(failure, err::OUT_OF_MEMORY);
            assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
            assert_eq!(ctx.text, "memory error: out of memory");
            for string in &strings {
                // SAFETY: `ctx` is live and owned by this scenario.
                assert_eq!(
                    unsafe { crate::azro_rt_release_handle(&mut *ctx, string.payload) },
                    err::OK
                );
            }
            heap::collect(&mut ctx).expect("the strings are reclaimed");
            // The heap serves again.
            let (status, small) =
                concat_boxes(&mut ctx, &static_box(b"still "), &static_box(b"served"));
            assert_eq!(status, err::OK, "the heap serves again");
            assert_eq!(bytes_of_box(&mut ctx, &small), b"still served");
            // SAFETY: `ctx` is live and owned by this scenario.
            assert_eq!(
                unsafe { crate::azro_rt_release_handle(&mut *ctx, small.payload) },
                err::OK
            );
            assert_eq!(ctx.roots().live_slots(), 0);
        });
    }

    // The storage objects of a list (slice 4a): every scenario runs with a
    // collection before every allocation, then without the hook.

    /// Appends the string `string` names to `list` as a reference element.
    fn append_string(
        ctx: &mut AzroThread,
        list: &crate::explicit::rooted::Rooted<crate::heap::ManagedList>,
        string: &crate::explicit::rooted::Rooted<ManagedString>,
    ) -> Result<Option<ManagedRef>, HeapError> {
        let element = heap::Element::referenced(crate::kind::STR, reference_of(ctx, string));
        heap::list_append(ctx, list, element)
    }

    /// An integer element.
    fn int(value: u64) -> heap::Element {
        heap::Element::immediate(u64::from(crate::kind::INT), value)
    }

    /// The word at `offset` of the live object `reference` names.
    fn word_at(reference: ManagedRef, offset: usize) -> u64 {
        // SAFETY: the reference names a live object whose extent covers the
        // word at `offset`.
        unsafe { std::ptr::read((reference.bits() as usize + offset) as *const u64) }
    }

    /// The strings of `list` from `first`, each read through a new root, and
    /// compared with `texts`.
    fn strings_read_back(
        ctx: &mut AzroThread,
        list: &crate::explicit::rooted::Rooted<crate::heap::ManagedList>,
        first: usize,
        texts: &[&[u8]],
    ) {
        for (position, text) in texts.iter().enumerate() {
            let element = heap::list_get(ctx, list, first + position).expect("the element reads");
            assert_eq!(element.meta, u64::from(crate::kind::STR));
            let again =
                crate::explicit::rooted::Rooted::<ManagedString>::register(ctx, element.reference);
            assert_eq!(&bytes_of(ctx, &again)[..], *text);
            assert_eq!(again.remove(ctx), Status::Ok);
        }
    }

    /// The reference of the element at `index` of `list`, as the heap holds
    /// it: what the scan of a storage hands the collector.
    fn reference_at(
        ctx: &mut AzroThread,
        list: &crate::explicit::rooted::Rooted<crate::heap::ManagedList>,
        index: usize,
    ) -> ManagedRef {
        heap::list_get(ctx, list, index)
            .expect("the element reads")
            .reference
    }

    /// (1) An object kept alive only by the reference word of a storage
    /// survives a pause after its own handle is released, and goes with the
    /// list when nothing names it.
    ///
    /// C1 of the review VERIFY-32 binds the barrier of `store_element_words`:
    /// one allocation falls between `new_list` and the first append, so under
    /// the hook a pause promotes the storage before any store into it, and the
    /// barrier is the only thing that counts the edge (the promotion scan of a
    /// storage allocated since the last pause would count it without the
    /// barrier). C2 binds the first and the last word of the scan: a reference
    /// element sits at index 0 and at the last slot of the capacity, each
    /// live through the storage alone after a pause.
    fn element_kept_by_a_storage_survives() {
        let mut ctx = bound(HEAP_BYTES);
        let text = b"kept by the storage alone";
        let last_text = b"kept by the last word of the storage";
        let list = heap::new_list(&mut ctx, 4).expect("the list");
        // C1: an allocation between the creation and the stores.
        let filler = heap::new_string(&mut ctx, b"filler").expect("the filler");
        assert_eq!(filler.remove(&mut ctx), Status::Ok);
        let string = heap::new_string(&mut ctx, text).expect("the string");
        append_string(&mut ctx, &list, &string).expect("the append");
        assert_eq!(string.remove(&mut ctx), Status::Ok);
        for value in 0..2u64 {
            heap::list_append(&mut ctx, &list, int(value)).expect("the append");
        }
        let last = heap::new_string(&mut ctx, last_text).expect("the last string");
        append_string(&mut ctx, &list, &last).expect("the append");
        assert_eq!(last.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 1);
        heap::collect(&mut ctx).expect("the pause");
        heap::collect(&mut ctx).expect("a second pause");
        strings_read_back(&mut ctx, &list, 0, &[&text[..]]);
        strings_read_back(&mut ctx, &list, 3, &[&last_text[..]]);
        let string_address = reference_at(&mut ctx, &list, 0);
        let last_address = reference_at(&mut ctx, &list, 3);
        // C2: the first and the last reference words of the storage are
        // scanned: both elements are live through the storage alone.
        assert!(
            heap::is_live(string_address),
            "the first reference word keeps its element"
        );
        assert!(
            heap::is_live(last_address),
            "the last reference word keeps its element"
        );
        let list_address = reference_of(&mut ctx, &list);
        assert_eq!(list.remove(&mut ctx), Status::Ok);
        heap::collect(&mut ctx).expect("the pause");
        assert!(!heap::is_live(list_address));
        assert!(!heap::is_live(string_address));
        assert!(!heap::is_live(last_address));
    }

    /// (2) A list filled and grown four times reads back in order, and the
    /// handle of its container resolves after every growth.
    fn a_list_grows_four_times_and_reads_back() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 4).expect("the list");
        let mut growths = 0;
        for value in 0..40u64 {
            if heap::list_append(&mut ctx, &list, int(value))
                .expect("the append")
                .is_some()
            {
                growths += 1;
                assert_eq!(
                    heap::list_len(&mut ctx, &list).expect("the handle resolves"),
                    (value + 1) as usize
                );
            }
        }
        assert_eq!(growths, 4);
        for value in 0..40u64 {
            let element = heap::list_get(&mut ctx, &list, value as usize).expect("reads");
            assert_eq!(
                (element.meta, element.payload, element.reference.bits()),
                (u64::from(crate::kind::INT), value, 0)
            );
        }
        // Reference elements across the growths: their handles are released
        // before the list reads them again.
        let texts: Vec<Vec<u8>> = (0..6u8).map(|i| vec![b'a' + i; 3]).collect();
        for text in &texts {
            let string = heap::new_string(&mut ctx, text).expect("the string");
            append_string(&mut ctx, &list, &string).expect("the append");
            assert_eq!(string.remove(&mut ctx), Status::Ok);
        }
        heap::collect(&mut ctx).expect("the pause");
        let texts: Vec<&[u8]> = texts.iter().map(Vec::as_slice).collect();
        strings_read_back(&mut ctx, &list, 40, &texts);
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(46));
        assert!(matches!(
            heap::list_get(&mut ctx, &list, 46),
            Err(HeapError::Runtime(_))
        ));
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(list.remove(&mut ctx), Status::Ok);
    }

    /// (3) The old storage of a growth is named by nothing after the growth:
    /// the next pause reclaims it, and the list is intact (A6).
    fn the_old_storage_of_a_growth_is_reclaimed() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 4).expect("the list");
        for value in 0..4u64 {
            assert_eq!(heap::list_append(&mut ctx, &list, int(value)), Ok(None));
        }
        let old = heap::list_append(&mut ctx, &list, int(4))
            .expect("the growth")
            .expect("the list grew");
        // The reference the growth returned is the address the old storage
        // has after the pause that preceded the allocation: a forwarded copy
        // would answer live for ever (RTMEM-16 F5).
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(!heap::is_live(old), "the old storage is reclaimed");
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(5));
        for value in 0..5u64 {
            assert_eq!(
                heap::list_get(&mut ctx, &list, value as usize)
                    .expect("reads")
                    .payload,
                value
            );
        }
        assert_eq!(list.remove(&mut ctx), Status::Ok);
    }

    /// (4) A list that contains itself, kept by nothing, is reclaimed by a
    /// full pause: the container and its storage (A6).
    fn a_list_that_contains_itself_is_reclaimed() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 4).expect("the list");
        let itself = reference_of(&mut ctx, &list);
        heap::list_append(
            &mut ctx,
            &list,
            heap::Element::referenced(crate::kind::LIST, itself),
        )
        .expect("the append");
        heap::collect(&mut ctx).expect("the pause");
        let container = reference_of(&mut ctx, &list);
        let storage = heap::load_slot(container)
            .expect("the slot reads")
            .expect("the storage");
        assert!(heap::is_live(container) && heap::is_live(storage));
        assert_eq!(
            heap::list_get(&mut ctx, &list, 0).expect("reads"),
            heap::Element::referenced(crate::kind::LIST, container)
        );
        assert_eq!(list.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        heap::collect(&mut ctx).expect("the full pause");
        assert!(!heap::is_live(container));
        assert!(!heap::is_live(storage));
    }

    /// (5) A storage above 16 KiB takes the large-object space, survives a
    /// pause and keeps its content; the surviving element is reachable only
    /// through the large storage, and a dead large storage is not live after
    /// a pause (A5). C2: a reference element at the first and at the last
    /// slot of the capacity, each live through the large storage alone after
    /// a pause.
    fn a_large_storage_survives_and_keeps_its_content() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 1024).expect("the list");
        let first_text = b"the first word of a large storage";
        let text = b"inside a large storage";
        let first = heap::new_string(&mut ctx, first_text).expect("the string");
        append_string(&mut ctx, &list, &first).expect("the append");
        assert_eq!(first.remove(&mut ctx), Status::Ok);
        for value in 0..1022u64 {
            assert_eq!(heap::list_append(&mut ctx, &list, int(value)), Ok(None));
        }
        let string = heap::new_string(&mut ctx, text).expect("the string");
        append_string(&mut ctx, &list, &string).expect("the append");
        assert_eq!(string.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 1);
        heap::collect(&mut ctx).expect("the pause");
        heap::collect(&mut ctx).expect("a second pause");
        strings_read_back(&mut ctx, &list, 0, &[&first_text[..]]);
        strings_read_back(&mut ctx, &list, 1023, &[&text[..]]);
        assert!(heap::is_live(reference_at(&mut ctx, &list, 0)));
        assert!(heap::is_live(reference_at(&mut ctx, &list, 1023)));
        for value in [1usize, 2, 511, 1022] {
            assert_eq!(
                heap::list_get(&mut ctx, &list, value)
                    .expect("reads")
                    .payload,
                (value - 1) as u64
            );
        }
        let storage = heap::load_slot(reference_of(&mut ctx, &list))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(list.remove(&mut ctx), Status::Ok);
        heap::collect(&mut ctx).expect("the pause");
        assert!(
            !heap::is_live(storage),
            "the dead large storage is reclaimed"
        );
    }

    /// (6) Under the smallest heap a creation that fails roots nothing
    /// (A4), and appends end with the error 15 with the list unchanged and
    /// usable. The failing growth asks for more than the whole heap, which
    /// is refused before any collection: a gradual fill of the smallest heap
    /// hangs the collector at the pinned revision (RTMEM-18 F1).
    fn under_the_smallest_heap_appends_end_with_the_error_15() {
        let mut ctx = bound(heap::MIN_HEAP_BYTES);
        assert_eq!(
            heap::new_list(&mut ctx, 20_000),
            Err(HeapError::OutOfMemory)
        );
        assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "a failed creation roots nothing"
        );
        assert_eq!(
            heap::new_list(&mut ctx, heap::COLLECTION_LIMIT + 1),
            Err(HeapError::SizeLimit {
                limit: heap::COLLECTION_LIMIT
            })
        );
        assert_eq!(ctx.pending_error, err::SIZE_LIMIT);
        assert_eq!(ctx.roots().live_slots(), 0);
        let list = heap::new_list(&mut ctx, 8_000).expect("the list fits");
        for value in 0..8_000u64 {
            assert_eq!(heap::list_append(&mut ctx, &list, int(value)), Ok(None));
        }
        for _ in 0..3 {
            assert_eq!(
                heap::list_append(&mut ctx, &list, int(8_000)),
                Err(HeapError::OutOfMemory)
            );
            assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
            assert_eq!(ctx.roots().live_slots(), 1);
            assert_eq!(heap::list_len(&mut ctx, &list), Ok(8_000));
        }
        for index in [0usize, 4_000, 7_999] {
            assert_eq!(
                heap::list_get(&mut ctx, &list, index)
                    .expect("reads")
                    .payload,
                index as u64
            );
        }
        assert_eq!(heap::list_set(&mut ctx, &list, 3, int(99)), Ok(()));
        assert_eq!(
            heap::list_get(&mut ctx, &list, 3).expect("reads").payload,
            99
        );
        assert_eq!(list.remove(&mut ctx), Status::Ok);
        let small = heap::new_string(&mut ctx, b"served").expect("the heap serves again");
        assert_eq!(small.remove(&mut ctx), Status::Ok);
    }

    /// (7) and A3: a fresh storage reads zero in every reference word, and a
    /// grown storage in the ones above its count.
    fn every_unused_reference_word_of_a_storage_reads_zero() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 8).expect("the list");
        let storage = heap::load_slot(reference_of(&mut ctx, &list))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(crate::heap::object::header_data(word_at(storage, 0)), 8);
        for index in 0..8 {
            assert_eq!(
                word_at(
                    storage,
                    crate::heap::object::list_reference_offset(8, index)
                ),
                0
            );
        }
        let texts: Vec<Vec<u8>> = (0..9u8).map(|i| vec![b's'; 2 + usize::from(i)]).collect();
        for text in &texts {
            let string = heap::new_string(&mut ctx, text).expect("the string");
            append_string(&mut ctx, &list, &string).expect("the append");
            assert_eq!(string.remove(&mut ctx), Status::Ok);
        }
        let storage = heap::load_slot(reference_of(&mut ctx, &list))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(crate::heap::object::header_data(word_at(storage, 0)), 16);
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(9));
        for index in 0..9 {
            assert_ne!(
                word_at(
                    storage,
                    crate::heap::object::list_reference_offset(16, index)
                ),
                0
            );
        }
        for index in 9..16 {
            assert_eq!(
                word_at(
                    storage,
                    crate::heap::object::list_reference_offset(16, index)
                ),
                0,
                "ref[{index}] of the grown storage"
            );
            assert_eq!(
                word_at(storage, crate::heap::object::list_meta_offset(16, index)),
                0
            );
            assert_eq!(
                word_at(storage, crate::heap::object::list_payload_offset(16, index)),
                0
            );
        }
        let texts: Vec<&[u8]> = texts.iter().map(Vec::as_slice).collect();
        strings_read_back(&mut ctx, &list, 0, &texts);
        assert_eq!(list.remove(&mut ctx), Status::Ok);
    }

    /// (8) C3 of the review VERIFY-32: a reference element overwritten on a
    /// promoted storage. The pause before the store counted the edge of the
    /// old element; the barrier of the overwrite records its decrement, and
    /// the next pause reclaims it. Without the `old != 0` arm of the barrier
    /// the old element would stay live for ever (a leak). The new element is
    /// kept, then overwritten by an immediate, which decrements it as well.
    fn an_overwritten_reference_element_is_reclaimed() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 4).expect("the list");
        let old = heap::new_string(&mut ctx, b"the overwritten element").expect("the old element");
        append_string(&mut ctx, &list, &old).expect("the append");
        assert_eq!(old.remove(&mut ctx), Status::Ok);
        heap::collect(&mut ctx).expect("the pause promotes the storage");
        assert!(
            heap::is_live(reference_at(&mut ctx, &list, 0)),
            "kept by the storage alone"
        );
        let new = heap::new_string(&mut ctx, b"the new element").expect("the new element");
        let new_reference = reference_of(&mut ctx, &new);
        // The address is read after the last pause that can move the old
        // element (under the hook, the one before the allocation above): an
        // address read earlier names a forwarded copy, which `is_live` reports
        // live until it is reclaimed (RTMEM-16 F5).
        let old_address = reference_at(&mut ctx, &list, 0);
        assert!(heap::is_live(old_address));
        heap::list_set(
            &mut ctx,
            &list,
            0,
            heap::Element::referenced(crate::kind::STR, new_reference),
        )
        .expect("the store");
        assert_eq!(new.remove(&mut ctx), Status::Ok);
        heap::collect(&mut ctx).expect("the pause");
        heap::collect(&mut ctx).expect("a second pause");
        assert!(
            !heap::is_live(old_address),
            "the decrement of the overwritten reference was recorded"
        );
        strings_read_back(&mut ctx, &list, 0, &[b"the new element"]);
        let new_address = reference_at(&mut ctx, &list, 0);
        assert!(heap::is_live(new_address));
        heap::list_set(&mut ctx, &list, 0, int(7)).expect("the store");
        heap::collect(&mut ctx).expect("the pause");
        assert!(
            !heap::is_live(new_address),
            "a reference overwritten by an immediate is decremented too"
        );
        assert_eq!(
            heap::list_get(&mut ctx, &list, 0).expect("reads").payload,
            7
        );
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(list.remove(&mut ctx), Status::Ok);
    }

    /// (9) C5 of the review VERIFY-32: a list of capacity zero. Its storage
    /// is a header word alone and scans as no word; the first append grows
    /// it from 0 to 1 and the second from 1 to 2, and the content reads back.
    fn a_list_of_capacity_zero_grows_from_zero_to_one() {
        let mut ctx = bound(HEAP_BYTES);
        let list = heap::new_list(&mut ctx, 0).expect("the list");
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(0));
        let storage = heap::load_slot(reference_of(&mut ctx, &list))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(crate::heap::object::header_data(word_at(storage, 0)), 0);
        assert_eq!(crate::heap::object::list_storage_bytes(0), 8);
        assert_eq!(
            crate::heap::object::list_reference_offsets(0),
            (8, 8),
            "an empty storage has no reference word"
        );
        assert!(matches!(
            heap::list_get(&mut ctx, &list, 0),
            Err(HeapError::Runtime(_))
        ));
        assert_eq!(ctx.pending_error, err::INTERNAL);
        heap::collect(&mut ctx).expect("the pause scans the empty storage");
        assert!(heap::is_live(reference_of(&mut ctx, &list)));
        let replaced = heap::list_append(&mut ctx, &list, int(5))
            .expect("the growth from 0 to 1")
            .expect("the list grew");
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(1));
        let storage = heap::load_slot(reference_of(&mut ctx, &list))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(crate::heap::object::header_data(word_at(storage, 0)), 1);
        heap::collect(&mut ctx).expect("the pause");
        assert!(!heap::is_live(replaced), "the empty storage is reclaimed");
        // The second append grows from 1 to 2 and the third from 2 to 4:
        // each returns the storage it replaced.
        assert!(
            heap::list_append(&mut ctx, &list, int(6))
                .expect("the growth")
                .is_some()
        );
        assert!(
            heap::list_append(&mut ctx, &list, int(7))
                .expect("the growth")
                .is_some()
        );
        assert_eq!(heap::list_len(&mut ctx, &list), Ok(3));
        for (index, value) in [5u64, 6, 7].into_iter().enumerate() {
            assert_eq!(
                heap::list_get(&mut ctx, &list, index)
                    .expect("reads")
                    .payload,
                value
            );
        }
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(list.remove(&mut ctx), Status::Ok);
    }

    // The services of a list (slice 4b): R23 to R27 and R3 on a list, each
    // in a process of its own with a heap.

    /// The box `AZVK_INT` of `value`, as generated code builds one.
    fn int_box(value: i64) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::INT),
            payload: value as u64,
        }
    }

    /// The box `AZVK_NONE`, as generated code builds the null value.
    fn none_box() -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::NONE),
            payload: 0,
        }
    }

    /// The box `AZVK_BOOL` of `value`.
    fn bool_box(value: bool) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::BOOL),
            payload: u64::from(value),
        }
    }

    /// The box `AZVK_LIST` whose payload is `handle`.
    fn list_box(handle: u64) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::LIST),
            payload: handle,
        }
    }

    /// The box `AZVK_STR_STATIC` of `text`.
    fn static_box_of(text: &[u8]) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    /// R23 on `boxes`: the status and the box it wrote (a sentinel when it
    /// failed, which must still be there).
    fn list_new(ctx: &mut AzroThread, boxes: &[crate::AzroValue]) -> (i32, crate::AzroValue) {
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; `boxes` is live
        // for the call and `out` is its own slot.
        let status =
            unsafe { crate::azro_list_new(ctx, boxes.len() as u64, boxes.as_ptr(), &mut out) };
        (status, out)
    }

    /// R25 on the box `list` at `index`: the status and the box it wrote.
    fn list_get(
        ctx: &mut AzroThread,
        list: &crate::AzroValue,
        index: i64,
    ) -> (i32, crate::AzroValue) {
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_list_get(ctx, list, index, &mut out) };
        (status, out)
    }

    /// R24 on the box `list`: the status and the length it wrote.
    fn list_len(ctx: &mut AzroThread, list: &crate::AzroValue) -> (i32, u64) {
        let mut length = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the box is live.
        let status = unsafe { crate::azro_list_len(ctx, list, &mut length) };
        (status, length)
    }

    /// R26 on the box `list`: the status.
    fn list_set(
        ctx: &mut AzroThread,
        list: &crate::AzroValue,
        index: i64,
        value: &crate::AzroValue,
    ) -> i32 {
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        unsafe { crate::azro_list_set(ctx, list, index, value) }
    }

    /// R27 on the box `list`: the status.
    fn list_append(ctx: &mut AzroThread, list: &crate::AzroValue, value: &crate::AzroValue) -> i32 {
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        unsafe { crate::azro_list_append(ctx, list, value) }
    }

    /// R19 on the handle `handle`: the status.
    fn release(ctx: &mut AzroThread, handle: u64) -> i32 {
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe { crate::azro_rt_release_handle(ctx, handle) }
    }

    /// A managed string `left` followed by `right` through R18: its box
    /// `AZVK_STR`, whose handle the caller releases.
    fn built_string(ctx: &mut AzroThread, left: &[u8], right: &[u8]) -> crate::AzroValue {
        let (status, value) = concat_boxes(ctx, &static_box(left), &static_box(right));
        assert_eq!(status, err::OK);
        value
    }

    /// The bytes of the box `value` of kind `AZVK_STR` through its handle.
    fn string_bytes(ctx: &mut AzroThread, value: &crate::AzroValue) -> Vec<u8> {
        assert_eq!(value.kind(), crate::kind::STR);
        bytes_of_box(ctx, value)
    }

    /// R23 builds a list behind one handle, R24 reads its length, the empty
    /// list has the length 0, and R19 releases each handle: the slots of the
    /// thread return to their count of entry.
    fn the_list_services_build_read_and_release() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(list.kind(), crate::kind::LIST);
        assert_eq!(
            list.meta,
            u64::from(crate::kind::LIST),
            "nothing above the kind byte"
        );
        assert_eq!(ctx.roots().live_slots(), 1, "the handle of the container");
        assert_eq!(ctx.pending_error, 0);
        assert_eq!(list_len(&mut ctx, &list), (err::OK, 3));
        // An empty list: no element pointer is needed.
        let (status, empty) = list_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        assert_eq!(list_len(&mut ctx, &empty), (err::OK, 0));
        assert_eq!(ctx.roots().live_slots(), 2);
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(release(&mut ctx, empty.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(ctx.pending_error, 0);
    }

    /// R23 refuses, before anything is allocated, a count over the limit of
    /// the language (the error 13), a null element array with elements, and
    /// an element that is not a box the heap stores: a reserved kind, the
    /// all-zero box, a handle that names no live slot (A9); each leaves the
    /// result untouched and roots nothing. A reference element is stored by
    /// its reference: its own handle released, the object stays alive
    /// through the list alone, and R25 hands it back under a new handle.
    fn the_list_service_refuses_before_it_allocates() {
        let mut ctx = bound(HEAP_BYTES);
        let too_many = vec![int_box(1); heap::COLLECTION_LIMIT + 1];
        let (status, out) = list_new(&mut ctx, &too_many);
        assert_eq!(status, err::SIZE_LIMIT);
        assert_eq!(ctx.text, "size limit exceeded: 1000000");
        assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        drop(too_many);
        let one = [int_box(1)];
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; `out` is its own.
        assert_eq!(
            unsafe { crate::azro_list_new(&mut *ctx, 1, std::ptr::null(), &mut out) },
            err::INTERNAL
        );
        assert_eq!((out.meta, out.payload), (7, 9));
        for bad in [
            crate::AzroValue {
                meta: 200,
                payload: 0,
            },
            crate::AzroValue {
                meta: 0,
                payload: 0,
            },
            list_box(8),
            crate::AzroValue {
                meta: u64::from(crate::kind::STR),
                payload: 8,
            },
            crate::AzroValue {
                meta: u64::from(crate::kind::REF),
                payload: 8,
            },
        ] {
            let before = ctx.roots().live_slots();
            let (status, out) = list_new(&mut ctx, &[int_box(1), bad]);
            assert_eq!(status, err::INTERNAL, "the box of kind {}", bad.kind());
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!((out.meta, out.payload), (7, 9));
            assert_eq!(ctx.roots().live_slots(), before, "nothing stays rooted");
        }
        let (status, out) = list_new(&mut ctx, &[one[0], one[0]]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        // A managed string as an element: the handle R18 registered is
        // released once the list holds the reference.
        let string = built_string(&mut ctx, b"kept ", b"by the list");
        let (status, strings) = list_new(&mut ctx, &[string, int_box(4)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(release(&mut ctx, string.payload), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        assert_eq!(ctx.roots().live_slots(), 2);
        let (status, read) = list_get(&mut ctx, &strings, 0);
        assert_eq!(status, err::OK);
        assert_eq!(read.kind(), crate::kind::STR);
        assert_ne!(read.payload, string.payload, "a new handle for the read");
        assert_eq!((read.meta >> 8) as usize, b"kept by the list".len());
        assert_eq!(ctx.roots().live_slots(), 3, "the read registered one slot");
        assert_eq!(string_bytes(&mut ctx, &read), b"kept by the list");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 2);
        assert_eq!(release(&mut ctx, out.payload), err::OK);
        assert_eq!(release(&mut ctx, strings.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// Under the smallest heap a list whose storage does not fit is the
    /// error 15 before any collection, and the creation roots nothing (A4).
    fn a_list_too_large_for_the_heap_is_the_error_15() {
        let mut ctx = bound(heap::MIN_HEAP_BYTES);
        let elements = vec![int_box(0); 20_000];
        let (status, out) = list_new(&mut ctx, &elements);
        assert_eq!(status, err::OUT_OF_MEMORY);
        assert_eq!(ctx.text, "memory error: out of memory");
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "a failed creation roots nothing"
        );
        assert_eq!((out.meta, out.payload), (7, 9));
        // The heap serves a smaller list afterwards.
        let (status, list) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        assert_eq!(release(&mut ctx, list.payload), err::OK);
    }

    /// R25 reads an element from the start and from the end, writes the box
    /// of an immediate as its two words with no handle, and raises the error
    /// 17 with the text of the retired interpreter for an index out of range
    /// on either side, leaving the result untouched. A nested list comes
    /// back as a box `AZVK_LIST` under a new handle that R24 reads.
    fn the_list_service_reads_and_raises_the_error_17() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, inner) = list_new(&mut ctx, &[int_box(7), int_box(8)]);
        assert_eq!(status, err::OK);
        let (status, list) = list_new(&mut ctx, &[int_box(1), none_box(), bool_box(true), inner]);
        assert_eq!(status, err::OK);
        assert_eq!(ctx.roots().live_slots(), 2);
        for (index, expected) in [(0, 1), (-4, 1), (1, i64::MIN), (2, 1)] {
            let (status, read) = list_get(&mut ctx, &list, index);
            assert_eq!(status, err::OK, "{}", ctx.text);
            match expected {
                1 if index == 2 => assert_eq!(read, bool_box(true)),
                i64::MIN => assert_eq!(read, none_box()),
                _ => assert_eq!(read, int_box(expected)),
            }
            assert_eq!(
                ctx.roots().live_slots(),
                2,
                "an immediate registers no slot"
            );
        }
        for index in [4, 5, -5, i64::MAX, i64::MIN] {
            let (status, out) = list_get(&mut ctx, &list, index);
            assert_eq!(status, err::INDEX);
            assert_eq!(ctx.pending_error, err::INDEX);
            assert_eq!(ctx.text, format!("index out of range: {index}, length 4"));
            assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        }
        // The nested list: a new handle for the read, then the length.
        let (status, nested) = list_get(&mut ctx, &list, 3);
        assert_eq!(status, err::OK);
        assert_eq!(nested.kind(), crate::kind::LIST);
        assert_ne!(nested.payload, inner.payload, "a new handle for the read");
        assert_eq!(list_len(&mut ctx, &nested), (err::OK, 2));
        assert_eq!(ctx.roots().live_slots(), 3);
        let (status, read) = list_get(&mut ctx, &nested, 1);
        assert_eq!((status, read), (err::OK, int_box(8)));
        assert_eq!(release(&mut ctx, nested.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 2);
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(release(&mut ctx, inner.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// R26 writes an element from the start and from the end, raises the
    /// error 17 for an index out of range with the list unchanged, refuses a
    /// value that is not a box the heap stores (the error 7) with the list
    /// unchanged, and stores a managed string by its reference: the handle
    /// of the value released, the string stays readable through the list.
    fn the_list_service_writes_and_raises_its_errors() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_set(&mut ctx, &list, 1, &int_box(20)), err::OK);
        assert_eq!(list_get(&mut ctx, &list, 1).1, int_box(20));
        assert_eq!(list_set(&mut ctx, &list, -1, &int_box(30)), err::OK);
        assert_eq!(list_get(&mut ctx, &list, 2).1, int_box(30));
        for index in [3, -4] {
            assert_eq!(list_set(&mut ctx, &list, index, &int_box(9)), err::INDEX);
            assert_eq!(ctx.text, format!("index out of range: {index}, length 3"));
            assert_eq!(
                list_get(&mut ctx, &list, if index == 3 { 2 } else { 0 })
                    .1
                    .payload,
                { if index == 3 { 30 } else { 1 } },
                "the list is unchanged"
            );
        }
        for bad in [
            crate::AzroValue {
                meta: 200,
                payload: 0,
            },
            crate::AzroValue {
                meta: 0,
                payload: 0,
            },
            crate::AzroValue {
                meta: u64::from(crate::kind::STR),
                payload: 8,
            },
        ] {
            assert_eq!(list_set(&mut ctx, &list, 0, &bad), err::INTERNAL);
            assert_eq!(list_get(&mut ctx, &list, 0).1, int_box(1), "unchanged");
        }
        // A managed string stored by its reference.
        let string = built_string(&mut ctx, b"over", b"written");
        assert_eq!(list_set(&mut ctx, &list, 0, &string), err::OK);
        assert_eq!(release(&mut ctx, string.payload), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        let (status, read) = list_get(&mut ctx, &list, 0);
        assert_eq!(status, err::OK);
        assert_ne!(read.payload, string.payload);
        assert_eq!(string_bytes(&mut ctx, &read), b"overwritten");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
        // A successful service writes no error (6.1): the code of the
        // last refusal stays pending, as for R22.
        assert_eq!(ctx.pending_error, err::INTERNAL);
    }

    /// R27 appends, grows through R23's first capacity, and on the smallest
    /// heap a growth that does not fit is the error 15 with the list
    /// unchanged and usable (the failing growth asks for more than the whole
    /// heap, refused before any collection: a gradual fill would hang the
    /// collector, RTMEM-18 F1). A value that is not a box the heap stores is
    /// the error 7 and appends nothing.
    fn the_list_service_appends_and_a_failed_growth_leaves_the_list() {
        let mut ctx = bound(heap::MIN_HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_append(&mut ctx, &list, &int_box(3)), err::OK);
        assert_eq!(list_len(&mut ctx, &list), (err::OK, 3));
        assert_eq!(
            list_append(
                &mut ctx,
                &list,
                &crate::AzroValue {
                    meta: 0,
                    payload: 0
                }
            ),
            err::INTERNAL
        );
        assert_eq!(list_len(&mut ctx, &list), (err::OK, 3), "nothing appended");
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        // A list at the full capacity of its storage: the next append grows.
        let elements = vec![int_box(0); 8_000];
        let (status, full) = list_new(&mut ctx, &elements);
        assert_eq!(status, err::OK, "{}", ctx.text);
        for _ in 0..3 {
            assert_eq!(
                list_append(&mut ctx, &full, &int_box(8_000)),
                err::OUT_OF_MEMORY
            );
            assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
            assert_eq!(list_len(&mut ctx, &full), (err::OK, 8_000));
            assert_eq!(ctx.roots().live_slots(), 1);
        }
        for index in [0, 7_999] {
            assert_eq!(list_get(&mut ctx, &full, index).1, int_box(0));
        }
        assert_eq!(release(&mut ctx, full.payload), err::OK);
    }

    /// R27 raises the error 13 when the count would pass the limit of the
    /// language, tested before anything is allocated: a list filled to
    /// 1,000,000 elements on a heap that holds it, then one append too many.
    fn the_list_service_raises_the_error_13_at_the_limit() {
        let mut ctx = bound(64 * 1024 * 1024);
        let (status, list) = list_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        let value = int_box(1);
        for _ in 0..heap::COLLECTION_LIMIT {
            assert_eq!(list_append(&mut ctx, &list, &value), err::OK);
        }
        assert_eq!(list_len(&mut ctx, &list), (err::OK, 1_000_000));
        assert_eq!(list_append(&mut ctx, &list, &value), err::SIZE_LIMIT);
        assert_eq!(ctx.text, "size limit exceeded: 1000000");
        assert_eq!(list_len(&mut ctx, &list), (err::OK, 1_000_000));
        assert_eq!(list_get(&mut ctx, &list, 999_999).1, int_box(1));
        assert_eq!(release(&mut ctx, list.payload), err::OK);
    }

    /// R3 on a list formats it as the retired interpreter did: the brackets
    /// and the commas, the immediates as `print` writes them, a static
    /// string and a managed one in single quotes, a nested list, a list
    /// that contains itself as `[...]`, and a cycle of two lists.
    fn the_print_service_formats_a_list_like_the_interpreter() {
        let mut ctx = bound(HEAP_BYTES);
        let text = b"a'b";
        let managed = built_string(&mut ctx, b"over", b"\twritten");
        let (status, inner) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK);
        let mixed = [
            int_box(1),
            static_box_of(text),
            bool_box(true),
            none_box(),
            managed,
            inner,
        ];
        let (status, list) = list_new(&mut ctx, &mixed);
        assert_eq!(status, err::OK);
        assert_eq!(release(&mut ctx, managed.payload), err::OK);
        assert_eq!(release(&mut ctx, inner.payload), err::OK);
        let formatted = |ctx: &mut AzroThread, list: &crate::AzroValue| {
            crate::format_list_box(ctx, list).expect("the list formats")
        };
        assert_eq!(
            formatted(&mut ctx, &list),
            b"[1, 'a\\'b', true, null, 'over\\twritten', [1, 2]]".to_vec()
        );
        // A list that contains itself.
        let (status, itself) = list_new(&mut ctx, &[int_box(0)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_append(&mut ctx, &itself, &itself), err::OK);
        assert_eq!(formatted(&mut ctx, &itself), b"[0, [...]]".to_vec());
        // A cycle of two lists.
        let (status, other) = list_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        assert_eq!(list_append(&mut ctx, &other, &itself), err::OK);
        assert_eq!(list_append(&mut ctx, &itself, &other), err::OK);
        assert_eq!(
            formatted(&mut ctx, &itself),
            b"[0, [...], [[...]]]".to_vec()
        );
        assert_eq!(formatted(&mut ctx, &other), b"[[0, [...], [...]]]".to_vec());
        let (_, empty) = list_new(&mut ctx, &[]);
        assert_eq!(formatted(&mut ctx, &empty), b"[]".to_vec());
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(release(&mut ctx, itself.payload), err::OK);
        assert_eq!(release(&mut ctx, other.payload), err::OK);
        assert_eq!(release(&mut ctx, empty.payload), err::OK);
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "a temporary root ends with the print"
        );
        // R3 writes the text and the line.
        let (status, list) = list_new(&mut ctx, &[int_box(4)]);
        assert_eq!(status, err::OK);
        // SAFETY: `ctx` is live and owned by the scenario; the box is local.
        assert_eq!(
            unsafe { crate::azro_io_print_value(&mut *ctx, &list) },
            err::OK
        );
        assert_eq!(release(&mut ctx, list.payload), err::OK);
    }

    /// R45 on `boxes`: the status and the box it wrote.
    fn tuple_new(ctx: &mut AzroThread, boxes: &[crate::AzroValue]) -> (i32, crate::AzroValue) {
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; `boxes` is live
        // for the call and `out` is its own slot.
        let status =
            unsafe { crate::azro_tuple_new(ctx, boxes.len() as u64, boxes.as_ptr(), &mut out) };
        (status, out)
    }

    /// AZ-0159: R45 builds a tuple behind one handle with a storage of
    /// exactly its count; R24, R25 and R33 read it as they read a list; R3
    /// formats it as the retired interpreter did (`(1, 2, 3)`, `(5,)`, `()`,
    /// a nested tuple, a tuple in a list); R26, R27 and R35 refuse it with
    /// their texts; a tuple and the string it keeps by reference survive a
    /// pause after their own handles are released, and go together once the
    /// tuple is released.
    fn the_tuple_services_build_read_and_print() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, tuple) = tuple_new(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(tuple.kind(), crate::kind::TUPLE);
        assert_eq!(
            tuple.meta,
            u64::from(crate::kind::TUPLE),
            "nothing above the kind byte"
        );
        assert_eq!(ctx.roots().live_slots(), 1, "the handle of the container");
        assert_eq!(list_len(&mut ctx, &tuple), (err::OK, 3));
        assert_eq!(list_get(&mut ctx, &tuple, 0).1, int_box(1));
        assert_eq!(list_get(&mut ctx, &tuple, -1).1, int_box(3));
        let (status, out) = list_get(&mut ctx, &tuple, 3);
        assert_eq!(status, err::INDEX);
        assert_eq!(ctx.text, "index out of range: 3, length 3");
        assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        assert_eq!(list_has(&mut ctx, &tuple, &int_box(2)), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &tuple, &int_box(9)), (err::OK, 0));
        assert_eq!(list_set(&mut ctx, &tuple, 0, &int_box(9)), err::TYPE);
        assert_eq!(ctx.text, "type error: expected list, got tuple");
        assert_eq!(list_append(&mut ctx, &tuple, &int_box(9)), err::TYPE);
        assert_eq!(value_eq(&mut ctx, &tuple, &tuple), (err::TYPE, 5));
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: tuple and tuple"
        );
        assert_eq!(is_same(&mut ctx, &tuple, &tuple), (err::OK, 1));
        // The storage holds exactly the count (the decision (445)).
        let rooted = crate::explicit::rooted::Rooted::<heap::ManagedList>::from_handle(
            RootHandle::from_bits(tuple.payload),
        );
        let storage = heap::load_slot(reference_of(&mut ctx, &rooted))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(word_at(storage, 0) >> 10, 3);
        let print = |ctx: &mut AzroThread, value: &crate::AzroValue| {
            crate::format_tuple_box(ctx, value).expect("the tuple formats")
        };
        assert_eq!(print(&mut ctx, &tuple), b"(1, 2, 3)".to_vec());
        // A string kept by reference, a nested tuple, and a tuple in a list.
        let text = b"a";
        let managed = built_string(&mut ctx, b"", text);
        let (status, nested) = tuple_new(&mut ctx, &[int_box(5)]);
        assert_eq!(status, err::OK);
        let mixed = [
            int_box(1),
            managed,
            static_box_of(text),
            bool_box(true),
            none_box(),
            nested,
        ];
        let (status, outer) = tuple_new(&mut ctx, &mixed);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(release(&mut ctx, managed.payload), err::OK);
        assert_eq!(release(&mut ctx, nested.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 2, "the two tuples alone");
        heap::collect(&mut ctx).expect("the pause");
        heap::collect(&mut ctx).expect("a second pause");
        assert_eq!(
            print(&mut ctx, &outer),
            b"(1, 'a', 'a', true, null, (5,))".to_vec()
        );
        let (status, read) = list_get(&mut ctx, &outer, 1);
        assert_eq!(status, err::OK);
        assert_eq!(string_bytes(&mut ctx, &read), b"a");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        let (status, read) = list_get(&mut ctx, &outer, 5);
        assert_eq!(status, err::OK);
        assert_eq!(read.kind(), crate::kind::TUPLE);
        assert_eq!(list_len(&mut ctx, &read), (err::OK, 1));
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        let (status, holder) = list_new(&mut ctx, &[outer]);
        assert_eq!(status, err::OK);
        assert_eq!(
            crate::format_list_box(&mut ctx, &holder).expect("the list formats"),
            b"[(1, 'a', 'a', true, null, (5,))]".to_vec()
        );
        let (status, empty) = tuple_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        assert_eq!(print(&mut ctx, &empty), b"()".to_vec());
        assert_eq!(list_len(&mut ctx, &empty), (err::OK, 0));
        let (status, one) = tuple_new(&mut ctx, &[int_box(5)]);
        assert_eq!(status, err::OK);
        assert_eq!(print(&mut ctx, &one), b"(5,)".to_vec());
        // A tuple kept by nothing is reclaimed with the string it holds.
        let outer_address = reference_of(
            &mut ctx,
            &Rooted::<heap::ManagedList>::from_handle(RootHandle::from_bits(outer.payload)),
        );
        let string_address = reference_at(&mut ctx, &rooted_of(outer.payload), 1);
        for handle in [
            tuple.payload,
            holder.payload,
            empty.payload,
            one.payload,
            outer.payload,
        ] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
        heap::collect(&mut ctx).expect("the pause");
        assert!(!heap::is_live(outer_address));
        assert!(!heap::is_live(string_address));
        assert_eq!(ctx.pending_error, err::TYPE);
    }

    /// The handle `handle` of a tuple as a rooted view, for the heap entries.
    fn rooted_of(handle: u64) -> crate::explicit::rooted::Rooted<heap::ManagedList> {
        crate::explicit::rooted::Rooted::<heap::ManagedList>::from_handle(RootHandle::from_bits(
            handle,
        ))
    }

    /// The reference of the storage the slot of the tuple `tuple` names.
    fn storage_of_tuple(ctx: &mut AzroThread, tuple: &crate::AzroValue) -> ManagedRef {
        heap::load_slot(reference_of(ctx, &rooted_of(tuple.payload)))
            .expect("the slot reads")
            .expect("the storage of the tuple")
    }

    /// AZ-0159 (the decision (472); D1 of the review VERIFY-78): a tuple met
    /// inside the walk of the comparison compares by its elements. R33 answers
    /// 1 for a tuple equal to an element of a list, whether the box is the
    /// element itself or a twin of equal elements, and for an int in a tuple
    /// (read as a list); 0 for a tuple of other elements, for a tuple looked
    /// for in a list of ints and for an int looked for in a list of tuples. R35
    /// answers 1 for two lists of equal tuples, 0 for lists of other tuples or
    /// of other counts, and 0 for a list against a tuple whatever the
    /// elements; two tuples as the OPERANDS of R35 stay refused before the
    /// walk with the type error of the interpreter.
    fn the_tuple_compares_by_its_elements_inside_a_list() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, t12) = tuple_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, t13) = tuple_new(&mut ctx, &[int_box(1), int_box(3)]);
        assert_eq!(status, err::OK);
        let (status, twin) = tuple_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK);
        let (status, holder) = list_new(&mut ctx, &[t12]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(ctx.roots().live_slots(), 4, "three tuples and the list");
        // R33: the tuple itself, a twin of equal elements, a tuple of other
        // elements.
        assert_eq!(list_has(&mut ctx, &holder, &t12), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &holder, &twin), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &holder, &t13), (err::OK, 0));
        // An int in a tuple: the tuple is the collection, read as a list.
        assert_eq!(list_has(&mut ctx, &t12, &int_box(2)), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &t12, &int_box(9)), (err::OK, 0));
        // A tuple looked for in a list of ints; an int looked for in a list
        // of tuples: kinds differ, nothing compares.
        let (status, ints) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_has(&mut ctx, &ints, &t12), (err::OK, 0));
        assert_eq!(list_has(&mut ctx, &holder, &int_box(1)), (err::OK, 0));
        // R35: two lists of equal tuples; lists of other tuples or of other
        // counts.
        let (status, other) = list_new(&mut ctx, &[twin]);
        assert_eq!(status, err::OK);
        let (status, other13) = list_new(&mut ctx, &[t13]);
        assert_eq!(status, err::OK);
        let (status, longer) = list_new(&mut ctx, &[twin, t13]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &holder, &other), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &other, &holder), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &holder, &other13), (err::OK, 0));
        assert_eq!(value_eq(&mut ctx, &holder, &longer), (err::OK, 0));
        // A list against a tuple: never equal, whatever the elements, and in
        // the two orders of the walk.
        let (status, one) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let (status, t1) = tuple_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let (status, list_one) = list_new(&mut ctx, &[one]);
        assert_eq!(status, err::OK);
        let (status, tuple_one) = list_new(&mut ctx, &[t1]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &list_one, &tuple_one), (err::OK, 0));
        assert_eq!(value_eq(&mut ctx, &tuple_one, &list_one), (err::OK, 0));
        assert_eq!(list_has(&mut ctx, &tuple_one, &one), (err::OK, 0));
        assert_eq!(list_has(&mut ctx, &list_one, &t1), (err::OK, 0));
        // Nested: a tuple inside a tuple inside a list compares by its
        // elements, and a string kept by reference compares by its bytes with
        // a static one.
        let text = b"a";
        let managed = built_string(&mut ctx, b"", text);
        let (status, inner) = tuple_new(&mut ctx, &[int_box(2), int_box(3)]);
        assert_eq!(status, err::OK);
        let (status, deep) = tuple_new(&mut ctx, &[int_box(1), inner, managed]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, inner_twin) = tuple_new(&mut ctx, &[int_box(2), int_box(3)]);
        assert_eq!(status, err::OK);
        let (status, deep_twin) =
            tuple_new(&mut ctx, &[int_box(1), inner_twin, static_box_of(text)]);
        assert_eq!(status, err::OK);
        let (status, deep_list) = list_new(&mut ctx, &[deep]);
        assert_eq!(status, err::OK);
        let (status, deep_twin_list) = list_new(&mut ctx, &[deep_twin]);
        assert_eq!(status, err::OK);
        assert_eq!(
            value_eq(&mut ctx, &deep_list, &deep_twin_list),
            (err::OK, 1)
        );
        assert_eq!(list_has(&mut ctx, &deep_list, &deep_twin), (err::OK, 1));
        let (status, inner_other) = tuple_new(&mut ctx, &[int_box(2), int_box(4)]);
        assert_eq!(status, err::OK);
        let (status, deep_other) =
            tuple_new(&mut ctx, &[int_box(1), inner_other, static_box_of(text)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_has(&mut ctx, &deep_list, &deep_other), (err::OK, 0));
        // Two tuples as the OPERANDS of R35: refused before the walk, with
        // the text of the interpreter (the decision (439)), distinct or not.
        assert_eq!(value_eq(&mut ctx, &t12, &twin), (err::TYPE, 5));
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: tuple and tuple"
        );
        ctx.pending_error = 0;
        assert_eq!(value_eq(&mut ctx, &t12, &t12), (err::TYPE, 5));
        ctx.pending_error = 0;
        assert_eq!(is_same(&mut ctx, &t12, &twin), (err::OK, 0));
        assert_eq!(is_same(&mut ctx, &t12, &t12), (err::OK, 1));
        for handle in [
            t12.payload,
            t13.payload,
            twin.payload,
            holder.payload,
            ints.payload,
            other.payload,
            other13.payload,
            longer.payload,
            one.payload,
            t1.payload,
            list_one.payload,
            tuple_one.payload,
            managed.payload,
            inner.payload,
            deep.payload,
            inner_twin.payload,
            deep_twin.payload,
            deep_list.payload,
            deep_twin_list.payload,
            inner_other.payload,
            deep_other.payload,
        ] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// AZ-0159 (the decision (473), C3 of VERIFY-78): the global-table arm. A
    /// tuple a function stored into a module-level binding, whose frame has
    /// ended, is rooted by the global slot alone: the table admits its handle
    /// (a tuple is of a kind that carries one), a forced pause moves it, and
    /// the services read it back intact through the global handle — R24, R25,
    /// R33 with a tuple element compared by its elements, R3 — as they read a
    /// list. The binding then takes a new tuple through [`heap::global_store`],
    /// which checks the kind of its source alike, and the pause reclaims the
    /// old one.
    fn a_tuple_in_a_global_slot_survives_a_moving_collection() {
        let mut ctx = bound(HEAP_BYTES);
        let text = b"a";
        let managed = built_string(&mut ctx, b"", text);
        let (status, nested) = tuple_new(&mut ctx, &[int_box(5)]);
        assert_eq!(status, err::OK);
        let (status, tuple) = tuple_new(
            &mut ctx,
            &[int_box(1), managed, nested, static_box_of(text)],
        );
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(release(&mut ctx, managed.payload), err::OK);
        assert_eq!(release(&mut ctx, nested.payload), err::OK);
        // The global table admits the handle of the tuple: the kind of its
        // object is read from the header, as for a list or a dict.
        let handle = stored_into_a_binding(&mut ctx, &tuple);
        let binding = binding_box(&tuple, handle);
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(
            before, after,
            "the tuple rooted by a global slot alone is evacuated"
        );
        assert!(heap::is_live(after));
        // The reads go through the global handle.
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 4));
        assert_eq!(list_get(&mut ctx, &binding, 0).1, int_box(1));
        let (status, read) = list_get(&mut ctx, &binding, 1);
        assert_eq!(status, err::OK);
        assert_eq!(string_bytes(&mut ctx, &read), b"a");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        let (status, read) = list_get(&mut ctx, &binding, 2);
        assert_eq!(status, err::OK);
        assert_eq!(read.kind(), crate::kind::TUPLE);
        assert_eq!(list_len(&mut ctx, &read), (err::OK, 1));
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(list_get(&mut ctx, &binding, -1).1, static_box_of(text));
        // A membership on the tuple of the binding: its own elements are
        // found, the element of its nested tuple is not one of them.
        assert_eq!(list_has(&mut ctx, &binding, &int_box(1)), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &binding, &int_box(5)), (err::OK, 0));
        assert_eq!(
            list_has(&mut ctx, &binding, &static_box_of(text)),
            (err::OK, 1)
        );
        // A twin of the tuple, and the tuple of the binding itself, looked
        // for in a list that holds it: the walks resolve the global handle
        // of the box as a list or a string is resolved.
        let (status, nested_twin) = tuple_new(&mut ctx, &[int_box(5)]);
        assert_eq!(status, err::OK);
        let (status, twin) = tuple_new(
            &mut ctx,
            &[
                int_box(1),
                static_box_of(text),
                nested_twin,
                static_box_of(text),
            ],
        );
        assert_eq!(status, err::OK);
        assert_eq!(release(&mut ctx, nested_twin.payload), err::OK);
        let (status, holder) = list_new(&mut ctx, &[binding]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(list_has(&mut ctx, &holder, &twin), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &holder, &binding), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &holder, &holder), (err::OK, 1));
        assert_eq!(release(&mut ctx, twin.payload), err::OK);
        assert_eq!(release(&mut ctx, holder.payload), err::OK);
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "the binding roots the tuple alone"
        );
        assert_eq!(
            crate::format_tuple_box(&mut ctx, &binding).expect("the tuple formats"),
            b"(1, 'a', (5,), 'a')".to_vec()
        );
        assert!(heap::collect(&mut ctx).expect("a second collection runs"));
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 4));
        assert_eq!(
            crate::format_tuple_box(&mut ctx, &binding).expect("the tuple formats"),
            b"(1, 'a', (5,), 'a')".to_vec()
        );
        // The binding is assigned a new tuple: the old one is rooted by the
        // global slot no longer, and the pause that follows reclaims it.
        let (status, new) = tuple_new(&mut ctx, &[int_box(7), int_box(8)]);
        assert_eq!(status, err::OK);
        // The address is read after the last pause that can move the old
        // tuple (under the hook, the one before the allocation above).
        let old = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::is_live(old));
        heap::global_store(&mut ctx, handle, new.payload).expect("the store");
        assert_eq!(release(&mut ctx, new.payload), err::OK);
        assert_eq!(heap::global_live_slots(), 1, "the binding keeps its slot");
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(
            !heap::is_live(old),
            "the old tuple of the binding is reclaimed"
        );
        let binding = binding_box(&new, handle);
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 2));
        assert_eq!(list_get(&mut ctx, &binding, 1).1, int_box(8));
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// AZ-0159 (the decision (473), C3 of VERIFY-78): the `carries_handle`
    /// arm of `list.map`. A callback that answers a tuple puts a box whose
    /// handle names a root slot of the thread on the path of the map, as
    /// R45 built it; the map stores the tuple by its reference and ends that
    /// handle, as it ends the handle of a list or of a string a callback
    /// answers: after the call the live slots of the thread are those of
    /// before, plus the one of the new list. Before the arm, each call left
    /// one slot behind. The tuples stay alive by the reference of the new
    /// list, survive a pause, and are reclaimed with it.
    fn a_map_whose_callback_answers_a_tuple_releases_its_handle() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let before = ctx.roots().live_slots();
        let list = rooted_of(list.payload);
        // The live slots at the entry of each call, and while the call holds
        // the tuple it built: the handle of the tuple of the call before has
        // ended with its store, so the slots of a call are those of before,
        // the new list and the tuple of the current call.
        let mut at_entry = Vec::new();
        let mut holding = Vec::new();
        let built = heap::list_map(&mut ctx, &list, false, |ctx, element, result| {
            at_entry.push(ctx.roots().live_slots());
            let text = built_string(ctx, b"", b"x");
            let (status, tuple) = tuple_new(
                ctx,
                &[
                    int_box(element.payload as i64 * 10),
                    text,
                    static_box_of(b"x"),
                ],
            );
            assert_eq!(status, err::OK, "{}", ctx.text);
            assert_eq!(release(ctx, text.payload), err::OK);
            holding.push(ctx.roots().live_slots());
            *result = tuple;
            Ok(())
        })
        .expect("the map builds the list");
        assert_eq!(
            holding,
            [before + 2; 3],
            "the new list and the tuple of the current call"
        );
        assert_eq!(
            at_entry,
            [before + 1; 3],
            "the handle of the tuple of each call ended with its store"
        );
        // After the call: the slots of before and the one of the new list.
        assert_eq!(
            ctx.roots().live_slots(),
            before + 1,
            "the handle of every tuple ended with its store"
        );
        assert_eq!(ctx.pending_error, err::OK, "{}", ctx.text);
        assert_eq!(heap::list_len(&mut ctx, &built), Ok(3));
        let mut tuples = Vec::new();
        for index in 0..3 {
            let element = heap::list_get(&mut ctx, &built, index).expect("the element reads");
            assert_eq!(element.meta, u64::from(crate::kind::TUPLE));
            // The read of a tuple element takes a root, as the read of a
            // list does.
            tuples.push(heap::box_of_element(&mut ctx, element).expect("the box"));
            assert_eq!(ctx.roots().live_slots(), before + 2 + index);
        }
        for (index, tuple) in tuples.iter().enumerate() {
            assert_eq!(list_len(&mut ctx, tuple), (err::OK, 3));
            assert_eq!(
                list_get(&mut ctx, tuple, 0).1,
                int_box((index as i64 + 1) * 10)
            );
            let (status, read) = list_get(&mut ctx, tuple, 1);
            assert_eq!(status, err::OK);
            assert_eq!(string_bytes(&mut ctx, &read), b"x");
            assert_eq!(release(&mut ctx, read.payload), err::OK);
            assert_eq!(
                crate::format_tuple_box(&mut ctx, tuple).expect("the tuple formats"),
                format!("({}, 'x', 'x')", (index + 1) * 10).into_bytes()
            );
            assert_eq!(release(&mut ctx, tuple.payload), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), before + 1);
        // The tuples are kept by the new list alone: they survive a pause
        // and read back, then go with the list.
        assert!(heap::collect(&mut ctx).expect("the pause"));
        let first = heap::list_get(&mut ctx, &built, 0)
            .expect("the element reads")
            .reference;
        assert!(heap::is_live(first));
        let element = heap::list_get(&mut ctx, &built, 2).expect("the element reads");
        let tuple = heap::box_of_element(&mut ctx, element).expect("the box");
        assert_eq!(
            crate::format_tuple_box(&mut ctx, &tuple).expect("the tuple formats"),
            b"(30, 'x', 'x')".to_vec()
        );
        assert_eq!(release(&mut ctx, tuple.payload), err::OK);
        let last = heap::list_get(&mut ctx, &built, 2)
            .expect("the element reads")
            .reference;
        assert_eq!(built.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), before);
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(!heap::is_live(first), "the first tuple went with the list");
        assert!(!heap::is_live(last), "the last tuple went with the list");
        assert_eq!(list.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(ctx.pending_error, err::OK);
    }

    /// AZ-0159 (the decision (473), C3 of VERIFY-78): the scan slot of a
    /// tuple container. A tuple holding a string by reference is rooted by
    /// its handle alone after a churn of tuples that nothing keeps; the pause
    /// traces the container from its handle and its storage through the one
    /// slot of its layout, which the scan reports as it reports the slot of a
    /// list container: the storage is evacuated and the slot of the container
    /// is rewritten to name the new copy, and the reads through the tuple
    /// answer its elements. Without the slot, the container keeps the address
    /// of the dead copy and the string is reclaimed with it. The churn goes
    /// with the next pause. The scenario runs under the hook alone: a pause
    /// may retain a nursery object in place, and the hook, which collects before
    /// every allocation of the churn, makes the evacuation certain.
    fn the_storage_of_a_tuple_is_evacuated_through_the_slot_of_its_container() {
        let mut ctx = bound(HEAP_BYTES);
        let text = b"a";
        let managed = built_string(&mut ctx, b"", text);
        let (status, tuple) = tuple_new(&mut ctx, &[int_box(1), managed, int_box(3)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(release(&mut ctx, managed.payload), err::OK);
        assert_eq!(
            ctx.roots().live_slots(),
            1,
            "the handle of the container alone"
        );
        let storage_before = storage_of_tuple(&mut ctx, &tuple);
        // A churn of tuples, each rooted by its handle until the next one:
        // the pause sees garbage around the live tuple.
        for index in 0..128 {
            let (status, churn) = tuple_new(&mut ctx, &[int_box(index), static_box_of(text)]);
            assert_eq!(status, err::OK, "{}", ctx.text);
            assert_eq!(release(&mut ctx, churn.payload), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 1, "the churn roots nothing");
        // The pause: the container is traced from its handle, its storage
        // through the slot of its layout.
        assert!(heap::collect(&mut ctx).expect("the pause"));
        let storage_after = storage_of_tuple(&mut ctx, &tuple);
        assert_ne!(
            storage_before, storage_after,
            "the storage of the tuple is evacuated through the slot of its container"
        );
        assert!(heap::is_live(storage_after));
        // The reads go through the slot the pause rewrote.
        assert_eq!(list_len(&mut ctx, &tuple), (err::OK, 3));
        assert_eq!(list_get(&mut ctx, &tuple, 0).1, int_box(1));
        let (status, read) = list_get(&mut ctx, &tuple, 1);
        assert_eq!(status, err::OK);
        assert_eq!(string_bytes(&mut ctx, &read), b"a");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(list_get(&mut ctx, &tuple, 2).1, int_box(3));
        assert_eq!(
            crate::format_tuple_box(&mut ctx, &tuple).expect("the tuple formats"),
            b"(1, 'a', 3)".to_vec()
        );
        // A second pause, a second evacuation.
        assert!(heap::collect(&mut ctx).expect("a second pause"));
        let storage_again = storage_of_tuple(&mut ctx, &tuple);
        assert_ne!(storage_after, storage_again, "evacuated again");
        assert_eq!(list_len(&mut ctx, &tuple), (err::OK, 3));
        assert_eq!(list_get(&mut ctx, &tuple, 2).1, int_box(3));
        // Released, the tuple is reclaimed with its storage and its string.
        let string_after = reference_at(&mut ctx, &rooted_of(tuple.payload), 1);
        assert_eq!(release(&mut ctx, tuple.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(!heap::is_live(storage_again), "the storage is reclaimed");
        assert!(!heap::is_live(string_after), "the string is reclaimed");
        assert_eq!(ctx.pending_error, err::OK);
    }

    // The services of a dict (slice 4d): R28 to R32 and R3 on a dict, each
    // in a process of its own with a heap.

    /// The box `AZVK_DICT` whose payload is `handle`.
    fn dict_box(handle: u64) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::DICT),
            payload: handle,
        }
    }

    /// The box `AZVK_FLOAT` of `value`: its bit pattern, as the lowering
    /// writes it.
    fn float_box(value: f64) -> crate::AzroValue {
        crate::AzroValue {
            meta: u64::from(crate::kind::FLOAT),
            payload: value.to_bits(),
        }
    }

    /// A box the heap refuses: the all-zero box.
    fn zero_box() -> crate::AzroValue {
        crate::AzroValue {
            meta: 0,
            payload: 0,
        }
    }

    /// A box of a reserved kind.
    fn reserved_box() -> crate::AzroValue {
        crate::AzroValue {
            meta: 200,
            payload: 0,
        }
    }

    /// R28 on the pairs `keys[n]` and `values[n]`: the status and the box it
    /// wrote (a sentinel when it failed, which must still be there).
    fn dict_new(
        ctx: &mut AzroThread,
        keys: &[crate::AzroValue],
        values: &[crate::AzroValue],
    ) -> (i32, crate::AzroValue) {
        assert_eq!(keys.len(), values.len());
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live
        // for the call and `out` is its own slot.
        let status = unsafe {
            crate::azro_dict_new(
                ctx,
                keys.len() as u64,
                keys.as_ptr(),
                values.as_ptr(),
                &mut out,
            )
        };
        (status, out)
    }

    /// R30 on the box `dict` with the key box `key`: the status and the box it
    /// wrote.
    fn dict_get(
        ctx: &mut AzroThread,
        dict: &crate::AzroValue,
        key: &crate::AzroValue,
    ) -> (i32, crate::AzroValue) {
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_dict_get(ctx, dict, key, &mut out) };
        (status, out)
    }

    /// R29 on the box `dict`: the status and the length it wrote.
    fn dict_len(ctx: &mut AzroThread, dict: &crate::AzroValue) -> (i32, u64) {
        let mut length = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the box is live.
        let status = unsafe { crate::azro_dict_len(ctx, dict, &mut length) };
        (status, length)
    }

    /// R32 on the box `dict` with the key box `key`: the status and the byte
    /// it wrote (a sentinel when it failed).
    fn dict_has(
        ctx: &mut AzroThread,
        dict: &crate::AzroValue,
        key: &crate::AzroValue,
    ) -> (i32, u8) {
        let mut has = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_dict_has(ctx, dict, key, &mut has) };
        (status, has)
    }

    /// R31 on the box `dict`: the status.
    fn dict_set(
        ctx: &mut AzroThread,
        dict: &crate::AzroValue,
        key: &crate::AzroValue,
        value: &crate::AzroValue,
    ) -> i32 {
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        unsafe { crate::azro_dict_set(ctx, dict, key, value) }
    }

    /// A static string element of `text`, as generated code passes one.
    fn static_text(text: &[u8]) -> heap::Element {
        heap::Element::immediate(
            u64::from(crate::kind::STR_STATIC) | ((text.len() as u64) << 8),
            text.as_ptr() as u64,
        )
    }

    /// The text of a formatted dict with its entries in any order: the
    /// entries sorted, so a dict of several keys compares without its order
    /// of slots.
    fn sorted_entries(text: &[u8]) -> Vec<String> {
        let text = String::from_utf8_lossy(text);
        let inner = text
            .strip_prefix('{')
            .and_then(|text| text.strip_suffix('}'))
            .expect("a dict formats between braces");
        let mut entries: Vec<String> = inner
            .split(", ")
            .filter(|entry| !entry.is_empty())
            .map(str::to_owned)
            .collect();
        entries.sort();
        entries
    }

    /// R28 builds a dict behind one handle, two equal keys of the literal
    /// keep the last value, R29 reads the count, R30 reads by a key, R32
    /// answers the membership, the empty dict has the length 0, and R19
    /// releases the handle: the slots of the thread return to their count of
    /// entry.
    fn the_dict_services_build_read_and_release() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(
            &mut ctx,
            &[static_box_of(b"a"), static_box_of(b"b")],
            &[int_box(1), int_box(2)],
        );
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(dict.kind(), crate::kind::DICT);
        assert_eq!(
            dict.meta,
            u64::from(crate::kind::DICT),
            "nothing above the kind byte"
        );
        assert_eq!(ctx.roots().live_slots(), 1, "the handle of the container");
        assert_eq!(ctx.pending_error, 0);
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 2));
        assert_eq!(
            dict_get(&mut ctx, &dict, &static_box_of(b"b")).1,
            int_box(2)
        );
        assert_eq!(
            dict_has(&mut ctx, &dict, &static_box_of(b"a")),
            (err::OK, 1)
        );
        assert_eq!(
            dict_has(&mut ctx, &dict, &static_box_of(b"z")),
            (err::OK, 0)
        );
        assert_eq!(
            ctx.roots().live_slots(),
            1,
            "an immediate registers no slot"
        );
        // The empty dict: no key or value pointer is needed.
        let (status, empty) = dict_new(&mut ctx, &[], &[]);
        assert_eq!(status, err::OK);
        assert_eq!(dict_len(&mut ctx, &empty), (err::OK, 0));
        assert_eq!(
            dict_has(&mut ctx, &empty, &static_box_of(b"a")),
            (err::OK, 0)
        );
        assert_eq!(ctx.roots().live_slots(), 2);
        // Two equal keys in the literal: one entry, the last value (R31).
        let (status, twice) = dict_new(
            &mut ctx,
            &[static_box_of(b"k"), static_box_of(b"k")],
            &[int_box(1), int_box(2)],
        );
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(dict_len(&mut ctx, &twice), (err::OK, 1));
        assert_eq!(
            dict_get(&mut ctx, &twice, &static_box_of(b"k")).1,
            int_box(2)
        );
        for handle in [dict.payload, empty.payload, twice.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(ctx.pending_error, 0);
    }

    /// R28 refuses, before anything is allocated, a count over the limit of
    /// the language (the error 13), a null key or value array with pairs, and
    /// a key or a value that is not a box the heap stores: a reserved kind,
    /// the all-zero box, a handle that names no live slot (A9, the error 7);
    /// a key of a kind the language refuses is the error 8 with `unhashable
    /// type: <type>` (D-C8). Each leaves the result untouched and roots
    /// nothing. R29 to R32 refuse a box that is no dict and a null out
    /// pointer with the error 7, before they read anything.
    fn the_dict_service_refuses_before_it_allocates() {
        let mut ctx = bound(HEAP_BYTES);
        let too_many = vec![int_box(1); heap::COLLECTION_LIMIT + 1];
        let (status, out) = dict_new(&mut ctx, &too_many, &too_many);
        assert_eq!(status, err::SIZE_LIMIT);
        assert_eq!(ctx.text, "size limit exceeded: 1000000");
        assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        drop(too_many);
        let one = [int_box(1)];
        let mut out = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; `out` is its own.
        assert_eq!(
            unsafe { crate::azro_dict_new(&mut *ctx, 1, one.as_ptr(), std::ptr::null(), &mut out) },
            err::INTERNAL
        );
        assert_eq!((out.meta, out.payload), (7, 9));
        let (status, list) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let (status, dict) = dict_new(&mut ctx, &[static_box_of(b"a")], &[int_box(1)]);
        assert_eq!(status, err::OK);
        let before = ctx.roots().live_slots();
        assert_eq!(before, 2);
        let refused = [
            reserved_box(),
            zero_box(),
            dict_box(8),
            crate::AzroValue {
                meta: u64::from(crate::kind::STR),
                payload: 8,
            },
            crate::AzroValue {
                meta: u64::from(crate::kind::REF),
                payload: 8,
            },
        ];
        for bad in refused {
            let (status, out) = dict_new(&mut ctx, &[one[0], bad], &[int_box(1), int_box(2)]);
            assert_eq!(status, err::INTERNAL, "the key of kind {}", bad.kind());
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!((out.meta, out.payload), (7, 9));
            let (status, out) = dict_new(&mut ctx, &[int_box(1), int_box(2)], &[one[0], bad]);
            assert_eq!(status, err::INTERNAL, "the value of kind {}", bad.kind());
            assert_eq!((out.meta, out.payload), (7, 9));
            assert_eq!(ctx.roots().live_slots(), before, "nothing stays rooted");
        }
        for (key, ty) in [(list, "list"), (dict, "dict")] {
            let (status, out) = dict_new(&mut ctx, &[key], &[int_box(1)]);
            assert_eq!(status, err::TYPE, "a key of type {ty}");
            assert_eq!(ctx.pending_error, err::TYPE);
            assert_eq!(ctx.text, format!("type error: unhashable type: {ty}"));
            assert_eq!((out.meta, out.payload), (7, 9));
            assert_eq!(ctx.roots().live_slots(), before, "nothing stays rooted");
        }
        // R29 to R32 on a box of another kind of a value: the type error by
        // name (F2 of the review VERIFY-53; before, the error 7), nothing
        // read. The all-zero box stays the error 7.
        let key = static_box_of(b"a");
        assert_eq!(dict_len(&mut ctx, &int_box(1)), (err::TYPE, 5));
        assert_eq!(ctx.text, "type error: expected dict, got int");
        assert_eq!(dict_get(&mut ctx, &int_box(1), &key), (err::TYPE, out));
        assert_eq!(
            dict_set(&mut ctx, &int_box(1), &key, &int_box(1)),
            err::TYPE
        );
        assert_eq!(dict_has(&mut ctx, &key, &key), (err::TYPE, 5));
        assert_eq!(ctx.text, "type error: expected dict, got str");
        assert_eq!(dict_has(&mut ctx, &zero_box(), &key), (err::INTERNAL, 5));
        assert_eq!(
            dict_set(&mut ctx, &dict_box(8), &key, &int_box(1)),
            err::INTERNAL
        );
        assert_eq!(dict_len(&mut ctx, &dict_box(8)), (err::INTERNAL, 5));
        // R30 and R31 on a box of a kind the retired interpreter indexes with
        // an int (a list, a tuple, a string), reached with a key the
        // interpreter refuses as an index: its text, which names the key
        // (`do_index` calls `as_int`; the condition 1 of VERIFY-56, the
        // decision (312)). Before, `expected dict, got list`.
        let int_key = int_box(3);
        for indexed in [
            list,
            crate::AzroValue {
                meta: 8,
                payload: 0,
            },
            static_box_of(b"ab"),
        ] {
            let named = crate::kind_name(indexed.kind());
            let before = ctx.roots().live_slots();
            assert_eq!(
                dict_get(&mut ctx, &indexed, &key),
                (err::TYPE, out),
                "the box of kind {named}"
            );
            assert_eq!(ctx.pending_error, err::TYPE);
            assert_eq!(ctx.text, "type error: expected int, got str");
            assert_eq!(dict_set(&mut ctx, &indexed, &key, &int_box(1)), err::TYPE);
            assert_eq!(ctx.text, "type error: expected int, got str");
            // A key the interpreter reads an element with: the divergence
            // recorded in the plan (6.4) stays a refusal by the kind of the
            // box, as for every other wrong-kind box.
            assert_eq!(dict_get(&mut ctx, &indexed, &int_key), (err::TYPE, out));
            assert_eq!(ctx.text, format!("type error: expected dict, got {named}"));
            // R29 and R32 are reached without a key: the kind of the box.
            assert_eq!(dict_len(&mut ctx, &indexed), (err::TYPE, 5));
            assert_eq!(ctx.text, format!("type error: expected dict, got {named}"));
            assert_eq!(dict_has(&mut ctx, &indexed, &key), (err::TYPE, 5));
            assert_eq!(ctx.text, format!("type error: expected dict, got {named}"));
            assert_eq!(ctx.roots().live_slots(), before, "nothing stays rooted");
        }
        // The list services on a box of another kind of a value: the type
        // error by name (the mirror of the condition F2 of VERIFY-53; before,
        // the error 7).
        for (other, ty) in [
            (dict, "dict"),
            (static_box_of(b"ab"), "str"),
            (int_box(1), "int"),
        ] {
            let before = ctx.roots().live_slots();
            let text = format!("type error: expected list, got {ty}");
            assert_eq!(list_len(&mut ctx, &other), (err::TYPE, 5), "{text}");
            assert_eq!(ctx.text, text);
            assert_eq!(list_get(&mut ctx, &other, 0), (err::TYPE, out));
            assert_eq!(list_set(&mut ctx, &other, 0, &int_box(1)), err::TYPE);
            assert_eq!(list_append(&mut ctx, &other, &int_box(1)), err::TYPE);
            assert_eq!(ctx.pending_error, err::TYPE);
            assert_eq!(ctx.text, text);
            assert_eq!(ctx.roots().live_slots(), before, "nothing stays rooted");
        }
        // A null out pointer is an internal error of the caller.
        // SAFETY: `ctx` is live and owned by the scenario; the box is live.
        assert_eq!(
            unsafe { crate::azro_dict_len(&mut *ctx, &dict, std::ptr::null_mut()) },
            err::INTERNAL
        );
        assert_eq!(
            unsafe { crate::azro_dict_get(&mut *ctx, &dict, &key, std::ptr::null_mut()) },
            err::INTERNAL
        );
        assert_eq!(
            unsafe { crate::azro_dict_has(&mut *ctx, &dict, &key, std::ptr::null_mut()) },
            err::INTERNAL
        );
        assert_eq!(
            dict_len(&mut ctx, &dict),
            (err::OK, 1),
            "the dict is intact"
        );
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// R30 reads by a key and raises the error 18 for an absent one, with the
    /// key as the language prints it (its bytes for a string); it refuses an
    /// unhashable key with the error 8; a value that carries a handle comes
    /// back under a new handle of the calling thread, which reads the nested
    /// dict after a pause. R32 raises nothing for an absent key.
    fn the_dict_service_reads_and_raises_the_error_18() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(
            &mut ctx,
            &[static_box_of(b"a"), static_box_of(b"b")],
            &[int_box(1), int_box(2)],
        );
        assert_eq!(status, err::OK);
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(
            dict_get(&mut ctx, &dict, &static_box_of(b"a")),
            (err::OK, int_box(1))
        );
        assert_eq!(
            ctx.roots().live_slots(),
            1,
            "an immediate registers no slot"
        );
        let sentinel = crate::AzroValue {
            meta: 7,
            payload: 9,
        };
        for (key, text) in [
            (static_box_of(b"z"), "key not found: `z`"),
            (int_box(7), "key not found: `7`"),
            (float_box(2.5), "key not found: `2.5`"),
            (bool_box(true), "key not found: `true`"),
        ] {
            let (status, out) = dict_get(&mut ctx, &dict, &key);
            assert_eq!(status, err::KEY, "the key {text}");
            assert_eq!(ctx.pending_error, err::KEY);
            assert_eq!(ctx.text, text);
            assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        }
        // A built string as a key: its bytes name it in the error.
        let key = built_string(&mut ctx, b"mi", b"ssing");
        let (status, _) = dict_get(&mut ctx, &dict, &key);
        assert_eq!(status, err::KEY);
        assert_eq!(ctx.text, "key not found: `missing`");
        assert_eq!(release(&mut ctx, key.payload), err::OK);
        // R32 answers the membership; both refuse an unhashable key.
        assert_eq!(
            dict_has(&mut ctx, &dict, &static_box_of(b"b")),
            (err::OK, 1)
        );
        assert_eq!(
            dict_has(&mut ctx, &dict, &static_box_of(b"z")),
            (err::OK, 0)
        );
        assert_eq!(dict_has(&mut ctx, &dict, &dict), (err::TYPE, 5));
        assert_eq!(ctx.text, "type error: unhashable type: dict");
        assert_eq!(dict_get(&mut ctx, &dict, &dict), (err::TYPE, sentinel));
        // A value that carries a handle: a nested dict, under a new handle.
        let (status, inner) = dict_new(&mut ctx, &[static_box_of(b"y")], &[int_box(7)]);
        assert_eq!(status, err::OK);
        let (status, nested) = dict_new(&mut ctx, &[static_box_of(b"x")], &[inner]);
        assert_eq!(status, err::OK);
        assert_eq!(release(&mut ctx, inner.payload), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        assert_eq!(ctx.roots().live_slots(), 2);
        let (status, read) = dict_get(&mut ctx, &nested, &static_box_of(b"x"));
        assert_eq!(status, err::OK);
        assert_eq!(read.kind(), crate::kind::DICT);
        assert_ne!(read.payload, inner.payload, "a new handle for the read");
        assert_eq!(ctx.roots().live_slots(), 3, "the read registered one slot");
        assert_eq!(
            dict_get(&mut ctx, &read, &static_box_of(b"y")).1,
            int_box(7)
        );
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 2);
        for handle in [dict.payload, nested.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// The equality of the keys is the one of the compiled `==` (A11, the
    /// decision (161)): `1` and `1.0` are one key, read and written through
    /// either; `true` and the null value are keys of their own, which neither
    /// `1` nor `0` finds; a static string and a built one of the same bytes
    /// are one key.
    fn the_keys_one_one_float_and_true_follow_the_decision_161() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(
            &mut ctx,
            &[int_box(1), bool_box(true), none_box()],
            &[int_box(10), int_box(20), int_box(30)],
        );
        assert_eq!(status, err::OK);
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 3), "three keys");
        assert_eq!(dict_get(&mut ctx, &dict, &float_box(1.0)).1, int_box(10));
        assert_eq!(dict_get(&mut ctx, &dict, &int_box(1)).1, int_box(10));
        assert_eq!(dict_get(&mut ctx, &dict, &bool_box(true)).1, int_box(20));
        assert_eq!(dict_get(&mut ctx, &dict, &none_box()).1, int_box(30));
        assert_eq!(dict_has(&mut ctx, &dict, &int_box(1)), (err::OK, 1));
        assert_eq!(
            dict_has(&mut ctx, &dict, &int_box(0)),
            (err::OK, 0),
            "the null value is no 0"
        );
        // A store through 1.0 replaces the value of the key 1: still three keys.
        assert_eq!(
            dict_set(&mut ctx, &dict, &float_box(1.0), &int_box(11)),
            err::OK
        );
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 3));
        assert_eq!(dict_get(&mut ctx, &dict, &int_box(1)).1, int_box(11));
        assert_eq!(
            dict_set(&mut ctx, &dict, &int_box(2), &int_box(50)),
            err::OK
        );
        assert_eq!(dict_get(&mut ctx, &dict, &float_box(2.0)).1, int_box(50));
        // Strings: static and built, one key.
        let built = built_string(&mut ctx, b"na", b"me");
        assert_eq!(dict_set(&mut ctx, &dict, &built, &int_box(60)), err::OK);
        assert_eq!(release(&mut ctx, built.payload), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 5));
        assert_eq!(
            dict_get(&mut ctx, &dict, &static_box_of(b"name")).1,
            int_box(60)
        );
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(ctx.pending_error, 0, "no service refused anything");
    }

    /// R31 replaces the value of a key present without growing the count and
    /// inserts an absent one; an unhashable key is the error 8 and a key or a
    /// value the heap refuses is the error 7, each with the dict unchanged; a
    /// managed string is stored by its reference: the handle of the value
    /// released, the string stays readable through the dict after a pause.
    fn the_dict_service_writes_and_raises_its_errors() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(
            &mut ctx,
            &[static_box_of(b"a"), static_box_of(b"b")],
            &[int_box(1), int_box(2)],
        );
        assert_eq!(status, err::OK);
        assert_eq!(
            dict_set(&mut ctx, &dict, &static_box_of(b"a"), &int_box(10)),
            err::OK
        );
        assert_eq!(
            dict_get(&mut ctx, &dict, &static_box_of(b"a")).1,
            int_box(10)
        );
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 2));
        assert_eq!(
            dict_set(&mut ctx, &dict, &int_box(3), &bool_box(true)),
            err::OK
        );
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 3));
        assert_eq!(dict_get(&mut ctx, &dict, &int_box(3)).1, bool_box(true));
        assert_eq!(ctx.roots().live_slots(), 1);
        let (status, other) = dict_new(&mut ctx, &[], &[]);
        assert_eq!(status, err::OK);
        for key in [other, dict] {
            assert_eq!(dict_set(&mut ctx, &dict, &key, &int_box(9)), err::TYPE);
            assert_eq!(ctx.text, "type error: unhashable type: dict");
        }
        for bad in [reserved_box(), zero_box(), dict_box(8)] {
            assert_eq!(dict_set(&mut ctx, &dict, &bad, &int_box(9)), err::INTERNAL);
            assert_eq!(
                dict_set(&mut ctx, &dict, &static_box_of(b"a"), &bad),
                err::INTERNAL
            );
            assert_eq!(ctx.pending_error, err::INTERNAL);
        }
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 3), "unchanged");
        assert_eq!(
            dict_get(&mut ctx, &dict, &static_box_of(b"a")).1,
            int_box(10),
            "unchanged"
        );
        // A managed string stored by its reference.
        let string = built_string(&mut ctx, b"over", b"written");
        assert_eq!(
            dict_set(&mut ctx, &dict, &static_box_of(b"a"), &string),
            err::OK
        );
        assert_eq!(release(&mut ctx, string.payload), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        let (status, read) = dict_get(&mut ctx, &dict, &static_box_of(b"a"));
        assert_eq!(status, err::OK);
        assert_ne!(read.payload, string.payload);
        assert_eq!(string_bytes(&mut ctx, &read), b"overwritten");
        assert_eq!(release(&mut ctx, read.payload), err::OK);
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
        assert_eq!(release(&mut ctx, other.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
        // A successful service writes no error (6.1): the code of the last
        // refusal stays pending.
        assert_eq!(ctx.pending_error, err::INTERNAL);
    }

    /// R31 raises the error 13 when the count would pass the limit of the
    /// language: a dict filled to 1,000,000 entries on a heap that holds it,
    /// then one key too many, with the dict unchanged and usable.
    fn the_dict_service_raises_the_error_13_at_the_limit() {
        let mut ctx = bound(512 * 1024 * 1024);
        // F6 of the review VERIFY-53: the largest capacity of a dict is the
        // smallest power of two that holds the limit; a creation above it is
        // the error 13, as a count above the limit is.
        assert_eq!(heap::MAX_DICT_CAPACITY, 1 << 20);
        assert!(heap::new_dict(&mut ctx, heap::MAX_DICT_CAPACITY).is_ok());
        let too_large = heap::new_dict(&mut ctx, heap::MAX_DICT_CAPACITY + 1);
        let Err(error) = too_large else {
            panic!("a capacity over the largest one is refused")
        };
        assert_eq!(error.code(), err::SIZE_LIMIT);
        let (status, dict) = dict_new(&mut ctx, &[], &[]);
        assert_eq!(status, err::OK);
        for key in 0..heap::COLLECTION_LIMIT as i64 {
            assert_eq!(
                dict_set(&mut ctx, &dict, &int_box(key), &int_box(key)),
                err::OK
            );
        }
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 1_000_000));
        assert_eq!(
            dict_set(&mut ctx, &dict, &int_box(-1), &int_box(0)),
            err::SIZE_LIMIT
        );
        assert_eq!(ctx.text, "size limit exceeded: 1000000");
        assert_eq!(dict_len(&mut ctx, &dict), (err::OK, 1_000_000));
        assert_eq!(dict_has(&mut ctx, &dict, &int_box(-1)), (err::OK, 0));
        assert_eq!(
            dict_get(&mut ctx, &dict, &int_box(999_999)).1,
            int_box(999_999)
        );
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
    }

    /// R3 on a dict formats it as the retired interpreter did: the braces
    /// around the entries joined by `, `, each a key and its value separated
    /// by `: `, a static string and a managed one in single quotes, the
    /// immediates as `print` writes them, a nested dict, and a dict that
    /// contains itself as `{...}`. A temporary root ends with the print.
    fn the_print_service_formats_a_dict_like_the_interpreter() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, empty) = dict_new(&mut ctx, &[], &[]);
        assert_eq!(status, err::OK);
        let (status, person) = dict_new(
            &mut ctx,
            &[static_box_of(b"name")],
            &[static_box_of(b"Ada")],
        );
        assert_eq!(status, err::OK);
        let (status, one) = dict_new(&mut ctx, &[int_box(1)], &[static_box_of(b"one")]);
        assert_eq!(status, err::OK);
        let (status, inner) = dict_new(&mut ctx, &[static_box_of(b"y")], &[int_box(7)]);
        assert_eq!(status, err::OK);
        let (status, nested) = dict_new(&mut ctx, &[static_box_of(b"x")], &[inner]);
        assert_eq!(status, err::OK);
        let managed = built_string(&mut ctx, b"over", b"\twritten");
        let (status, built) = dict_new(&mut ctx, &[static_box_of(b"k")], &[managed]);
        assert_eq!(status, err::OK);
        let (status, mixed) = dict_new(
            &mut ctx,
            &[int_box(1), int_box(2), int_box(3)],
            &[bool_box(true), none_box(), int_box(3)],
        );
        assert_eq!(status, err::OK);
        assert_eq!(release(&mut ctx, inner.payload), err::OK);
        assert_eq!(release(&mut ctx, managed.payload), err::OK);
        let formatted = |ctx: &mut AzroThread, dict: &crate::AzroValue| {
            crate::format_dict_box(ctx, dict).expect("the dict formats")
        };
        assert_eq!(formatted(&mut ctx, &empty), b"{}".to_vec());
        assert_eq!(formatted(&mut ctx, &person), b"{'name': 'Ada'}".to_vec());
        assert_eq!(formatted(&mut ctx, &one), b"{1: 'one'}".to_vec());
        assert_eq!(formatted(&mut ctx, &nested), b"{'x': {'y': 7}}".to_vec());
        assert_eq!(
            formatted(&mut ctx, &built),
            b"{'k': 'over\\twritten'}".to_vec()
        );
        assert_eq!(
            sorted_entries(&formatted(&mut ctx, &mixed)),
            ["1: true", "2: null", "3: 3"].map(str::to_owned).to_vec()
        );
        // A dict that contains itself.
        let (status, itself) = dict_new(&mut ctx, &[], &[]);
        assert_eq!(status, err::OK);
        assert_eq!(
            dict_set(&mut ctx, &itself, &static_box_of(b"me"), &itself),
            err::OK
        );
        assert_eq!(formatted(&mut ctx, &itself), b"{'me': {...}}".to_vec());
        assert_eq!(
            ctx.roots().live_slots(),
            7,
            "a temporary root ends with the print"
        );
        // R3 writes the text and the line.
        // SAFETY: `ctx` is live and owned by the scenario; the box is local.
        assert_eq!(
            unsafe { crate::azro_io_print_value(&mut *ctx, &one) },
            err::OK
        );
        for handle in [
            empty.payload,
            person.payload,
            one.payload,
            nested.payload,
            built.payload,
            mixed.payload,
            itself.payload,
        ] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// A dict passed to a callee and returned by it is the same box under the
    /// handle of its builder: the callee reads and writes it through that
    /// handle and registers no slot; back in the builder the handle is
    /// released once, and a second release of it is the error 7.
    fn a_dict_crosses_a_call_and_comes_back_under_the_same_handle() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(&mut ctx, &[static_box_of(b"a")], &[int_box(1)]);
        assert_eq!(status, err::OK);
        let received = dict;
        assert_eq!(dict_len(&mut ctx, &received), (err::OK, 1));
        assert_eq!(
            dict_set(&mut ctx, &received, &static_box_of(b"b"), &int_box(2)),
            err::OK
        );
        assert_eq!(ctx.roots().live_slots(), 1, "the callee registered no slot");
        let returned = received;
        assert_eq!(
            returned.payload, dict.payload,
            "the caller gets its own handle back"
        );
        assert_eq!(release(&mut ctx, returned.payload), err::OK);
        assert_eq!(
            release(&mut ctx, dict.payload),
            err::INTERNAL,
            "released exactly once"
        );
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// (slice 4d) A dict of the first capacity filled past its growth point
    /// twice grows twice (at 7 and at 14 live entries), each growth handing
    /// back the storage it replaced; the old storages are reclaimed by the
    /// next pause (A6); every key reads back, an absent one is the error 18,
    /// and the ranks of the print name each entry once.
    fn a_dict_grows_twice_and_reads_back() {
        let mut ctx = bound(HEAP_BYTES);
        let dict = heap::new_dict(&mut ctx, heap::FIRST_DICT_CAPACITY).expect("the dict");
        let mut growths = 0;
        let mut old_storages = Vec::new();
        for value in 0..15u64 {
            if let Some(old) =
                heap::dict_set(&mut ctx, &dict, int(value), int(value + 100)).expect("the store")
            {
                growths += 1;
                assert_eq!(
                    heap::dict_len(&mut ctx, &dict).expect("the handle resolves"),
                    value as usize + 1,
                    "the growth comes before the insertion"
                );
                old_storages.push(old);
            }
        }
        assert_eq!(growths, 2, "at 7 and at 14 live entries");
        assert_eq!(heap::dict_len(&mut ctx, &dict), Ok(15));
        assert!(heap::collect(&mut ctx).expect("the pause"));
        for old in old_storages {
            assert!(!heap::is_live(old), "the old storage is reclaimed");
        }
        let storage = heap::load_slot(reference_of(&mut ctx, &dict))
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(
            crate::heap::object::header_data(word_at(storage, 0)),
            32,
            "the capacity doubled twice"
        );
        for value in 0..15u64 {
            let read = heap::dict_get(&mut ctx, &dict, int(value)).expect("reads");
            assert_eq!(
                (read.meta, read.payload, read.reference.bits()),
                (u64::from(crate::kind::INT), value + 100, 0)
            );
            assert!(heap::dict_has(&mut ctx, &dict, int(value)).expect("the probe"));
        }
        assert!(!heap::dict_has(&mut ctx, &dict, int(15)).expect("the probe"));
        assert!(matches!(
            heap::dict_get(&mut ctx, &dict, int(15)),
            Err(HeapError::Key { .. })
        ));
        assert_eq!(ctx.pending_error, err::KEY);
        let mut keys = Vec::new();
        for rank in 0..15 {
            let (key, value) = heap::dict_at(&mut ctx, &dict, rank).expect("the rank");
            assert_eq!(value, int(key.payload + 100));
            keys.push(key.payload);
        }
        keys.sort_unstable();
        assert_eq!(keys, (0..15u64).collect::<Vec<_>>());
        assert!(matches!(
            heap::dict_at(&mut ctx, &dict, 15),
            Err(HeapError::Runtime(_))
        ));
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(dict.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// (slice 4d, the barrier on a key that is a built string) The dict
    /// stores the reference of a managed string used as a key; the handle of
    /// the string is released; a pause that moves the string updates the
    /// reference word of the entry, since the scan of the storage treats it as
    /// a slot: the key is found by its bytes after the pause. A growth then
    /// rehashes the entry into a new storage, reading the key through the
    /// barrier, and the key is found again after another pause, the string
    /// staying alive through the dict alone.
    fn a_built_string_key_survives_a_pause_and_a_growth() {
        let mut ctx = bound(HEAP_BYTES);
        let string = heap::new_string(&mut ctx, b"built key").expect("the string");
        let dict = heap::new_dict(&mut ctx, heap::FIRST_DICT_CAPACITY).expect("the dict");
        let key = heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &string));
        assert_eq!(heap::dict_set(&mut ctx, &dict, key, int(1)), Ok(None));
        assert_eq!(string.remove(&mut ctx), Status::Ok);
        assert!(heap::collect(&mut ctx).expect("the pause"));
        let probe = static_text(b"built key");
        assert!(heap::dict_has(&mut ctx, &dict, probe).expect("the probe"));
        assert_eq!(
            heap::dict_get(&mut ctx, &dict, probe).expect("reads"),
            int(1)
        );
        // Seven other keys: the eighth live entry grows the dict, and the
        // rehash reads the moved key through the barrier.
        let mut grew = false;
        for value in 10..17u64 {
            grew |= heap::dict_set(&mut ctx, &dict, int(value), int(value))
                .expect("the store")
                .is_some();
        }
        assert!(grew, "the dict grew");
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(heap::dict_has(&mut ctx, &dict, probe).expect("the probe after the growth"));
        assert_eq!(
            heap::dict_get(&mut ctx, &dict, probe).expect("reads"),
            int(1)
        );
        assert_eq!(heap::dict_len(&mut ctx, &dict), Ok(8));
        // A second built string of the same bytes is the same key; one of
        // other bytes is a new key.
        let twin = heap::new_string(&mut ctx, b"built key").expect("the string");
        let twin_key = heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &twin));
        assert!(heap::dict_has(&mut ctx, &dict, twin_key).expect("the probe"));
        assert_eq!(twin.remove(&mut ctx), Status::Ok);
        let other = heap::new_string(&mut ctx, b"built kez").expect("the string");
        let other_key = heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &other));
        assert_eq!(heap::dict_set(&mut ctx, &dict, other_key, int(2)), Ok(None));
        assert_eq!(other.remove(&mut ctx), Status::Ok);
        assert_eq!(heap::dict_len(&mut ctx, &dict), Ok(9));
        // The built key goes with the dict: nothing names it afterwards.
        let container = reference_of(&mut ctx, &dict);
        let storage = heap::load_slot(container)
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(dict.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        heap::collect(&mut ctx).expect("the full pause");
        assert!(!heap::is_live(container));
        assert!(!heap::is_live(storage));
    }

    /// (slice 4d, A6) A dict that contains itself, kept by nothing, is
    /// reclaimed by a full pause with its storage; a value a store replaced
    /// is reclaimed by the next pause, and a value another entry keeps stays.
    fn a_dict_kept_by_nothing_is_reclaimed_with_its_replaced_values() {
        let mut ctx = bound(HEAP_BYTES);
        let dict = heap::new_dict(&mut ctx, heap::FIRST_DICT_CAPACITY).expect("the dict");
        let itself = reference_of(&mut ctx, &dict);
        heap::dict_set(
            &mut ctx,
            &dict,
            int(1),
            heap::Element::referenced(crate::kind::DICT, itself),
        )
        .expect("the store");
        let string = heap::new_string(&mut ctx, b"replaced").expect("the string");
        let value = heap::Element::referenced(crate::kind::STR, reference_of(&mut ctx, &string));
        heap::dict_set(&mut ctx, &dict, int(2), value).expect("the store");
        assert_eq!(string.remove(&mut ctx), Status::Ok);
        heap::collect(&mut ctx).expect("the pause");
        let container = reference_of(&mut ctx, &dict);
        let storage = heap::load_slot(container)
            .expect("the slot reads")
            .expect("the storage");
        assert!(heap::is_live(container) && heap::is_live(storage));
        assert_eq!(heap::dict_len(&mut ctx, &dict), Ok(2));
        let kept = heap::dict_get(&mut ctx, &dict, int(2))
            .expect("reads")
            .reference;
        assert!(heap::is_live(kept), "the string is live through the entry");
        // The store below allocates nothing, so the reference is current.
        heap::dict_set(&mut ctx, &dict, int(2), int(9)).expect("the store");
        assert!(heap::collect(&mut ctx).expect("the pause"));
        assert!(!heap::is_live(kept), "the replaced value is reclaimed");
        // The pause above may have moved the container: its reference is read
        // again, right before the handle that keeps it ends.
        let container = reference_of(&mut ctx, &dict);
        let storage = heap::load_slot(container)
            .expect("the slot reads")
            .expect("the storage");
        assert_eq!(dict.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        heap::collect(&mut ctx).expect("the full pause");
        assert!(!heap::is_live(container));
        assert!(!heap::is_live(storage));
    }

    /// (slice 4d) Every word of an unused entry of a dict storage reads zero,
    /// the reference words and the `used` byte included, before and after a
    /// growth: the scan of the storage meets no stale reference (A3).
    fn every_unused_word_of_a_dict_storage_reads_zero() {
        let mut ctx = bound(HEAP_BYTES);
        let dict = heap::new_dict(&mut ctx, heap::FIRST_DICT_CAPACITY).expect("the dict");
        let storage_of = |ctx: &mut AzroThread| -> (ManagedRef, usize) {
            let storage = heap::load_slot(reference_of(ctx, &dict))
                .expect("the slot reads")
                .expect("the storage");
            let capacity = crate::heap::object::header_data(word_at(storage, 0)) as usize;
            (storage, capacity)
        };
        let unused_read_zero = |ctx: &mut AzroThread, live: usize| {
            let (storage, capacity) = storage_of(ctx);
            let mut used = 0;
            for index in 0..capacity {
                let offsets = crate::heap::object::dict_entry_offsets(capacity, index);
                // The byte `used`, read alone: the word that starts there
                // holds the bytes of the next seven entries.
                // SAFETY: the byte `used` of entry `index` is within the storage.
                let used_byte =
                    unsafe { std::ptr::read((storage.bits() as usize + offsets[7]) as *const u8) };
                if used_byte != 0 {
                    used += 1;
                    continue;
                }
                for offset in &offsets[..7] {
                    assert_eq!(
                        word_at(storage, *offset),
                        0,
                        "word at {offset} of entry {index}"
                    );
                }
            }
            assert_eq!(used, live);
        };
        unused_read_zero(&mut ctx, 0);
        for value in 0..7u64 {
            heap::dict_set(&mut ctx, &dict, int(value), int(value)).expect("the store");
        }
        unused_read_zero(&mut ctx, 7);
        heap::dict_set(&mut ctx, &dict, int(7), int(7))
            .expect("the growth")
            .expect("the dict grew");
        unused_read_zero(&mut ctx, 8);
        assert_eq!(storage_of(&mut ctx).1, 16);
        assert_eq!(dict.remove(&mut ctx), Status::Ok);
    }

    // The global roots (AZ-0149): the slots the module-level bindings name.

    /// Roots the value of the box `value` in a slot of the global table, the
    /// way a function stores a managed value into a module-level binding,
    /// then releases the handle of the frame that built the value: the frame
    /// has ended, and the global slot roots the value alone. Returns the
    /// handle of the binding.
    fn stored_into_a_binding(ctx: &mut AzroThread, value: &crate::AzroValue) -> u64 {
        let handle = heap::global_register(ctx, value.payload).expect("the global slot");
        assert!(heap::GlobalHandle::is_global(handle));
        assert_eq!(release(ctx, value.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0, "no frame holds the value");
        assert_eq!(heap::global_live_slots(), 1);
        handle
    }

    /// The box of the module-level binding that holds `value`: the two words
    /// of the box of the service, with the global handle in the payload.
    fn binding_box(value: &crate::AzroValue, handle: u64) -> crate::AzroValue {
        crate::AzroValue {
            meta: value.meta,
            payload: handle,
        }
    }

    /// A list a function stored into a module-level binding, whose frame has
    /// ended, is rooted by the global slot alone: a forced pause moves it,
    /// the slot is rewritten, and the services of a list read it back intact
    /// through the global handle, a growth included.
    fn a_list_in_a_global_slot_survives_a_moving_collection() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let handle = stored_into_a_binding(&mut ctx, &list);
        let binding = binding_box(&list, handle);
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(
            before, after,
            "the list rooted by a global slot alone is evacuated"
        );
        assert!(heap::is_live(after));
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 2));
        assert_eq!(list_get(&mut ctx, &binding, 0).1.payload, 1);
        assert_eq!(list_get(&mut ctx, &binding, 1).1.payload, 2);
        // The writes go through the global handle, and the third append
        // grows the list: an allocation, which may run a pause.
        assert_eq!(list_set(&mut ctx, &binding, 1, &int_box(20)), err::OK);
        assert_eq!(list_append(&mut ctx, &binding, &int_box(3)), err::OK);
        assert_eq!(list_append(&mut ctx, &binding, &int_box(4)), err::OK);
        assert_eq!(list_append(&mut ctx, &binding, &int_box(5)), err::OK);
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 5));
        assert!(heap::collect(&mut ctx).expect("a second collection runs"));
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 5));
        for (index, value) in [1, 20, 3, 4, 5].into_iter().enumerate() {
            let (status, element) = list_get(&mut ctx, &binding, index as i64);
            assert_eq!(status, err::OK);
            assert_eq!(element.payload, value);
        }
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// A module-level binding is assigned a new list: the old one is rooted
    /// by the global slot no longer, and the pause that follows reclaims it.
    /// The binding keeps its slot and reads the new value.
    fn an_overwritten_global_slot_reclaims_its_old_value() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, old) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let handle = stored_into_a_binding(&mut ctx, &old);
        // The first pause sees the old list rooted by the global slot and
        // moves it to the address the next pause reclaims.
        heap::collect(&mut ctx).expect("the pause");
        assert!(heap::is_live(
            heap::global_load(&mut ctx, handle).expect("the reference")
        ));
        let (status, new) = list_new(&mut ctx, &[int_box(2), int_box(3)]);
        assert_eq!(status, err::OK);
        // The address is read after the last pause that can move the old
        // list (under the hook, the one before the allocation above).
        let old_address = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::is_live(old_address));
        // The value is rooted by the handle of its frame before the store and
        // by the global slot after it; the frame ends.
        heap::global_store(&mut ctx, handle, new.payload).expect("the store");
        assert_eq!(release(&mut ctx, new.payload), err::OK);
        assert_eq!(heap::global_live_slots(), 1, "the binding keeps its slot");
        heap::collect(&mut ctx).expect("the pause");
        assert!(
            !heap::is_live(old_address),
            "the old value of the binding is reclaimed"
        );
        let binding = binding_box(&new, handle);
        assert_eq!(list_len(&mut ctx, &binding), (err::OK, 2));
        assert_eq!(list_get(&mut ctx, &binding, 0).1.payload, 2);
        assert_eq!(list_get(&mut ctx, &binding, 1).1.payload, 3);
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// AZ-0160: a module-level binding assigned again and again keeps the one
    /// slot its first store registered. Each later store goes through the C
    /// entry `azro_rt_global_store`: the new value takes the slot, the frame
    /// that built it releases its own handle, the slot roots the previous
    /// value no longer, and the pause between two stores reclaims it. The
    /// count of the live slots stays one from the registration to the release
    /// of the binding, where a registration per store would have counted one
    /// per iteration (F81-3). A value that carries no handle empties the slot,
    /// which stays a slot of the table and scans as no object; the next value
    /// that carries one takes it again. A handle of a thread is refused and
    /// the slot keeps its value.
    fn a_binding_assigned_again_keeps_one_slot_and_reclaims_the_old_values() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, first) = list_new(&mut ctx, &[int_box(0)]);
        assert_eq!(status, err::OK);
        let handle = stored_into_a_binding(&mut ctx, &first);
        heap::collect(&mut ctx).expect("the pause");
        for round in 1..=64i64 {
            let (status, next) = list_new(&mut ctx, &[int_box(round)]);
            assert_eq!(status, err::OK, "{}", ctx.text);
            // The address of the value of the binding after the last pause
            // that can move it: the one before the allocation above, under
            // the hook; the explicit pause of the round before, without it.
            let old = heap::global_load(&mut ctx, handle).expect("the reference");
            assert!(
                heap::is_live(old),
                "round {round}: the previous value is live"
            );
            // SAFETY: `ctx` is live and owned by the scenario; the handle is
            // the one the registration returned and the payload the one of a
            // live slot of this thread.
            assert_eq!(
                unsafe { crate::azro_rt_global_store(&mut *ctx, handle, next.payload) },
                err::OK,
                "{}",
                ctx.text
            );
            assert_eq!(release(&mut ctx, next.payload), err::OK);
            assert_eq!(
                heap::global_live_slots(),
                1,
                "round {round}: the binding keeps its one slot"
            );
            assert_eq!(
                ctx.roots().live_slots(),
                0,
                "round {round}: no frame holds a value"
            );
            // The pause between this store and the next.
            heap::collect(&mut ctx).expect("the pause");
            assert!(
                !heap::is_live(old),
                "round {round}: the old value of the binding is reclaimed"
            );
            let binding = binding_box(&next, handle);
            assert_eq!(list_len(&mut ctx, &binding), (err::OK, 1));
            assert_eq!(list_get(&mut ctx, &binding, 0).1.payload, round as u64);
        }
        // The binding takes a value that carries no handle: the slot empties
        // and stays; a pause scans the empty slot; the next value takes it.
        // SAFETY: `ctx` is live and owned by the scenario; the handle is the
        // one the registration returned.
        assert_eq!(
            unsafe { crate::azro_rt_global_store(&mut *ctx, handle, heap::NO_HANDLE) },
            err::OK
        );
        assert_eq!(heap::global_live_slots(), 1, "an emptied slot stays a slot");
        assert_eq!(
            heap::global_load(&mut ctx, handle).expect("the reference"),
            ManagedRef::from_bits(0)
        );
        heap::collect(&mut ctx).expect("the pause scans the empty slot");
        assert_eq!(heap::global_live_slots(), 1);
        let (status, last) = list_new(&mut ctx, &[int_box(99)]);
        assert_eq!(status, err::OK);
        // SAFETY: as above.
        assert_eq!(
            unsafe { crate::azro_rt_global_store(&mut *ctx, handle, last.payload) },
            err::OK
        );
        assert_eq!(release(&mut ctx, last.payload), err::OK);
        assert_eq!(
            list_get(&mut ctx, &binding_box(&last, handle), 0).1.payload,
            99
        );
        // The handle of a thread names no slot of the table: refused, and the
        // slot keeps its value.
        let (status, other) = list_new(&mut ctx, &[int_box(7)]);
        assert_eq!(status, err::OK);
        let held = heap::global_load(&mut ctx, handle).expect("the reference");
        // SAFETY: as above.
        assert_eq!(
            unsafe { crate::azro_rt_global_store(&mut *ctx, other.payload, other.payload) },
            err::INTERNAL
        );
        assert_eq!(ctx.pending_error, err::INTERNAL);
        ctx.pending_error = 0;
        assert_eq!(
            heap::global_load(&mut ctx, handle).expect("the reference"),
            held,
            "the refused store changed nothing"
        );
        assert_eq!(heap::global_live_slots(), 1);
        assert_eq!(release(&mut ctx, other.payload), err::OK);
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// The binding releases its slot: the pause that follows reclaims the
    /// list. The handle of the released slot names no live slot, the entries
    /// refuse it with the error 7, a second release is refused, and the index
    /// of the slot serves the next binding under a new generation.
    fn a_released_global_slot_reclaims_its_value() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let handle = stored_into_a_binding(&mut ctx, &list);
        heap::collect(&mut ctx).expect("the pause");
        let address = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::is_live(address));
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
        heap::collect(&mut ctx).expect("the pause");
        assert!(
            !heap::is_live(address),
            "the value of the binding is reclaimed"
        );

        let binding = binding_box(&list, handle);
        assert_eq!(
            heap::global_load(&mut ctx, handle).unwrap_err().code(),
            err::INTERNAL
        );
        assert_eq!(ctx.pending_error, err::INTERNAL);
        ctx.pending_error = 0;
        assert_eq!(list_len(&mut ctx, &binding), (err::INTERNAL, 5));
        assert_eq!(ctx.pending_error, err::INTERNAL);
        ctx.pending_error = 0;
        assert_eq!(list_append(&mut ctx, &binding, &int_box(2)), err::INTERNAL);
        ctx.pending_error = 0;
        // A root is removed exactly once.
        assert_eq!(
            heap::global_release(&mut ctx, handle).unwrap_err().code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;

        // The next binding takes the index under a new generation: the old
        // handle stays refused.
        let (status, next) = list_new(&mut ctx, &[int_box(7)]);
        assert_eq!(status, err::OK);
        let next_handle = stored_into_a_binding(&mut ctx, &next);
        assert_ne!(next_handle, handle);
        assert_eq!(heap::global_live_slots(), 1);
        assert_eq!(
            heap::global_load(&mut ctx, handle).unwrap_err().code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;
        assert_eq!(
            list_len(&mut ctx, &binding_box(&next, next_handle)),
            (err::OK, 1)
        );
        heap::global_release(&mut ctx, next_handle).expect("the release");
    }

    /// A global handle and the handle of a thread never alias: the table
    /// refuses the one of the thread, the root structure of the thread refuses
    /// the global one, and R19 releases the handles of a frame alone. The
    /// value was rooted twice; released by its frame, it stays rooted by the
    /// binding.
    fn a_global_handle_and_a_thread_handle_never_alias() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let thread_handle = list.payload;
        assert!(
            !heap::GlobalHandle::is_global(thread_handle),
            "a handle of a thread carries its generation above its index"
        );
        let handle = heap::global_register(&mut ctx, thread_handle).expect("the global slot");
        assert!(heap::GlobalHandle::is_global(handle));
        assert_eq!(heap::global_live_slots(), 1);
        assert_eq!(ctx.roots().live_slots(), 1, "the frame keeps its handle");
        assert_eq!(
            heap::global_load(&mut ctx, thread_handle)
                .unwrap_err()
                .code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;
        assert_eq!(
            ctx.roots().load(RootHandle::from_bits(handle)),
            Err(Status::UnknownHandle)
        );
        assert_eq!(release(&mut ctx, handle), err::INTERNAL);
        assert_eq!(
            heap::global_live_slots(),
            1,
            "the slot of the binding stays"
        );
        ctx.pending_error = 0;
        // A global handle that names no live slot is refused by the services.
        let stale = list_box(heap::GlobalHandle::from_bits(5).bits());
        assert_eq!(list_len(&mut ctx, &stale), (err::INTERNAL, 5));
        ctx.pending_error = 0;
        // The registration refuses the all-zero handle and a word that is no
        // handle, and roots nothing.
        assert_eq!(
            heap::global_register(&mut ctx, 0).unwrap_err().code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;
        assert_eq!(
            heap::global_register(&mut ctx, u64::from(crate::kind::INT) | (2 << 8))
                .unwrap_err()
                .code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;
        assert_eq!(heap::global_live_slots(), 1);
        // The frame ends: the binding keeps the list alive across a pause.
        assert_eq!(release(&mut ctx, thread_handle), err::OK);
        heap::collect(&mut ctx).expect("the pause");
        assert_eq!(list_len(&mut ctx, &list_box(handle)), (err::OK, 1));
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(ctx.pending_error, err::OK);
    }

    /// A string a function stored into a module-level binding reads back
    /// after a pause through the services of a string (R3, R22, R18), and a
    /// list stores it by the reference its global handle names.
    fn a_string_in_a_global_slot_reads_back_after_a_collection() {
        let mut ctx = bound(HEAP_BYTES);
        let string = built_string(&mut ctx, b"azro ", b"global");
        let handle = stored_into_a_binding(&mut ctx, &string);
        let binding = binding_box(&string, handle);
        assert_eq!(string.kind(), crate::kind::STR);
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(before, after, "the string is evacuated");
        assert_eq!(bytes_of_box(&mut ctx, &binding), b"azro global");
        assert_eq!(
            cmp_boxes(&mut ctx, &binding, &static_box(b"azro global")),
            0
        );
        assert_eq!(
            cmp_boxes(&mut ctx, &binding, &static_box(b"azro globbl")),
            -1
        );
        let (status, longer) = concat_boxes(&mut ctx, &binding, &static_box(b" root"));
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(bytes_of_box(&mut ctx, &longer), b"azro global root");
        assert_eq!(release(&mut ctx, longer.payload), err::OK);
        let (status, list) = list_new(&mut ctx, &[binding]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert!(heap::collect(&mut ctx).expect("a second collection runs"));
        let (status, element) = list_get(&mut ctx, &list, 0);
        assert_eq!(status, err::OK);
        assert_eq!(element.kind(), crate::kind::STR);
        assert_eq!(bytes_of_box(&mut ctx, &element), b"azro global");
        assert_eq!(release(&mut ctx, element.payload), err::OK);
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(ctx.pending_error, err::OK);
    }

    /// A dict a function stored into a module-level binding reads back after
    /// a pause through the services of a dict, a growth included.
    fn a_dict_in_a_global_slot_reads_back_after_a_collection() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(&mut ctx, &[int_box(1)], &[int_box(10)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let handle = stored_into_a_binding(&mut ctx, &dict);
        let binding = binding_box(&dict, handle);
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(before, after, "the dict is evacuated: it stayed rooted");
        assert!(heap::is_live(after));
        assert_eq!(dict_len(&mut ctx, &binding), (err::OK, 1));
        assert_eq!(dict_get(&mut ctx, &binding, &int_box(1)).1.payload, 10);
        for value in 2..8u64 {
            assert_eq!(
                dict_set(
                    &mut ctx,
                    &binding,
                    &int_box(value as i64),
                    &int_box(value as i64 * 10)
                ),
                err::OK
            );
        }
        assert!(heap::collect(&mut ctx).expect("a second collection runs"));
        assert_eq!(dict_len(&mut ctx, &binding), (err::OK, 7));
        assert_eq!(dict_has(&mut ctx, &binding, &int_box(6)), (err::OK, 1));
        assert_eq!(dict_get(&mut ctx, &binding, &int_box(6)).1.payload, 60);
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
    }

    /// AZ-0149: a function mutates a list and a dict held by module-level
    /// bindings under the hook that collects before every allocation. Each
    /// growth allocates after the service resolved the container: the pause
    /// moves the container, and the service reads it again through the
    /// global handle before its store. A list held by another binding is
    /// appended as an element and stored as a value: its reference is rooted
    /// across the pause and read again before the store.
    #[test]
    fn a_mutation_of_a_held_list_or_dict_survives_the_hook() {
        in_child_process_with(
            "a_mutation_of_a_held_list_or_dict_survives_the_hook",
            &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")],
            || {
                let mut ctx = bound(HEAP_BYTES);
                assert!(heap::collect_before_alloc());
                let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
                assert_eq!(status, err::OK, "{}", ctx.text);
                let list_handle = stored_into_a_binding(&mut ctx, &list);
                let xs = binding_box(&list, list_handle);
                let (status, dict) = dict_new(&mut ctx, &[int_box(1)], &[int_box(10)]);
                assert_eq!(status, err::OK, "{}", ctx.text);
                let dict_handle = heap::global_register(&mut ctx, dict.payload).expect("the slot");
                assert_eq!(release(&mut ctx, dict.payload), err::OK);
                assert_eq!(heap::global_live_slots(), 2);
                let d = binding_box(&dict, dict_handle);
                assert_eq!(ctx.roots().live_slots(), 0, "no frame holds the containers");
                let before = heap::global_load(&mut ctx, list_handle).expect("the reference");
                for value in 3..=5 {
                    assert_eq!(list_append(&mut ctx, &xs, &int_box(value)), err::OK);
                }
                // The growths ran a pause each; the binding names the moved list.
                let after = heap::global_load(&mut ctx, list_handle).expect("the reference");
                assert_ne!(before, after, "the list of the binding is evacuated");
                assert!(heap::is_live(after));
                assert_eq!(list_set(&mut ctx, &xs, 0, &int_box(7)), err::OK);
                // A dict held by a binding is the value of an entry: a reference
                // value across the growth of the dict.
                for value in 2..=8 {
                    assert_eq!(
                        dict_set(&mut ctx, &d, &int_box(value), &xs),
                        err::OK,
                        "{}",
                        ctx.text
                    );
                }
                assert_eq!(dict_len(&mut ctx, &d), (err::OK, 8));
                let (status, entry) = dict_get(&mut ctx, &d, &int_box(8));
                assert_eq!(status, err::OK);
                assert_eq!(entry.kind(), crate::kind::LIST);
                assert_eq!(list_len(&mut ctx, &entry), (err::OK, 5));
                assert_eq!(list_get(&mut ctx, &entry, 0).1.payload, 7);
                assert_eq!(release(&mut ctx, entry.payload), err::OK);
                assert!(heap::collect(&mut ctx).expect("a collection runs"));
                assert_eq!(list_len(&mut ctx, &xs), (err::OK, 5));
                assert_eq!(list_get(&mut ctx, &xs, 0).1.payload, 7);
                assert_eq!(list_get(&mut ctx, &xs, 4).1.payload, 5);
                assert_eq!(dict_get(&mut ctx, &d, &int_box(1)).1.payload, 10);
                assert_eq!(dict_len(&mut ctx, &d), (err::OK, 8));
                assert_eq!(
                    ctx.roots().live_slots(),
                    0,
                    "the frames released what they read"
                );
                assert_eq!(ctx.pending_error, err::OK);
                heap::global_release(&mut ctx, list_handle).expect("the release");
                heap::global_release(&mut ctx, dict_handle).expect("the release");
            },
        );
    }

    /// The recording of a dict with a string key, the spelling a native
    /// test of a module-level dict asserts.
    #[test]
    fn a_dict_with_a_string_key_prints_its_recording() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, dict) = dict_new(&mut ctx, &[static_box_of(b"a")], &[int_box(2)]);
        assert_eq!(status, err::OK);
        assert_eq!(
            crate::format_dict_box(&mut ctx, &dict).expect("formats"),
            b"{'a': 2}".to_vec()
        );
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
    }

    /// The condition V-1 of the review VERIFY-66, closed: R3 on a list and a
    /// dict held by a global handle prints them once the handles of the frame
    /// are released and a pause has moved them. V-2: a store from a slot that
    /// names a kind without a handle is refused and the slot keeps its value.
    /// V-6: a thread state that is not bound is refused by the four entries.
    fn the_print_service_prints_a_list_and_a_dict_held_by_a_global_handle() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, dict) = dict_new(&mut ctx, &[int_box(1)], &[int_box(2)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let list_handle = heap::global_register(&mut ctx, list.payload).expect("the slot");
        let dict_handle = heap::global_register(&mut ctx, dict.payload).expect("the slot");
        assert_eq!(release(&mut ctx, list.payload), err::OK);
        assert_eq!(release(&mut ctx, dict.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0, "no frame holds the values");
        let list_binding = binding_box(&list, list_handle);
        let dict_binding = binding_box(&dict, dict_handle);
        assert!(heap::collect(&mut ctx).expect("the pause moves both objects"));
        assert_eq!(
            crate::format_list_box(&mut ctx, &list_binding).expect("the list formats"),
            b"[1, 2]".to_vec()
        );
        assert_eq!(
            crate::format_dict_box(&mut ctx, &dict_binding).expect("the dict formats"),
            b"{1: 2}".to_vec()
        );
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let (printed_list, printed_dict) = unsafe {
            (
                crate::azro_io_print_value(&mut *ctx, &list_binding),
                crate::azro_io_print_value(&mut *ctx, &dict_binding),
            )
        };
        assert_eq!(
            (printed_list, printed_dict),
            (err::OK, err::OK),
            "{}",
            ctx.text
        );
        assert_eq!(ctx.pending_error, err::OK);
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "a temporary root ends with the print"
        );
        // V-2: the source of a store is checked as a registration is.
        let (status, other) = list_new(&mut ctx, &[int_box(3)]);
        assert_eq!(status, err::OK);
        let container = ctx
            .roots()
            .load(RootHandle::from_bits(other.payload))
            .unwrap();
        let storage = heap::load_slot(container).unwrap().unwrap();
        let storage_root = crate::explicit::rooted::Rooted::<()>::register(&mut ctx, storage);
        let held = heap::global_load(&mut ctx, list_handle).unwrap();
        assert_eq!(
            heap::global_store(&mut ctx, list_handle, storage_root.handle().bits())
                .unwrap_err()
                .code(),
            err::INTERNAL
        );
        ctx.pending_error = 0;
        assert_eq!(
            heap::global_load(&mut ctx, list_handle).unwrap(),
            held,
            "the refused store changed nothing"
        );
        assert_eq!(storage_root.remove(&mut ctx), Status::Ok);
        // V-6: a thread state that is not bound reaches none of the entries.
        let mut unbound = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        assert!(heap::global_register(&mut unbound, other.payload).is_err());
        assert!(heap::global_store(&mut unbound, list_handle, other.payload).is_err());
        assert!(heap::global_load(&mut unbound, list_handle).is_err());
        assert!(heap::global_release(&mut unbound, list_handle).is_err());
        assert_eq!(heap::global_live_slots(), 2, "nothing changed");
        assert_eq!(release(&mut ctx, other.payload), err::OK);
        heap::global_release(&mut ctx, list_handle).expect("the release");
        heap::global_release(&mut ctx, dict_handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// R33 on the box `list` with the element box `element`: the status and
    /// the byte it wrote (a sentinel when it failed).
    fn list_has(
        ctx: &mut AzroThread,
        list: &crate::AzroValue,
        element: &crate::AzroValue,
    ) -> (i32, u8) {
        let mut has = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_list_has(ctx, list, element, &mut has) };
        (status, has)
    }

    /// R34 on the boxes `a` and `b`: the status and the byte it wrote.
    fn is_same(ctx: &mut AzroThread, a: &crate::AzroValue, b: &crate::AzroValue) -> (i32, u8) {
        let mut same = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_is_same(ctx, a, b, &mut same) };
        (status, same)
    }

    /// R12 under `is` and under `is not` on the boxes `a` and `b` (the row
    /// of `is` of 6.3): the status, and on `AZ_OK` the `bool` the box carries.
    fn dy_is(
        ctx: &mut AzroThread,
        code: i32,
        a: &crate::AzroValue,
        b: &crate::AzroValue,
    ) -> (i32, bool) {
        let mut out = crate::AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live
        // and `out` is a 16-byte slot of the caller.
        let status = unsafe { crate::azro_dy_binop(ctx, code, a, b, &mut out) };
        assert_eq!(
            out.kind(),
            crate::kind::BOOL,
            "the answer of `is` is a `bool`"
        );
        (status, out.payload != 0)
    }

    /// R35 on the boxes `a` and `b`: the status and the byte it wrote.
    fn value_eq(ctx: &mut AzroThread, a: &crate::AzroValue, b: &crate::AzroValue) -> (i32, u8) {
        let mut equal = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_value_eq(ctx, a, b, &mut equal) };
        (status, equal)
    }

    /// R36 on the boxes `text` and `part`: the status and the byte it wrote.
    fn str_contains(
        ctx: &mut AzroThread,
        text: &crate::AzroValue,
        part: &crate::AzroValue,
    ) -> (i32, u8) {
        let mut found = 5;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { crate::azro_str_contains(ctx, text, part, &mut found) };
        (status, found)
    }

    /// R33 answers the membership of an element under the equality of R35
    /// (`1` finds `1.0`, a static string finds a built one, the null value
    /// finds itself), an absent element or an empty list answers 0, and the
    /// service registers no slot.
    fn the_membership_service_answers() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(
            &mut ctx,
            &[int_box(1), int_box(2), static_box_of(b"a"), none_box()],
        );
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(
            list_has(&mut ctx, &list, &int_box(2)),
            (err::OK, 1),
            "{}",
            ctx.text
        );
        assert_eq!(list_has(&mut ctx, &list, &int_box(3)), (err::OK, 0));
        // The decision (161): `1` and `1.0` are one value to `==`.
        assert_eq!(list_has(&mut ctx, &list, &float_box(1.0)), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &list, &bool_box(true)), (err::OK, 0));
        assert_eq!(list_has(&mut ctx, &list, &none_box()), (err::OK, 1));
        // A built string with the bytes of a static element of the list.
        let (status, built) = concat_boxes(&mut ctx, &static_box_of(b""), &static_box_of(b"a"));
        assert_eq!(status, err::OK);
        assert_eq!(list_has(&mut ctx, &list, &built), (err::OK, 1));
        // A list that holds a list: the inner list is found through its
        // handle and through a twin of equal content (the equality of R35).
        let (status, inner) = list_new(&mut ctx, &[int_box(7)]);
        assert_eq!(status, err::OK);
        let (status, twin) = list_new(&mut ctx, &[int_box(7)]);
        assert_eq!(status, err::OK);
        let (status, outer) = list_new(&mut ctx, &[inner]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(list_has(&mut ctx, &outer, &inner), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &outer, &twin), (err::OK, 1));
        assert_eq!(list_has(&mut ctx, &list, &inner), (err::OK, 0));
        let (status, empty) = list_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        assert_eq!(list_has(&mut ctx, &empty, &none_box()), (err::OK, 0));
        assert_eq!(ctx.roots().live_slots(), 6, "the five lists and the string");
        assert_eq!(ctx.pending_error, err::OK);
        for handle in [
            list.payload,
            built.payload,
            inner.payload,
            twin.payload,
            outer.payload,
            empty.payload,
        ] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// R34 names the same object through two boxes that carry one handle,
    /// refuses two lists of equal content, and reads an immediate as itself:
    /// `null is null`, `1 is 1`, and never `1` is `1.0` (two kinds). A list
    /// is never the same as a scalar. Two built strings of equal bytes are
    /// two objects, a built string and a static one two values.
    fn the_identity_service_answers() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, a) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, b) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        assert_eq!(is_same(&mut ctx, &a, &a), (err::OK, 1));
        assert_eq!(is_same(&mut ctx, &a, &b), (err::OK, 0));
        assert_eq!(is_same(&mut ctx, &b, &a), (err::OK, 0));
        assert_eq!(is_same(&mut ctx, &none_box(), &none_box()), (err::OK, 1));
        assert_eq!(is_same(&mut ctx, &int_box(1), &int_box(1)), (err::OK, 1));
        assert_eq!(is_same(&mut ctx, &int_box(1), &int_box(2)), (err::OK, 0));
        assert_eq!(
            is_same(&mut ctx, &int_box(1), &float_box(1.0)),
            (err::OK, 0)
        );
        assert_eq!(is_same(&mut ctx, &a, &int_box(1)), (err::OK, 0));
        assert_eq!(is_same(&mut ctx, &int_box(1), &a), (err::OK, 0));
        assert_eq!(
            is_same(&mut ctx, &static_box_of(b"a"), &static_box_of(b"a")),
            (err::OK, 1)
        );
        let (status, first) = concat_boxes(&mut ctx, &static_box_of(b"a"), &static_box_of(b""));
        assert_eq!(status, err::OK);
        let (status, second) = concat_boxes(&mut ctx, &static_box_of(b"a"), &static_box_of(b""));
        assert_eq!(status, err::OK);
        assert_eq!(is_same(&mut ctx, &first, &first), (err::OK, 1));
        assert_eq!(is_same(&mut ctx, &first, &second), (err::OK, 0));
        assert_eq!(
            is_same(&mut ctx, &first, &static_box_of(b"a")),
            (err::OK, 0)
        );
        assert_eq!(
            ctx.roots().live_slots(),
            4,
            "nothing the service registered"
        );
        assert_eq!(ctx.pending_error, err::OK);
        for handle in [a.payload, b.payload, first.payload, second.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// The `is` of R12 on a handle box answers as R34 does: a list is the
    /// same object through the two boxes that
    /// carry its handle, another list of equal content is another object, and
    /// a list beside a scalar is never the same. Before, the row answered
    /// false for every pair its table did not name.
    fn the_dynamic_identity_of_a_handle_box_answers_as_r34() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, xs) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, ys) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let one = int_box(1);
        for (a, b) in [(&xs, &xs), (&xs, &ys), (&ys, &xs), (&xs, &one), (&one, &xs)] {
            let (status, same) = is_same(&mut ctx, a, b);
            assert_eq!(status, err::OK, "{}", ctx.text);
            for (code, expected) in [(crate::op::IS, same == 1), (crate::op::IS_NOT, same == 0)] {
                let (status, found) = dy_is(&mut ctx, code, a, b);
                assert_eq!(status, err::OK, "{}", ctx.text);
                assert_eq!(
                    found, expected,
                    "{a:?} under the code {code} beside {b:?}: R12 does not answer as R34 does"
                );
            }
        }
        assert_eq!(ctx.pending_error, err::OK);
        for handle in [xs.payload, ys.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// The `is` of R12 on a built string answers as R34 does: a
    /// built string is the same object through the two boxes that carry its
    /// handle, another built string of equal bytes is another object, and a
    /// built string beside a static one of equal bytes is never the same. Two
    /// static strings keep the row of the table: the same value. Before, the
    /// row compared the bytes of two strings, so the second and the third
    /// pair answered true.
    fn the_dynamic_identity_of_a_built_string_answers_as_r34() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, first) = concat_boxes(&mut ctx, &static_box_of(b"a"), &static_box_of(b""));
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, second) = concat_boxes(&mut ctx, &static_box_of(b"a"), &static_box_of(b""));
        assert_eq!(status, err::OK, "{}", ctx.text);
        let text = static_box_of(b"a");
        for (a, b) in [
            (&first, &first),
            (&first, &second),
            (&second, &first),
            (&first, &text),
            (&text, &first),
            (&text, &text),
        ] {
            let (status, same) = is_same(&mut ctx, a, b);
            assert_eq!(status, err::OK, "{}", ctx.text);
            for (code, expected) in [(crate::op::IS, same == 1), (crate::op::IS_NOT, same == 0)] {
                let (status, found) = dy_is(&mut ctx, code, a, b);
                assert_eq!(status, err::OK, "{}", ctx.text);
                assert_eq!(
                    found, expected,
                    "{a:?} under the code {code} beside {b:?}: R12 does not answer as R34 does"
                );
            }
        }
        assert_eq!(ctx.pending_error, err::OK);
        for handle in [first.payload, second.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// R35 compares two lists element by element, two dicts entry by entry,
    /// a static and a built string by their bytes, and two numbers as the
    /// table of the keys does; a list of another length, a dict of another
    /// key and values of two kinds are not equal. A container nested in a
    /// list is compared as a container. Nothing is registered.
    fn the_equality_service_answers() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, a) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let (status, b) = list_new(&mut ctx, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::OK);
        let (status, other) = list_new(&mut ctx, &[int_box(1), int_box(3)]);
        assert_eq!(status, err::OK);
        let (status, longer) = list_new(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::OK);
        let (status, empty) = list_new(&mut ctx, &[]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &a, &b), (err::OK, 1), "{}", ctx.text);
        assert_eq!(value_eq(&mut ctx, &a, &a), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &a, &other), (err::OK, 0));
        assert_eq!(value_eq(&mut ctx, &a, &longer), (err::OK, 0));
        assert_eq!(value_eq(&mut ctx, &empty, &empty), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &a, &empty), (err::OK, 0));
        // `1` is `1.0` to `==`, and `true` is no `1`.
        assert_eq!(
            value_eq(&mut ctx, &int_box(1), &float_box(1.0)),
            (err::OK, 1)
        );
        assert_eq!(
            value_eq(&mut ctx, &int_box(1), &bool_box(true)),
            (err::OK, 0)
        );
        // The null is refused under `==`, two nulls too (AZ-0212): nothing is
        // written, and the thread holds the type error until it is cleared.
        assert_eq!(
            value_eq(&mut ctx, &none_box(), &none_box()),
            (err::TYPE, 5),
            "nothing is written on a refusal"
        );
        ctx.pending_error = err::OK;
        // A list that holds a list and a dict: compared as containers.
        let (status, dict) = dict_new(&mut ctx, &[static_box_of(b"k")], &[int_box(1)]);
        assert_eq!(status, err::OK);
        let (status, twin) = dict_new(&mut ctx, &[static_box_of(b"k")], &[int_box(1)]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &dict, &twin), (err::OK, 1));
        let (_status, nested_a) = list_new(&mut ctx, &[a, dict]);
        let (status, nested_b) = list_new(&mut ctx, &[b, twin]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &nested_a, &nested_b), (err::OK, 1));
        let (status, changed) = dict_new(&mut ctx, &[static_box_of(b"k")], &[int_box(2)]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &dict, &changed), (err::OK, 0));
        let (status, other_key) = dict_new(&mut ctx, &[static_box_of(b"j")], &[int_box(1)]);
        assert_eq!(status, err::OK);
        assert_eq!(value_eq(&mut ctx, &dict, &other_key), (err::OK, 0));
        // A static and a built string of equal bytes.
        let (status, built) = concat_boxes(&mut ctx, &static_box_of(b"a"), &static_box_of(b""));
        assert_eq!(status, err::OK);
        assert_eq!(
            value_eq(&mut ctx, &built, &static_box_of(b"a")),
            (err::OK, 1)
        );
        assert_eq!(
            value_eq(&mut ctx, &built, &static_box_of(b"b")),
            (err::OK, 0)
        );
        assert_eq!(value_eq(&mut ctx, &dict, &a), (err::OK, 0));
        assert_eq!(ctx.pending_error, err::OK);
        let slots = ctx.roots().live_slots();
        for handle in [
            a.payload,
            b.payload,
            other.payload,
            longer.payload,
            empty.payload,
            dict.payload,
            twin.payload,
            nested_a.payload,
            nested_b.payload,
            changed.payload,
            other_key.payload,
            built.payload,
        ] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(slots, 12, "nothing the service registered");
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// The refusals of R33 to R36: a box of another kind is the error 8, the
    /// all-zero box, a null pointer and a handle that names no live slot are
    /// the error 7, and nothing is registered by a refusal.
    fn the_comparison_services_refuse() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, list) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        let slots = ctx.roots().live_slots();
        let mut out: u8 = 0;
        assert_eq!(list_has(&mut ctx, &int_box(1), &int_box(1)), (err::TYPE, 5));
        assert_eq!(ctx.text, "type error: expected list, got int");
        assert_eq!(
            list_has(&mut ctx, &zero_box(), &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(list_has(&mut ctx, &list, &zero_box()), (err::INTERNAL, 5));
        assert_eq!(
            // SAFETY: a null `out` is the refusal under test.
            unsafe { crate::azro_list_has(&mut *ctx, &list, &int_box(1), std::ptr::null_mut()) },
            err::INTERNAL
        );
        assert_eq!(
            // SAFETY: a null element is the refusal under test; `out` is its own byte.
            unsafe { crate::azro_list_has(&mut *ctx, &list, std::ptr::null(), &mut out) },
            err::INTERNAL
        );
        assert_eq!(
            is_same(&mut ctx, &zero_box(), &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            is_same(&mut ctx, &int_box(1), &zero_box()),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            // SAFETY: a null `out` is the refusal under test.
            unsafe {
                crate::azro_is_same(&mut *ctx, &int_box(1), &int_box(1), std::ptr::null_mut())
            },
            err::INTERNAL
        );
        assert_eq!(
            // SAFETY: a null box is the refusal under test; `out` is its own byte.
            unsafe { crate::azro_is_same(&mut *ctx, std::ptr::null(), &int_box(1), &mut out) },
            err::INTERNAL
        );
        assert_eq!(
            value_eq(&mut ctx, &zero_box(), &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            value_eq(&mut ctx, &int_box(1), &zero_box()),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            // SAFETY: a null `out` is the refusal under test.
            unsafe {
                crate::azro_value_eq(&mut *ctx, &int_box(1), &int_box(1), std::ptr::null_mut())
            },
            err::INTERNAL
        );
        assert_eq!(
            str_contains(&mut ctx, &int_box(1), &static_box_of(b"a")),
            (err::TYPE, 5)
        );
        assert_eq!(ctx.text, "type error: expected str, got int");
        assert_eq!(
            str_contains(&mut ctx, &static_box_of(b"a"), &int_box(1)),
            (err::TYPE, 5)
        );
        assert_eq!(
            str_contains(&mut ctx, &zero_box(), &static_box_of(b"a")),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            // SAFETY: a null `out` is the refusal under test.
            unsafe {
                crate::azro_str_contains(
                    &mut *ctx,
                    &static_box_of(b"a"),
                    &static_box_of(b"a"),
                    std::ptr::null_mut(),
                )
            },
            err::INTERNAL
        );
        // A box of a reserved kind: an internal error on every service.
        let reserved = crate::AzroValue {
            meta: 200,
            payload: 0,
        };
        assert_eq!(
            is_same(&mut ctx, &reserved, &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(
            value_eq(&mut ctx, &reserved, &int_box(1)),
            (err::INTERNAL, 5)
        );
        // A handle released: the box names no live slot.
        let released = list;
        assert_eq!(release(&mut ctx, released.payload), err::OK);
        assert_eq!(
            list_has(&mut ctx, &released, &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(is_same(&mut ctx, &released, &released), (err::INTERNAL, 5));
        assert_eq!(
            value_eq(&mut ctx, &released, &int_box(1)),
            (err::INTERNAL, 5)
        );
        assert_eq!(ctx.roots().live_slots(), 0, "a refusal registers nothing");
        let _ = slots;
    }

    /// R36 finds a part in a text, static or built, and an empty part in
    /// every text; a text holds no part longer than itself. Two managed
    /// operands are read through their two handles at once.
    fn the_string_membership_service_answers() {
        let mut ctx = bound(HEAP_BYTES);
        let cat = static_box_of(b"cat");
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"a")),
            (err::OK, 1)
        );
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"cat")),
            (err::OK, 1)
        );
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"t")),
            (err::OK, 1)
        );
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"dog")),
            (err::OK, 0)
        );
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"cats")),
            (err::OK, 0)
        );
        assert_eq!(
            str_contains(&mut ctx, &cat, &static_box_of(b"")),
            (err::OK, 1)
        );
        assert_eq!(
            str_contains(&mut ctx, &static_box_of(b""), &static_box_of(b"a")),
            (err::OK, 0)
        );
        // A built text and a static part, a static text and a built part,
        // then two built operands.
        let (status, built) = concat_boxes(&mut ctx, &static_box_of(b"c"), &static_box_of(b"at"));
        assert_eq!(status, err::OK);
        assert_eq!(
            str_contains(&mut ctx, &built, &static_box_of(b"at")),
            (err::OK, 1)
        );
        assert_eq!(str_contains(&mut ctx, &cat, &built), (err::OK, 1));
        assert_eq!(str_contains(&mut ctx, &built, &built), (err::OK, 1));
        assert_eq!(ctx.roots().live_slots(), 1, "the built string alone");
        assert_eq!(ctx.pending_error, err::OK);
        assert_eq!(release(&mut ctx, built.payload), err::OK);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// A list that contains itself is equal to itself (the identity ends the
    /// walk) and to no other list of equal content; two distinct lists that
    /// each contain themselves are compared until the depth limit of the heap
    /// ends the walk with the error 9 and its text.
    fn a_self_containing_list_is_equal_to_itself_alone() {
        let mut ctx = bound(HEAP_BYTES);
        let (status, xs) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(list_append(&mut ctx, &xs, &xs), err::OK);
        let (status, plain) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        let (status, ys) = list_new(&mut ctx, &[int_box(1)]);
        assert_eq!(status, err::OK);
        assert_eq!(list_append(&mut ctx, &ys, &ys), err::OK);
        assert_eq!(value_eq(&mut ctx, &xs, &xs), (err::OK, 1));
        assert_eq!(is_same(&mut ctx, &xs, &xs), (err::OK, 1));
        assert_eq!(value_eq(&mut ctx, &xs, &ys), (err::VALUE, 5));
        assert_eq!(ctx.text, "value error: comparison nested deeper than 512");
        assert_eq!(value_eq(&mut ctx, &ys, &xs), (err::VALUE, 5));
        // The service still answers after its refusal.
        assert_eq!(value_eq(&mut ctx, &xs, &plain), (err::OK, 0));
        assert_eq!(is_same(&mut ctx, &xs, &ys), (err::OK, 0));
        assert_eq!(
            ctx.pending_error,
            err::VALUE,
            "the last refusal stays recorded"
        );
        for handle in [xs.payload, plain.payload, ys.payload] {
            assert_eq!(release(&mut ctx, handle), err::OK);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    macro_rules! under_the_hook {
        ($($scenario:ident => $test:ident),* $(,)?) => {$(
            #[test]
            fn $test() {
                in_child_process_with(stringify!($test), &[(heap::COLLECT_BEFORE_ALLOC_ENV, "1")], $scenario);
            }
        )*};
    }
    macro_rules! without_the_hook {
        ($($scenario:ident => $test:ident),* $(,)?) => {$(
            #[test]
            fn $test() {
                in_child_process_with(stringify!($test), &[], $scenario);
            }
        )*};
    }
    /// The environment of a closure (AZ-0066, slice 2), under the hook.
    fn closure_environment() {
        super::closures::environment_scenario();
    }

    /// The references a closure captured (AZ-0066, slice 2), under the hook.
    fn closure_references() {
        super::closures::references_scenario();
    }

    /// AZ-0066 slice 2, repair (V72-1): the reference the environment names against the live
    /// captured object.
    fn closure_stale_probe() {
        super::closures::stale_probe();
    }

    /// AZ-0066 slice 2, repair (V72-1): a captured list read right after R39.
    fn closure_read_probe() {
        super::closures::read_before_the_next_pause();
    }

    /// VERIFY-72 probe 3: the equality of two closures.
    fn closure_equality_probe() {
        super::closures::equality_probe();
    }

    /// AZ-0149: the environment of a closure held by a module-level binding
    /// resolves through its global handle once the frame released its own.
    fn closure_global_handle() {
        super::closures::global_handle_scenario();
    }

    /// AZ-0160: a binding assigned a closure again and again keeps its one
    /// global slot, and each pause reclaims the environment of the closure
    /// before.
    fn closure_global_store() {
        super::closures::global_store_scenario();
    }

    /// The services of a class (AZ-0158) build, read, write and call.
    fn class_services() {
        super::classes::services_scenario();
    }

    /// The refusals of the services of a class (AZ-0158).
    fn class_refusals() {
        super::classes::refusals_scenario();
    }

    /// `==` on an instance is refused (AZ-0158, the decision (454)).
    fn class_equality() {
        super::classes::equality_scenario();
    }

    /// R3 prints an instance and a class (AZ-0158, the decision (453)).
    fn class_print() {
        super::classes::print_scenario();
    }

    /// A class with a base (AZ-0158).
    fn class_inheritance() {
        super::classes::inheritance_scenario();
    }

    /// An instance, a field that holds a list and the class object survive a
    /// pause (AZ-0158).
    fn class_survival() {
        super::classes::survival_scenario();
    }

    /// R51 spells an int and R18 joins it to a static string; the binding
    /// alone roots the result across a pause (AZ-0161).
    fn value_text_string() {
        super::value_text::string_scenario();
    }

    /// A `list.map` whose callback answers instances releases each handle
    /// (AZ-0158, C3 of VERIFY-80).
    fn class_map() {
        super::classes::map_scenario();
    }

    /// R44 raises a built string as the type error with the text of R3
    /// (AZ-0157).
    fn raised_string() {
        super::raised_values::string_scenario();
    }

    /// R44 raises a list as the type error with the text of R3 (AZ-0157).
    fn raised_list() {
        super::raised_values::list_scenario();
    }

    /// R44 raises a dict as the type error with the text of R3 (AZ-0157).
    fn raised_dict() {
        super::raised_values::dict_scenario();
    }

    /// R44 raises a tuple as the type error with the text of R3 (AZ-0157).
    fn raised_tuple() {
        super::raised_values::tuple_scenario();
    }

    /// R44 raises an instance as the type error with the text of R3
    /// (AZ-0157).
    fn raised_instance() {
        super::raised_values::instance_scenario();
    }

    /// R44 raises a class as the type error with the text of R3 (AZ-0157).
    fn raised_class() {
        super::raised_values::class_scenario();
    }

    /// R44 raises a closure as the type error with the text of R3 (AZ-0157).
    fn raised_closure() {
        super::raised_values::closure_scenario();
    }

    /// R52 to R55 on `"héllo"`; a slice and a repetition rooted by a global
    /// slot alone survive a pause (AZ-0164).
    fn string_services() {
        super::strings::services_scenario();
    }

    /// R60 to R62 on `"abc"`, `"héllo"` and a built string: the recording of the
    /// corpus case, the limits of the two services that build (AZ-0171).
    fn string_methods() {
        super::string_methods::methods_scenario();
    }

    /// R56: a dict answers a new list of its keys, fixed at the call (AZ-0165).
    fn dict_keys_snapshot() {
        super::dict_keys::snapshot_scenario();
    }

    /// R56 refuses a box of another kind (AZ-0165).
    fn dict_keys_refusal() {
        super::dict_keys::refusal_scenario();
    }

    /// R57 names every kind as the retired interpreter did (AZ-0165).
    fn conversion_names() {
        super::conversions::names_scenario();
    }

    /// R58 and R59 parse a string and refuse a text or a box they cannot
    /// convert (AZ-0165).
    fn conversion_parse() {
        super::conversions::parse_scenario();
    }

    without_the_hook! {
        class_services => the_class_services_build_read_write_and_call,
        class_refusals => the_class_services_refuse_with_their_codes_and_texts,
        class_equality => the_equality_service_refuses_an_instance_operand_before_any_walk,
        class_print => the_print_service_prints_an_instance_and_a_class,
        class_inheritance => a_class_with_a_base_names_it_and_inherits_its_shape,
        class_survival => an_instance_a_field_and_its_class_survive_a_collection,
        class_map => a_map_whose_callback_answers_instances_releases_each_handle,
        dict_keys_snapshot => a_dict_answers_a_new_list_of_its_keys_fixed_at_the_call,
        dict_keys_refusal => the_keys_service_refuses_a_box_of_another_kind,
        conversion_names => the_type_service_names_every_kind_as_the_retired_interpreter_did,
        conversion_parse => the_parse_services_convert_and_refuse_with_their_texts,
        closure_references => the_references_of_a_closure_survive_a_collection,
        closure_stale_probe => probe_the_environment_names_the_live_capture_without_the_hook,
        closure_read_probe => probe_a_captured_list_reads_right_after_r39_without_the_hook,
        closure_equality_probe => probe_two_closures_are_not_equal,
        closure_global_handle => the_environment_of_a_registered_closure_resolves_through_its_global_handle,
        closure_global_store => a_binding_assigned_a_closure_again_keeps_one_global_slot,
    }

    under_the_hook! {
        class_services => the_class_services_build_read_write_and_call_under_the_hook,
        class_refusals => the_class_services_refuse_with_their_codes_and_texts_under_the_hook,
        class_equality => the_equality_service_refuses_an_instance_operand_under_the_hook,
        class_print => the_print_service_prints_an_instance_and_a_class_under_the_hook,
        class_inheritance => a_class_with_a_base_names_it_and_inherits_its_shape_under_the_hook,
        class_survival => an_instance_a_field_and_its_class_survive_a_collection_under_the_hook,
        class_map => a_map_whose_callback_answers_instances_releases_each_handle_under_the_hook,
        dict_keys_snapshot => a_dict_answers_a_new_list_of_its_keys_under_the_hook,
        dict_keys_refusal => the_keys_service_refuses_a_box_of_another_kind_under_the_hook,
        conversion_names => the_type_service_names_every_kind_under_the_hook,
        conversion_parse => the_parse_services_convert_and_refuse_under_the_hook,
        closure_stale_probe => probe_the_environment_names_the_live_capture_under_the_hook,
        closure_read_probe => probe_a_captured_list_reads_right_after_r39_under_the_hook,
        a_list_in_a_global_slot_survives_a_moving_collection => a_list_in_a_global_slot_survives_a_moving_collection_under_the_hook,
        an_overwritten_global_slot_reclaims_its_old_value => an_overwritten_global_slot_reclaims_its_old_value_under_the_hook,
        a_binding_assigned_again_keeps_one_slot_and_reclaims_the_old_values => a_binding_assigned_again_keeps_one_slot_under_the_hook,
        closure_global_store => a_binding_assigned_a_closure_again_keeps_one_global_slot_under_the_hook,
        a_string_in_a_global_slot_reads_back_after_a_collection => a_string_in_a_global_slot_reads_back_under_the_hook,
        a_dict_in_a_global_slot_reads_back_after_a_collection => a_dict_in_a_global_slot_reads_back_under_the_hook,
        the_print_service_prints_a_list_and_a_dict_held_by_a_global_handle => the_print_service_prints_a_global_list_and_dict_under_the_hook,
        element_kept_by_a_storage_survives => storage_keeps_its_element_under_the_hook,
        a_list_grows_four_times_and_reads_back => a_list_grows_under_the_hook,
        the_old_storage_of_a_growth_is_reclaimed => the_old_storage_is_reclaimed_under_the_hook,
        a_list_that_contains_itself_is_reclaimed => a_self_containing_list_is_reclaimed_under_the_hook,
        a_large_storage_survives_and_keeps_its_content => a_large_storage_survives_under_the_hook,
        under_the_smallest_heap_appends_end_with_the_error_15 => appends_fail_under_the_hook_on_the_smallest_heap,
        every_unused_reference_word_of_a_storage_reads_zero => the_unused_reference_words_are_zero_under_the_hook,
        an_overwritten_reference_element_is_reclaimed => an_overwritten_reference_is_reclaimed_under_the_hook,
        a_list_of_capacity_zero_grows_from_zero_to_one => a_list_of_capacity_zero_grows_under_the_hook,
        the_list_services_build_read_and_release => the_list_services_build_read_and_release_under_the_hook,
        closure_environment => the_environment_of_a_closure_survives_the_hook,
        closure_references => the_references_of_a_closure_survive_the_hook,
        closure_global_handle => the_environment_of_a_registered_closure_resolves_through_its_global_handle_under_the_hook,
        the_list_service_refuses_before_it_allocates => the_list_service_refuses_before_it_allocates_under_the_hook,
        the_list_service_reads_and_raises_the_error_17 => the_list_service_reads_and_raises_17_under_the_hook,
        the_list_service_writes_and_raises_its_errors => the_list_service_writes_and_raises_its_errors_under_the_hook,
        the_list_service_appends_and_a_failed_growth_leaves_the_list => the_append_service_fails_under_the_hook_on_the_smallest_heap,
        the_print_service_formats_a_list_like_the_interpreter => the_print_service_formats_a_list_under_the_hook,
        a_dict_grows_twice_and_reads_back => a_dict_grows_twice_under_the_hook,
        a_dict_crosses_a_call_and_comes_back_under_the_same_handle => a_dict_crosses_a_call_under_the_hook,
        a_built_string_key_survives_a_pause_and_a_growth => a_built_string_key_survives_under_the_hook,
        a_dict_kept_by_nothing_is_reclaimed_with_its_replaced_values => a_dict_is_reclaimed_under_the_hook,
        every_unused_word_of_a_dict_storage_reads_zero => the_unused_words_of_a_dict_storage_are_zero_under_the_hook,
        the_dict_services_build_read_and_release => the_dict_services_build_read_and_release_under_the_hook,
        the_dict_service_refuses_before_it_allocates => the_dict_service_refuses_before_it_allocates_under_the_hook,
        the_dict_service_reads_and_raises_the_error_18 => the_dict_service_reads_and_raises_18_under_the_hook,
        the_keys_one_one_float_and_true_follow_the_decision_161 => the_keys_one_one_float_and_true_under_the_hook,
        the_dict_service_writes_and_raises_its_errors => the_dict_service_writes_and_raises_its_errors_under_the_hook,
        the_print_service_formats_a_dict_like_the_interpreter => the_print_service_formats_a_dict_under_the_hook,
        the_membership_service_answers => the_membership_service_answers_the_equality_of_the_language_under_the_hook,
        the_identity_service_answers => the_identity_service_names_one_object_through_two_handles_under_the_hook,
        the_dynamic_identity_of_a_handle_box_answers_as_r34 => the_dynamic_identity_of_a_handle_box_answers_as_r34_under_the_hook,
        the_dynamic_identity_of_a_built_string_answers_as_r34 => the_dynamic_identity_of_a_built_string_answers_as_r34_under_the_hook,
        the_equality_service_answers => the_equality_service_compares_lists_dicts_strings_and_numbers_under_the_hook,
        the_comparison_services_refuse => the_comparison_services_refuse_by_kind_and_for_a_dead_handle_under_the_hook,
        the_string_membership_service_answers => the_string_membership_service_finds_a_part_in_a_text_under_the_hook,
        a_self_containing_list_is_equal_to_itself_alone => a_self_containing_list_is_equal_to_itself_alone_under_the_hook,
        the_tuple_services_build_read_and_print => the_tuple_services_build_read_and_print_under_the_hook,
        the_tuple_compares_by_its_elements_inside_a_list => the_tuple_compares_by_its_elements_inside_a_list_under_the_hook,
        a_tuple_in_a_global_slot_survives_a_moving_collection => a_tuple_in_a_global_slot_survives_a_moving_collection_under_the_hook,
        a_map_whose_callback_answers_a_tuple_releases_its_handle => a_map_whose_callback_answers_a_tuple_releases_its_handle_under_the_hook,
        the_storage_of_a_tuple_is_evacuated_through_the_slot_of_its_container => the_storage_of_a_tuple_is_evacuated_through_the_slot_of_its_container_under_the_hook,
        value_text_string => a_built_interpolation_rooted_by_a_global_slot_alone_survives_a_pause_under_the_hook,
        raised_string => a_raised_managed_string_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_list => a_raised_list_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_dict => a_raised_dict_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_tuple => a_raised_tuple_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_instance => a_raised_instance_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_class => a_raised_class_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        raised_closure => a_raised_closure_is_the_type_error_with_the_text_of_the_print_under_the_hook,
        string_services => the_string_services_answer_and_a_slice_and_a_repetition_survive_a_pause_under_the_hook,
        string_methods => the_methods_of_a_string_answer_under_the_hook,
    }
    without_the_hook! {
        a_list_in_a_global_slot_survives_a_moving_collection => a_list_in_a_global_slot_survives_a_moving_collection_without_the_hook,
        an_overwritten_global_slot_reclaims_its_old_value => an_overwritten_global_slot_reclaims_its_old_value_without_the_hook,
        a_binding_assigned_again_keeps_one_slot_and_reclaims_the_old_values => a_binding_assigned_again_keeps_one_slot_without_the_hook,
        a_released_global_slot_reclaims_its_value => a_released_global_slot_reclaims_its_value_without_the_hook,
        a_global_handle_and_a_thread_handle_never_alias => a_global_handle_and_a_thread_handle_never_alias_without_the_hook,
        a_string_in_a_global_slot_reads_back_after_a_collection => a_string_in_a_global_slot_reads_back_without_the_hook,
        a_dict_in_a_global_slot_reads_back_after_a_collection => a_dict_in_a_global_slot_reads_back_without_the_hook,
        the_print_service_prints_a_list_and_a_dict_held_by_a_global_handle => the_print_service_prints_a_global_list_and_dict_without_the_hook,
        element_kept_by_a_storage_survives => storage_keeps_its_element,
        a_list_grows_four_times_and_reads_back => a_list_grows,
        the_old_storage_of_a_growth_is_reclaimed => the_old_storage_is_reclaimed,
        a_list_that_contains_itself_is_reclaimed => a_self_containing_list_is_reclaimed,
        a_large_storage_survives_and_keeps_its_content => a_large_storage_survives,
        under_the_smallest_heap_appends_end_with_the_error_15 => appends_fail_on_the_smallest_heap,
        every_unused_reference_word_of_a_storage_reads_zero => the_unused_reference_words_are_zero,
        an_overwritten_reference_element_is_reclaimed => an_overwritten_reference_is_reclaimed,
        a_list_of_capacity_zero_grows_from_zero_to_one => a_list_of_capacity_zero_grows,
        the_list_services_build_read_and_release => the_list_services_build_read_and_release_without_the_hook,
        the_list_service_refuses_before_it_allocates => the_list_service_refuses_before_it_allocates_without_the_hook,
        a_list_too_large_for_the_heap_is_the_error_15 => a_list_too_large_for_the_heap_is_the_error_15_without_the_hook,
        the_list_service_reads_and_raises_the_error_17 => the_list_service_reads_and_raises_17_without_the_hook,
        the_list_service_writes_and_raises_its_errors => the_list_service_writes_and_raises_its_errors_without_the_hook,
        the_list_service_appends_and_a_failed_growth_leaves_the_list => the_append_service_leaves_the_list_without_the_hook,
        the_list_service_raises_the_error_13_at_the_limit => the_list_service_raises_the_error_13_without_the_hook,
        the_print_service_formats_a_list_like_the_interpreter => the_print_service_formats_a_list_without_the_hook,
        a_dict_grows_twice_and_reads_back => a_dict_grows_twice,
        a_dict_crosses_a_call_and_comes_back_under_the_same_handle => a_dict_crosses_a_call,
        a_built_string_key_survives_a_pause_and_a_growth => a_built_string_key_survives_a_pause_and_a_growth_without_the_hook,
        a_dict_kept_by_nothing_is_reclaimed_with_its_replaced_values => a_dict_kept_by_nothing_is_reclaimed,
        every_unused_word_of_a_dict_storage_reads_zero => the_unused_words_of_a_dict_storage_are_zero,
        the_dict_services_build_read_and_release => the_dict_services_build_read_and_release_without_the_hook,
        the_dict_service_refuses_before_it_allocates => the_dict_service_refuses_before_it_allocates_without_the_hook,
        the_dict_service_reads_and_raises_the_error_18 => the_dict_service_reads_and_raises_18_without_the_hook,
        the_keys_one_one_float_and_true_follow_the_decision_161 => the_keys_one_one_float_and_true_without_the_hook,
        the_dict_service_writes_and_raises_its_errors => the_dict_service_writes_and_raises_its_errors_without_the_hook,
        the_dict_service_raises_the_error_13_at_the_limit => the_dict_service_raises_the_error_13_without_the_hook,
        the_print_service_formats_a_dict_like_the_interpreter => the_print_service_formats_a_dict_without_the_hook,
        the_membership_service_answers => the_membership_service_answers_the_equality_of_the_language_without_the_hook,
        the_identity_service_answers => the_identity_service_names_one_object_through_two_handles_without_the_hook,
        the_dynamic_identity_of_a_handle_box_answers_as_r34 => the_dynamic_identity_of_a_handle_box_answers_as_r34_without_the_hook,
        the_dynamic_identity_of_a_built_string_answers_as_r34 => the_dynamic_identity_of_a_built_string_answers_as_r34_without_the_hook,
        the_equality_service_answers => the_equality_service_compares_lists_dicts_strings_and_numbers_without_the_hook,
        the_comparison_services_refuse => the_comparison_services_refuse_by_kind_and_for_a_dead_handle_without_the_hook,
        the_string_membership_service_answers => the_string_membership_service_finds_a_part_in_a_text_without_the_hook,
        a_self_containing_list_is_equal_to_itself_alone => a_self_containing_list_is_equal_to_itself_alone_without_the_hook,
        the_tuple_services_build_read_and_print => the_tuple_services_build_read_and_print_without_the_hook,
        the_tuple_compares_by_its_elements_inside_a_list => the_tuple_compares_by_its_elements_inside_a_list_without_the_hook,
        a_tuple_in_a_global_slot_survives_a_moving_collection => a_tuple_in_a_global_slot_survives_a_moving_collection_without_the_hook,
        a_map_whose_callback_answers_a_tuple_releases_its_handle => a_map_whose_callback_answers_a_tuple_releases_its_handle_without_the_hook,
        value_text_string => a_built_interpolation_rooted_by_a_global_slot_alone_survives_a_pause_without_the_hook,
        raised_string => a_raised_managed_string_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_list => a_raised_list_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_dict => a_raised_dict_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_tuple => a_raised_tuple_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_instance => a_raised_instance_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_class => a_raised_class_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        raised_closure => a_raised_closure_is_the_type_error_with_the_text_of_the_print_without_the_hook,
        string_services => the_string_services_answer_and_a_slice_and_a_repetition_survive_a_pause_without_the_hook,
        string_methods => the_methods_of_a_string_answer_without_the_hook,
    }
}

/// On a target without MMTk the heap fails closed: no entry reaches a
/// collector, and each stores the error of an unsupported target.
#[cfg(not(all(unix, feature = "managed-heap")))]
#[test]
fn heap_fails_closed_on_an_unsupported_target() {
    use super::{HEAP_SUPPORTED, ManagedList, ManagedString};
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
    assert_eq!(
        ctx.text,
        "unsupported on this target: the managed heap has no collector here"
    );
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
        super::new_list(&mut ctx, 4),
        Err(HeapError::UnsupportedTarget)
    ));
    assert_eq!(
        super::load_slot(ManagedRef::from_bits(8)),
        Err(HeapError::UnsupportedTarget)
    );
    let list = Rooted::<ManagedList>::register(&mut ctx, ManagedRef::from_bits(8));
    for refusal in [
        super::list_len(&mut ctx, &list).map(|_| ()),
        super::list_get(&mut ctx, &list, 0).map(|_| ()),
        super::list_set(&mut ctx, &list, 0, super::Element::immediate(0, 0)),
        super::list_append(&mut ctx, &list, super::Element::immediate(0, 0)).map(|_| ()),
    ] {
        assert_eq!(refusal, Err(HeapError::UnsupportedTarget));
    }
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
    assert_eq!(
        ctx.text,
        "unsupported on this target: the managed heap has no collector here"
    );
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

    // The services of a list (AZ-0099, slice 4b) raise the error 14 there
    // and write nothing: R23 on an empty element array, R24 to R27 on a box
    // of kind `AZVK_LIST`; the entries they reach refuse the same way. R3
    // cannot read a list, and R16 needs no heap: it answers as on any target.
    let list = crate::AzroValue {
        meta: u64::from(crate::kind::LIST),
        payload: 8,
    };
    let int = crate::AzroValue {
        meta: u64::from(crate::kind::INT),
        payload: 1,
    };
    let mut out = crate::AzroValue {
        meta: 7,
        payload: 9,
    };
    let mut length = 5u64;
    // Each entry refuses with the error of the target, whatever its Ok type:
    // the two that return a value are asserted apart from the others.
    assert!(matches!(
        super::list_of_handle(&mut ctx, 8),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::element_of_box(&mut ctx, &int),
        Err(HeapError::UnsupportedTarget)
    ));
    assert!(matches!(
        super::box_of_element(&mut ctx, super::Element::immediate(1, 1)),
        Err(HeapError::UnsupportedTarget)
    ));
    assert_eq!(
        super::with_list_reference(&mut ctx, ManagedRef::from_bits(8), |_, _| ()),
        Err(HeapError::UnsupportedTarget)
    );
    assert_eq!(
        super::with_string_reference(&mut ctx, ManagedRef::from_bits(8), |_| ()),
        Err(HeapError::UnsupportedTarget)
    );
    // SAFETY: `ctx` is live and owned by this test; the boxes are local and
    // `out` and `length` are its own slots.
    unsafe {
        assert_eq!(
            crate::azro_list_new(&mut ctx, 0, std::ptr::null(), &mut out),
            err::UNSUPPORTED
        );
        assert_eq!((out.meta, out.payload), (7, 9), "written only on AZ_OK");
        assert_eq!(
            crate::azro_list_len(&mut ctx, &list, &mut length),
            err::UNSUPPORTED
        );
        assert_eq!(length, 5, "written only on AZ_OK");
        assert_eq!(
            crate::azro_list_get(&mut ctx, &list, 0, &mut out),
            err::UNSUPPORTED
        );
        assert_eq!((out.meta, out.payload), (7, 9));
        assert_eq!(
            crate::azro_list_set(&mut ctx, &list, 0, &int),
            err::UNSUPPORTED
        );
        assert_eq!(
            crate::azro_list_append(&mut ctx, &list, &int),
            err::UNSUPPORTED
        );
        assert_eq!(ctx.pending_error, err::UNSUPPORTED);
        assert_eq!(crate::azro_io_print_value(&mut ctx, &list), err::INTERNAL);
        assert_eq!(
            crate::azro_err_type_check(&mut ctx, &int, 1 << crate::kind::INT),
            err::OK
        );
        assert_eq!(
            crate::azro_err_type_check(&mut ctx, &list, 1 << crate::kind::INT),
            err::TYPE
        );
        assert_eq!(ctx.text, "type error: expected int, got list");
    }
}

/// The services of a function value (AZ-0066, slice 1), from the entries of
/// the ABI on a bound thread: the heap starts once per process.
#[cfg(all(unix, feature = "managed-heap"))]
mod function_values {

    use std::ffi::c_void;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Mutex, OnceLock};

    use crate::heap;
    use crate::{
        AzroEntry, AzroFnDesc, AzroKwarg, AzroParam, AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH,
        azro_dy_call, azro_list_get, azro_list_len, azro_list_map, azro_list_new,
        azro_rt_release_handle, kind,
    };

    const HEAP_BYTES: usize = 8 * 1024 * 1024;

    /// The heap starts once for the process (one heap per process).
    fn heap_started() -> bool {
        static STARTED: OnceLock<bool> = OnceLock::new();
        *STARTED.get_or_init(|| heap::initialize(HEAP_BYTES).is_ok())
    }

    fn thread() -> Box<AzroThread> {
        assert!(heap_started(), "the heap starts");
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

    /// A thread bound to the heap and the list `[1, 2, 3]` as a box.
    fn setup() -> (Box<AzroThread>, AzroValue) {
        let mut ctx = thread();
        let elements = [int_box(1), int_box(2), int_box(3)];
        let mut list = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned here; `elements` is live for the call.
        let status = unsafe {
            azro_list_new(
                &mut *ctx,
                elements.len() as u64,
                elements.as_ptr(),
                &mut list,
            )
        };
        assert_eq!(status, 0);
        (ctx, list)
    }

    /// The entry of a function of the test that doubles its argument.
    unsafe extern "C" fn double(
        _ctx: *mut AzroThread,
        _argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        // SAFETY: R13 hands one positional argument to an entry of one parameter.
        let argument = unsafe { *argv };
        int_box(argument.payload as i64 * 2)
    }

    /// The arguments the entry `record` received, in order.
    static RECEIVED: Mutex<Vec<i64>> = Mutex::new(Vec::new());

    unsafe extern "C" fn record(
        _ctx: *mut AzroThread,
        _argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        // SAFETY: R13 hands one positional argument to an entry of one parameter.
        let argument = unsafe { *argv };
        RECEIVED
            .lock()
            .expect("the record is free")
            .push(argument.payload as i64);
        int_box(0)
    }

    /// The calls the entry `fail_second` received.
    static CALLS: AtomicU64 = AtomicU64::new(0);

    unsafe extern "C" fn fail_second(
        ctx: *mut AzroThread,
        _argc: u64,
        _argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        let calls = CALLS.fetch_add(1, Ordering::SeqCst) + 1;
        if calls == 2 {
            // SAFETY: `ctx` is a live thread state handed by R13.
            unsafe { (*ctx).pending_error = 1 };
        }
        int_box(calls as i64)
    }

    /// The descriptor of `entry`, a function of one parameter `x`.
    fn descriptor(entry: AzroEntry) -> &'static AzroFnDesc {
        let param: &'static AzroParam = Box::leak(Box::new(AzroParam {
            name: b"x".as_ptr(),
            name_len: 1,
            has_default: 0,
            reserved: [0; 7],
        }));
        // A leaked descriptor: its address stays valid for the whole process.
        Box::leak(Box::new(AzroFnDesc {
            name: b"double".as_ptr(),
            name_len: 6,
            param_count: 1,
            params: param as *const AzroParam,
            entry: Some(entry),
            env: std::ptr::null_mut::<c_void>(),
        }))
    }

    fn function_box(descriptor: &AzroFnDesc) -> AzroValue {
        AzroValue {
            meta: u64::from(kind::FUNCTION),
            payload: descriptor as *const AzroFnDesc as u64,
        }
    }

    fn map(
        ctx: &mut AzroThread,
        list: &AzroValue,
        callback: &AzroValue,
        filter: u8,
    ) -> (i32, Option<AzroValue>) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the test; the boxes are live.
        let status = unsafe { azro_list_map(ctx, list, callback, filter, &mut out) };
        (status, (status == 0).then_some(out))
    }

    fn elements(ctx: &mut AzroThread, list: &AzroValue) -> Vec<i64> {
        let mut len = 0;
        // SAFETY: `ctx` is live and owned by the test; `list` is live.
        assert_eq!(unsafe { azro_list_len(ctx, list, &mut len) }, 0);
        (0..len)
            .map(|index| {
                let mut out = AzroValue {
                    meta: 0,
                    payload: 0,
                };
                // SAFETY: the index is below the length just read.
                assert_eq!(
                    unsafe { azro_list_get(ctx, list, index as i64, &mut out) },
                    0
                );
                out.payload as i64
            })
            .collect()
    }

    #[test]
    fn the_callback_runs_once_per_element_through_r13() {
        let (mut ctx, list) = setup();
        let callback = function_box(descriptor(double));
        let (status, built) = map(&mut ctx, &list, &callback, 0);
        assert_eq!(status, 0);
        assert_eq!(elements(&mut ctx, &built.expect("a list")), vec![2, 4, 6]);
        assert_eq!(ctx.pending_error, 0);
        // The call depth is restored after every call.
        assert_eq!(ctx.call_depth, 0);
    }

    /// The callback sees the elements from left to right; a filter keeps the
    /// elements whose callback answers a truthy value.
    #[test]
    fn the_filter_keeps_the_truthy_answers_in_order() {
        let (mut ctx, list) = setup();
        let callback = function_box(descriptor(record));
        let (status, built) = map(&mut ctx, &list, &callback, 1);
        assert_eq!(status, 0);
        // `record` answers 0, which is not truthy: nothing is kept, and the
        // callback saw the elements from left to right.
        assert!(elements(&mut ctx, &built.expect("a list")).is_empty());
        assert_eq!(
            RECEIVED.lock().expect("the record is free").as_slice(),
            &[1, 2, 3]
        );
    }

    /// A callback that is no function is the error 11 before any element is
    /// read; a wrong number of arguments is the error 12; the depth is restored
    /// after a failed call too.
    #[test]
    fn a_value_that_is_not_a_function_and_a_wrong_arity_are_refused() {
        let (mut ctx, list) = setup();
        let (status, built) = map(&mut ctx, &list, &int_box(5), 0);
        assert_eq!(status, 11);
        assert!(built.is_none());
        assert_eq!(ctx.pending_error, 11);
        // SAFETY: the descriptor is static; the call passes two arguments to an
        // entry of one parameter.
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        let args = [int_box(1), int_box(2)];
        let status = unsafe {
            azro_dy_call(
                &mut *ctx,
                &function_box(descriptor(double)),
                2,
                args.as_ptr(),
                0,
                std::ptr::null(),
                &mut out,
            )
        };
        assert_eq!(status, 12);
        assert_eq!(ctx.pending_error, 12);
        assert_eq!(out.meta, 7, "nothing is written to out on a failure");
        assert_eq!(ctx.call_depth, 0);
    }

    /// An error of the callback ends the call with its code: the list is not
    /// built and the calls that ran kept their effects.
    #[test]
    fn an_error_of_the_callback_ends_the_map() {
        let (mut ctx, list) = setup();
        let (status, built) = map(&mut ctx, &list, &function_box(descriptor(fail_second)), 0);
        assert_eq!(status, 1);
        assert!(built.is_none());
        assert_eq!(ctx.pending_error, 1);
        assert_eq!(ctx.call_depth, 0);
        assert_eq!(CALLS.load(Ordering::SeqCst), 2);
    }

    /// The entry of a function of the test that answers its argument.
    unsafe extern "C" fn same(
        _ctx: *mut AzroThread,
        _argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        // SAFETY: R13 hands one positional argument to an entry of one parameter.
        unsafe { *argv }
    }

    /// The entry of a function of the test that answers 1.
    unsafe extern "C" fn one(
        _ctx: *mut AzroThread,
        _argc: u64,
        _argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        int_box(1)
    }

    /// The list `[[1], [2], [3]]` built through R23.
    fn nested(ctx: &mut AzroThread) -> AzroValue {
        let mut elements = [AzroValue {
            meta: 0,
            payload: 0,
        }; 3];
        for (index, slot) in elements.iter_mut().enumerate() {
            let inner = [int_box(1), int_box(2), int_box(3)][index];
            // SAFETY: `ctx` is live and owned here; `inner` is live for the call.
            let status = unsafe {
                azro_list_new(
                    &mut *ctx,
                    1,
                    &inner as *const AzroValue,
                    slot as *mut AzroValue,
                )
            };
            assert_eq!(status, 0);
        }
        let mut list = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned here; `elements` is live for the call.
        let status = unsafe {
            azro_list_new(
                &mut *ctx,
                elements.len() as u64,
                elements.as_ptr(),
                &mut list,
            )
        };
        assert_eq!(status, 0);
        list
    }

    /// The kinds of the elements of `list`.
    fn kinds(ctx: &mut AzroThread, list: &AzroValue) -> Vec<u8> {
        let mut len = 0u64;
        assert_eq!(unsafe { azro_list_len(ctx, list, &mut len) }, 0);
        (0..len)
            .map(|index| {
                let mut element = AzroValue {
                    meta: 0,
                    payload: 0,
                };
                assert_eq!(
                    unsafe { azro_list_get(ctx, list, index as i64, &mut element) },
                    0
                );
                element.meta as u8
            })
            .collect()
    }

    /// F1 of VERIFY-69: a filter that keeps a list element stores the element
    /// itself, so its root lives until the new list holds it; the read that
    /// failed with the error 7 succeeds now.
    #[test]
    fn a_filter_that_keeps_its_list_elements_stores_them() {
        let mut ctx = thread();
        let list = nested(&mut ctx);
        let callback = function_box(descriptor(one));
        let (status, built) = map(&mut ctx, &list, &callback, 1);
        assert_eq!(status, 0, "the pending error is {}", ctx.pending_error);
        let built = built.expect("a list is built");
        assert_eq!(kinds(&mut ctx, &built), vec![kind::LIST; 3]);
        assert_eq!(ctx.pending_error, 0);
    }

    /// F1 of VERIFY-69 through `map`: an entry that answers its argument
    /// stores the element itself.
    #[test]
    fn a_map_whose_entry_answers_its_argument_stores_the_elements() {
        let mut ctx = thread();
        let list = nested(&mut ctx);
        let callback = function_box(descriptor(same));
        let (status, built) = map(&mut ctx, &list, &callback, 0);
        assert_eq!(status, 0, "the pending error is {}", ctx.pending_error);
        let built = built.expect("a list is built");
        assert_eq!(kinds(&mut ctx, &built), vec![kind::LIST; 3]);
        assert_eq!(ctx.pending_error, 0);
    }

    /// F2 of VERIFY-69: the limit of the call-depth bracket comes before the
    /// argument checks (ABI 6.3): a call at the limit fails with the code 5
    /// even when its arguments are wrong, and `call_depth` is unchanged.
    #[test]
    fn the_limit_of_the_depth_comes_before_the_argument_checks() {
        let mut ctx = thread();
        ctx.call_depth = ctx.max_call_depth;
        let callback = function_box(descriptor(double));
        let argument = int_box(3);
        let out_of_place = int_box(4);
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned here; the arguments are live for the call.
        let status = unsafe {
            crate::azro_dy_call(
                &mut *ctx,
                &callback,
                2,
                [argument, out_of_place].as_ptr(),
                0,
                std::ptr::null(),
                &mut out,
            )
        };
        assert_eq!(status, 5);
        assert_eq!(ctx.pending_error, 5);
        assert_eq!(
            ctx.call_depth, ctx.max_call_depth,
            "the refused call does not count"
        );
    }

    /// The global handle of the list the entry `binding` answers: the box of
    /// a module-level binding, which the test roots before the map.
    static BINDING: AtomicU64 = AtomicU64::new(0);

    /// The entry of a function of the test that answers the box of a
    /// module-level binding whatever its argument: the way `fn same(x)` with
    /// `return xs` answers the list of the binding `xs`, the global handle
    /// of its slot in the payload.
    unsafe extern "C" fn binding(
        _ctx: *mut AzroThread,
        _argc: u64,
        _argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        AzroValue {
            meta: u64::from(kind::LIST),
            payload: BINDING.load(Ordering::SeqCst),
        }
    }

    /// AZ-0149 (F-3 of the review of BACKEND-77): a callback that answers a
    /// box carrying a global handle, the value of a module-level binding.
    /// That handle belongs to the binding, which a frame releases never
    /// (R19 refuses it and records the error 7 on the thread): the map
    /// stores the result through the reference of the global slot and leaves
    /// the handle to the binding, which releases it exactly once. Before the
    /// guard, the map succeeded and the thread carried the error 7.
    #[test]
    fn a_map_whose_callback_answers_a_module_level_binding_keeps_its_global_handle() {
        let (mut ctx, list) = setup();
        let global_slots = heap::global_live_slots();
        let elements = [int_box(1), int_box(2)];
        let mut bound = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned here; `elements` is live for the call.
        let status = unsafe {
            azro_list_new(
                &mut *ctx,
                elements.len() as u64,
                elements.as_ptr(),
                &mut bound,
            )
        };
        assert_eq!(status, 0);
        // The module body stored the list into a binding: the global slot
        // roots it alone, the frame that built it having ended.
        let global = heap::global_register(&mut ctx, bound.payload).expect("the global slot");
        assert!(heap::GlobalHandle::is_global(global));
        assert_eq!(heap::release(&mut ctx, bound.payload), Ok(()));
        // The slot of the list `[1, 2, 3]` of `setup` alone remains.
        assert_eq!(ctx.roots().live_slots(), 1);
        BINDING.store(global, Ordering::SeqCst);
        let callback = function_box(descriptor(binding));
        let (status, built) = map(&mut ctx, &list, &callback, 0);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(ctx.pending_error, 0, "{}", ctx.text);
        let built = built.expect("a list is built");
        // Each result is the bound list itself, read back intact through the
        // handle of the read; the handle of each read ends with the read.
        let mut kinds = Vec::new();
        for index in 0..3 {
            let mut element = AzroValue {
                meta: 0,
                payload: 0,
            };
            // SAFETY: `ctx` is live and owned by the test; the index is below
            // the length of the list.
            let status = unsafe { azro_list_get(&mut *ctx, &built, index, &mut element) };
            assert_eq!(status, 0, "{}", ctx.text);
            kinds.push(element.kind());
            let mut len = 0;
            // SAFETY: `ctx` is live and owned by the test; `element` is live.
            assert_eq!(unsafe { azro_list_len(&mut *ctx, &element, &mut len) }, 0);
            assert_eq!(len, 2);
            // SAFETY: `ctx` is live and owned by the test; the handle is the
            // one the read registered.
            assert_eq!(
                unsafe { azro_rt_release_handle(&mut *ctx, element.payload) },
                0
            );
        }
        assert_eq!(kinds, vec![kind::LIST; 3]);
        assert_eq!(ctx.pending_error, 0, "{}", ctx.text);
        // The binding is the one root of its value: the map released the
        // handle of the new list alone, and the binding ends its own. The
        // slot of the list of `setup` remains, as before the map.
        assert_eq!(heap::global_live_slots(), global_slots + 1);
        assert_eq!(heap::release(&mut ctx, built.payload), Ok(()));
        assert_eq!(heap::global_release(&mut ctx, global), Ok(()));
        assert_eq!(heap::global_live_slots(), global_slots);
        assert_eq!(ctx.roots().live_slots(), 1);
    }

    /// The entry of a function of the test that answers a new list holding
    /// its argument: a managed value a filter reads as truthy.
    unsafe extern "C" fn wrapped(
        ctx: *mut AzroThread,
        _argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        // SAFETY: R13 hands one positional argument to an entry of one parameter.
        let argument = unsafe { *argv };
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is a live thread state handed by R13; `argument` is
        // live for the call.
        assert_eq!(
            unsafe { azro_list_new(&mut *ctx, 1, &argument, &mut out) },
            0
        );
        out
    }

    /// The entry of a function of the test that answers a new empty list: a
    /// managed value a filter reads as falsy.
    unsafe extern "C" fn empty(
        ctx: *mut AzroThread,
        _argc: u64,
        _argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is a live thread state handed by R13; a null pointer
        // with no element is the empty slice for R23.
        assert_eq!(
            unsafe { azro_list_new(&mut *ctx, 0, std::ptr::null(), &mut out) },
            0
        );
        out
    }

    /// A filter reads the result of each call and keeps nothing of it: the
    /// handle a result carries ends with its test, kept or dropped, as the
    /// handle of a result of a map ends with its store. Before, a filter
    /// whose callback answered a managed value left one root slot per call,
    /// and each object it named stayed reachable until the thread ended.
    #[test]
    fn a_filter_releases_the_handle_of_each_result_it_reads() {
        for (entry, kept) in [(wrapped as AzroEntry, 3), (empty as AzroEntry, 0)] {
            let (mut ctx, list) = setup();
            let before = ctx.roots().live_slots();
            let callback = function_box(descriptor(entry));
            let (status, built) = map(&mut ctx, &list, &callback, 1);
            assert_eq!(status, 0, "{}", ctx.text);
            assert_eq!(ctx.pending_error, 0, "{}", ctx.text);
            let built = built.expect("a list is built");
            // The slot of the new list alone joins the slots of the thread.
            assert_eq!(ctx.roots().live_slots(), before + 1);
            let mut len = 0;
            // SAFETY: `ctx` is live and owned by the test; `built` is live.
            assert_eq!(unsafe { azro_list_len(&mut *ctx, &built, &mut len) }, 0);
            assert_eq!(len, kept);
            assert_eq!(heap::release(&mut ctx, built.payload), Ok(()));
            assert_eq!(ctx.roots().live_slots(), before);
            // One bound state per thread (AZ-0197): the state of each round
            // is unbound, so the state of the next one binds; dropped
            // unbound, it would hold a pause for every other test.
            heap::unbind(&mut ctx);
        }
    }
}

/// The environment of a closure (AZ-0066, slice 2): R39 creates it and roots
/// it, R40 reads a captured value, R13 hands it to the entry of the lifted
/// function as the first argument, a captured reference survives a
/// collection through the environment, and a closure stored in a list keeps
/// its environment after the handle of the creating frame is released.
#[cfg(all(unix, feature = "managed-heap"))]
mod closures {

    use std::ffi::c_void;
    use std::sync::OnceLock;

    use crate::err;
    use crate::heap;
    use crate::{
        AzroEntry, AzroFnDesc, AzroKwarg, AzroParam, AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH,
        azro_closure_get, azro_closure_new, azro_dy_call, azro_is_same, azro_list_get,
        azro_list_has, azro_list_len, azro_list_new, azro_rt_release_handle, azro_value_eq, kind,
    };

    const HEAP_BYTES: usize = 8 * 1024 * 1024;

    fn heap_started() -> bool {
        static STARTED: OnceLock<bool> = OnceLock::new();
        *STARTED.get_or_init(|| heap::initialize(HEAP_BYTES).is_ok())
    }

    fn thread() -> Box<AzroThread> {
        assert!(heap_started(), "the heap starts");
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

    /// The entry of the lifted lambda `x => x + n`: its first argument is
    /// the environment, read through R40; its second is `x`.
    unsafe extern "C" fn add_captured(
        ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(argc, 2, "R13 prefixes the environment to the arguments");
        // SAFETY: R13 hands two positional arguments to an entry of one
        // parameter beyond its environment.
        let (environment, argument) = unsafe { (*argv, *argv.add(1)) };
        assert_ne!(
            environment.meta & kind::FUNCTION_CLOSURE,
            0,
            "the environment is the closure box"
        );
        let mut captured = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is a live thread state handed by R13.
        assert_eq!(
            unsafe { azro_closure_get(ctx, &environment, 0, &mut captured) },
            0
        );
        // The reading frame releases the handle of a value that carries one
        // (the rule of the handle): a list, a dict or a managed string.
        if matches!(captured.kind(), kind::LIST | kind::DICT | kind::STR) {
            // SAFETY: `ctx` is a live thread state handed by R13.
            unsafe { azro_rt_release_handle(ctx, captured.payload) };
        }
        int_box(captured.payload as i64 + argument.payload as i64)
    }

    /// The descriptor of the lambda: one parameter `x`, as R13 checks the
    /// arity against the parameters of the lambda alone.
    fn descriptor(entry: AzroEntry) -> &'static AzroFnDesc {
        let param: &'static AzroParam = Box::leak(Box::new(AzroParam {
            name: b"x".as_ptr(),
            name_len: 1,
            has_default: 0,
            reserved: [0; 7],
        }));
        Box::leak(Box::new(AzroFnDesc {
            name: b"<lambda 2:12>".as_ptr(),
            name_len: 12,
            param_count: 1,
            params: param as *const AzroParam,
            entry: Some(entry),
            env: std::ptr::null_mut::<c_void>(),
        }))
    }

    fn closure(ctx: &mut AzroThread, values: &[AzroValue]) -> AzroValue {
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the test; `values` is live for
        // the call.
        let status = unsafe {
            azro_closure_new(
                ctx,
                descriptor(add_captured),
                values.len() as u64,
                values.as_ptr(),
                &mut out,
            )
        };
        assert_eq!(status, 0, "{}", ctx.text);
        out
    }

    fn call(ctx: &mut AzroThread, callee: &AzroValue, args: &[AzroValue]) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the test; the boxes are live.
        let status = unsafe {
            azro_dy_call(
                ctx,
                callee,
                args.len() as u64,
                args.as_ptr(),
                0,
                std::ptr::null(),
                &mut out,
            )
        };
        (status, out)
    }

    fn captured(ctx: &mut AzroThread, closure: &AzroValue, index: u64) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the test; the box is live.
        let status = unsafe { azro_closure_get(ctx, closure, index, &mut out) };
        (status, out)
    }

    fn list(ctx: &mut AzroThread, values: &[AzroValue]) -> AzroValue {
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the test; `values` is live.
        let status = unsafe { azro_list_new(ctx, values.len() as u64, values.as_ptr(), &mut out) };
        assert_eq!(status, 0);
        out
    }

    /// The environment holds the captured values in order; R13 hands it to
    /// the entry; a read beyond the count is the error 7; the handle of the
    /// creating frame is released once and roots nothing more.
    pub(super) fn environment_scenario() {
        let mut ctx = thread();
        let values = [int_box(7), int_box(5)];
        let closure = closure(&mut ctx, &values);
        assert_eq!(closure.kind(), kind::FUNCTION);
        assert_ne!(closure.meta & kind::FUNCTION_CLOSURE, 0);
        let (status, result) = call(&mut ctx, &closure, &[int_box(4)]);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(result.payload, 11);
        assert_eq!(ctx.call_depth, 0);
        let (status, first) = captured(&mut ctx, &closure, 0);
        assert_eq!(status, 0);
        assert_eq!(first.payload, 7);
        let (status, second) = captured(&mut ctx, &closure, 1);
        assert_eq!(status, 0);
        assert_eq!(second.payload, 5);
        let (status, _) = captured(&mut ctx, &closure, 2);
        assert_eq!(status, err::INTERNAL);
        assert_eq!(ctx.pending_error, err::INTERNAL);
        // The arity counts the parameters of the lambda alone.
        let (status, _) = call(&mut ctx, &closure, &[int_box(1), int_box(2)]);
        assert_eq!(status, err::WRONG_ARG_COUNT);
        // SAFETY: `ctx` is live and owned by the test; the handle is the one
        // R39 registered.
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, closure.payload) },
            0
        );
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// A captured list is kept by the environment after the handle of the
    /// frame that built it is released and a collection ran: the read gives
    /// it back with a new handle. A closure stored in a list keeps its
    /// environment the same way.
    pub(super) fn references_scenario() {
        let mut ctx = thread();
        let captured_list = list(&mut ctx, &[int_box(1), int_box(2)]);
        let closure = closure(&mut ctx, &[captured_list]);
        // The frame lets its own handles go: the environment and the list
        // keep the objects by their references.
        // SAFETY: `ctx` is live and owned by the test.
        unsafe {
            azro_rt_release_handle(&mut *ctx, captured_list.payload);
        }
        let holder = list(&mut ctx, &[closure]);
        // SAFETY: `ctx` is live and owned by the test.
        unsafe {
            azro_rt_release_handle(&mut *ctx, closure.payload);
        }
        heap::collect(&mut ctx).expect("the collection runs");
        let mut stored = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: the index is below the length of the list.
        unsafe {
            assert_eq!(
                azro_list_get(&mut *ctx, &holder, 0, &mut stored),
                0,
                "{}",
                ctx.text
            );
        }
        assert_ne!(stored.meta & kind::FUNCTION_CLOSURE, 0);
        assert_ne!(stored.payload, closure.payload, "a new handle for the read");
        let (status, read) = captured(&mut ctx, &stored, 0);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(read.kind(), kind::LIST);
        let mut len = 0;
        // SAFETY: `ctx` is live and owned by the test.
        unsafe {
            assert_eq!(azro_list_len(&mut *ctx, &read, &mut len), 0);
        }
        assert_eq!(len, 2);
        let (status, _) = call(&mut ctx, &stored, &[int_box(1)]);
        // The captured value is a list, not an int: the entry adds its
        // payload (a handle) to the argument, which is not an error of R13.
        assert_eq!(status, 0, "{}", ctx.text);
        for handle in [holder.payload, stored.payload, read.payload] {
            // SAFETY: `ctx` is live and owned by the test.
            unsafe {
                assert_eq!(azro_rt_release_handle(&mut *ctx, handle), 0);
            }
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// AZ-0066 slice 2, repair (V72-1): a captured list read through R40
    /// right after R39, before any other pause, under the hook. The read
    /// must give the list the lambda captured (two elements).
    pub(super) fn read_before_the_next_pause() {
        let mut ctx = thread();
        let captured_list = list(&mut ctx, &[int_box(1), int_box(2)]);
        let closure = closure(&mut ctx, &[captured_list]);
        let (status, read) = captured(&mut ctx, &closure, 0);
        assert_eq!(status, 0, "{}", ctx.text);
        let mut len = 0;
        let len_status = unsafe { azro_list_len(&mut *ctx, &read, &mut len) };
        for handle in [captured_list.payload, closure.payload, read.payload] {
            unsafe {
                let _ = azro_rt_release_handle(&mut *ctx, handle);
            }
        }
        assert_eq!(len_status, 0, "{}", "the captured list is read as a list");
        assert_eq!(len, 2, "the captured list keeps its two elements");
    }

    /// AZ-0066 slice 2, repair (V72-3): two closures with different
    /// environments are not equal under `==` (R35) and `f in [g]` (R33).
    pub(super) fn equality_probe() {
        let mut ctx = thread();
        let f = closure(&mut ctx, &[int_box(1)]);
        let g = closure(&mut ctx, &[int_box(2)]);
        let mut eq = 9u8;
        let _status = unsafe { azro_value_eq(&mut *ctx, &f, &g, &mut eq) };
        let mut same = 9u8;
        let _status = unsafe { azro_is_same(&mut *ctx, &f, &g, &mut same) };
        let holder = list(&mut ctx, &[g]);
        let mut has = 9u8;
        let status = unsafe { azro_list_has(&mut *ctx, &holder, &f, &mut has) };
        for handle in [f.payload, g.payload, holder.payload] {
            unsafe {
                let _ = azro_rt_release_handle(&mut *ctx, handle);
            }
        }
        assert_eq!(
            (status, eq, same, has),
            (0, 0, 0, 0),
            "two closures of two environments are equal"
        );
    }

    #[test]
    fn the_environment_holds_the_captures_and_r13_hands_it_to_the_entry() {
        environment_scenario();
    }

    /// AZ-0066 slice 2, repair (V72-1): R39 resolves every captured value
    /// BEFORE the allocation of the environment, and that allocation may run
    /// a pause. The probe compares the reference the environment stored
    /// with the live address of the captured list, read again through the
    /// handle of the frame after R39 returned.
    pub(super) fn stale_probe() {
        use crate::explicit::rooted::{ManagedRef, RootHandle, Rooted};
        use mmtk::util::Address;
        let mut ctx = thread();
        let captured_list = list(&mut ctx, &[int_box(1), int_box(2)]);
        let rooted =
            Rooted::<heap::ManagedList>::from_handle(RootHandle::from_bits(captured_list.payload));
        let _before = heap::list_reference(&mut ctx, &rooted).expect("the list is live");
        let closure = closure(&mut ctx, &[captured_list]);
        let after = heap::list_reference(&mut ctx, &rooted).expect("the list is live");
        let environment = heap::environment_of_handle(&mut ctx, closure.payload)
            .expect("the environment is live");
        let element = heap::environment_get(&mut ctx, &environment, 0).expect("the value 0");
        // The header word at the address the environment names.
        let named = ManagedRef::from_bits(element.reference.bits());
        let _named_header = if named.bits() == 0 {
            0
        } else {
            unsafe { Address::from_usize(named.bits() as usize).load::<u64>() }
        };
        let _live_header = unsafe { Address::from_usize(after.bits() as usize).load::<u64>() };
        assert_eq!(
            element.reference.bits(),
            after.bits(),
            "the environment names an address that is not the live captured list"
        );
        for handle in [captured_list.payload, closure.payload] {
            unsafe {
                assert_eq!(azro_rt_release_handle(&mut *ctx, handle), 0);
            }
        }
    }

    /// AZ-0149: a closure held by a module-level binding. Its environment is
    /// registered in the global root table as a list is, the frame that built
    /// it releases its own handle, a pause moves the environment, and the
    /// resolution path of R13 and R40 reads it through the global handle: the
    /// captured values come back, the call answers and the descriptor the
    /// print of a closure reads is there. The handle the frame released
    /// names no environment any more: the binding roots the closure alone.
    /// Before, both services ended with the error 7, since the environment
    /// of a closure was read through the root structure of the thread alone.
    pub(super) fn global_handle_scenario() {
        let mut ctx = thread();
        let closure = closure(&mut ctx, &[int_box(7), int_box(5)]);
        // The module body stores the closure into a binding: the environment
        // is rooted by a slot of the global table, then the frame releases
        // the handle R39 registered.
        let handle = heap::global_register(&mut ctx, closure.payload).expect("the global slot");
        assert!(heap::GlobalHandle::is_global(handle));
        // SAFETY: `ctx` is live and owned by the test; the handle is the one
        // R39 registered.
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, closure.payload) },
            0
        );
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "no frame holds the environment"
        );
        assert_eq!(heap::global_live_slots(), 1);
        let binding = AzroValue {
            meta: closure.meta,
            payload: handle,
        };
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(before, after, "the environment of the binding is evacuated");
        assert!(heap::is_live(after));
        // R40 reads the captured values through the global handle.
        let (status, first) = captured(&mut ctx, &binding, 0);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(first.payload, 7);
        let (status, second) = captured(&mut ctx, &binding, 1);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(second.payload, 5);
        // R13 calls the closure through the global handle; its entry reads
        // the environment the same way.
        let (status, result) = call(&mut ctx, &binding, &[int_box(4)]);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(result.payload, 11);
        assert_eq!(ctx.call_depth, 0);
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "the call left no handle behind"
        );
        // The static descriptor the print of the closure reads (R3).
        assert_ne!(
            heap::environment_descriptor(&mut ctx, handle).expect("the descriptor"),
            0
        );
        // The handle of the frame, released, names no environment: the
        // services refuse the box that carries it.
        let (status, _) = captured(&mut ctx, &closure, 0);
        assert_eq!(status, err::INTERNAL);
        ctx.pending_error = 0;
        let (status, _) = call(&mut ctx, &closure, &[int_box(4)]);
        assert_eq!(status, err::INTERNAL);
        assert_eq!(
            ctx.text,
            "internal error: azro_dy_call received a function box whose descriptor or entry is null"
        );
        ctx.pending_error = 0;
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    /// AZ-0160: a module-level binding assigned a closure again and again, as
    /// a loop of its body does. The environment of each closure takes the slot
    /// of the binding through `azro_rt_global_store`, the frame that built it
    /// releases the handle R39 registered, the table counts one slot from the
    /// first registration to the release, and the pause after each store
    /// reclaims the environment of the closure before. The binding calls the
    /// closure it holds through the global handle once that frame is gone,
    /// and R40 reads the value the closure captured.
    pub(super) fn global_store_scenario() {
        let mut ctx = thread();
        let first = closure(&mut ctx, &[int_box(7)]);
        let handle = heap::global_register(&mut ctx, first.payload).expect("the global slot");
        // SAFETY: `ctx` is live and owned by the scenario; the handle is the
        // one R39 registered.
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, first.payload) },
            0
        );
        assert_eq!(heap::global_live_slots(), 1);
        heap::collect(&mut ctx).expect("the pause");
        for round in 0..64i64 {
            let next = closure(&mut ctx, &[int_box(round)]);
            let old = heap::global_load(&mut ctx, handle).expect("the reference");
            assert!(
                heap::is_live(old),
                "round {round}: the environment of the closure before is live"
            );
            // SAFETY: `ctx` is live and owned by the scenario; the handle is
            // the one the registration returned and the payload the one of a
            // live slot of this thread.
            assert_eq!(
                unsafe { crate::azro_rt_global_store(&mut *ctx, handle, next.payload) },
                0,
                "{}",
                ctx.text
            );
            // SAFETY: as above; the handle is the one R39 registered.
            assert_eq!(
                unsafe { azro_rt_release_handle(&mut *ctx, next.payload) },
                0
            );
            assert_eq!(
                heap::global_live_slots(),
                1,
                "round {round}: the binding keeps its one slot"
            );
            assert_eq!(
                ctx.roots().live_slots(),
                0,
                "round {round}: no frame holds an environment"
            );
            heap::collect(&mut ctx).expect("the pause");
            assert!(
                !heap::is_live(old),
                "round {round}: the environment of the closure before is reclaimed"
            );
            let binding = AzroValue {
                meta: next.meta,
                payload: handle,
            };
            let (status, result) = call(&mut ctx, &binding, &[int_box(100)]);
            assert_eq!(status, 0, "{}", ctx.text);
            assert_eq!(result.payload, (100 + round) as u64);
            let (status, read) = captured(&mut ctx, &binding, 0);
            assert_eq!(status, 0, "{}", ctx.text);
            assert_eq!(read.payload, round as u64);
        }
        assert_eq!(ctx.pending_error, 0, "{}", ctx.text);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }

    // The scenario forces a collection, which needs every mutator of the
    // process parked: it runs in a child process of its own, through the
    // `scenarios` module, with and without the hook of the heap.
}

/// The class of AZ-0158 (the decisions (448) to (457)): R46 creates a class
/// object over a static class descriptor, R47 an instance whose constructor
/// runs through the body of R13 with the instance first, R48 reads a field or
/// the function value of a method, R49 stores a field through the barrier and
/// R50 calls a method. The scenarios bind the texts of the code 19 and of the
/// other refusals, the print of an instance and of a class, the refusal of
/// `==` on an instance, and the survival of an instance, of a field that
/// holds a list and of the class object its instances name across a pause.
#[cfg(all(unix, feature = "managed-heap"))]
mod classes {
    use std::ffi::{CString, c_void};
    use std::sync::OnceLock;

    use crate::err;
    use crate::heap;
    use crate::{
        AzroClassDesc, AzroClassField, AzroClassMethod, AzroEntry, AzroFnDesc, AzroKwarg,
        AzroParam, AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_class_new, azro_dy_call,
        azro_instance_call, azro_instance_get, azro_instance_new, azro_instance_set,
        azro_io_print_value, azro_is_same, azro_list_len, azro_list_new, azro_rt_release_handle,
        azro_value_eq, kind,
    };

    const HEAP_BYTES: usize = 8 * 1024 * 1024;

    fn heap_started() -> bool {
        static STARTED: OnceLock<bool> = OnceLock::new();
        *STARTED.get_or_init(|| heap::initialize(HEAP_BYTES).is_ok())
    }

    fn thread() -> Box<AzroThread> {
        assert!(heap_started(), "the heap starts");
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

    fn none_box() -> AzroValue {
        AzroValue {
            meta: u64::from(kind::NONE),
            payload: 0,
        }
    }

    fn static_box(text: &'static [u8]) -> AzroValue {
        AzroValue {
            meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    /// R49 through the service, as the body of a method stores a field.
    fn set(
        ctx: &mut AzroThread,
        instance: &AzroValue,
        name: &'static [u8],
        value: &AzroValue,
    ) -> i32 {
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are
        // live; the name is static.
        unsafe { azro_instance_set(ctx, instance, name.as_ptr(), name.len() as u64, value) }
    }

    /// R48 through the service, as the body of a method reads a field.
    fn get(ctx: &mut AzroThread, instance: &AzroValue, name: &'static [u8]) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the box is live;
        // the name is static.
        let status =
            unsafe { azro_instance_get(ctx, instance, name.as_ptr(), name.len() as u64, &mut out) };
        (status, out)
    }

    /// The entry of `__init__(self, x, y)`: stores the two arguments into the
    /// fields `x` and `y` of `self` through R49, and returns the null value.
    unsafe extern "C" fn init_point(
        ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(
            argc, 3,
            "R47 hands the instance and two arguments to __init__"
        );
        // SAFETY: R47 hands three positional arguments to the entry.
        let (instance, x, y) = unsafe { (*argv, *argv.add(1), *argv.add(2)) };
        assert_eq!(
            instance.kind(),
            kind::INSTANCE,
            "the first argument is the instance"
        );
        // SAFETY: `ctx` is a live thread state handed by R13; the boxes and
        // the names are live.
        unsafe {
            assert_eq!(set(&mut *ctx, &instance, b"x", &x), 0);
            assert_eq!(set(&mut *ctx, &instance, b"y", &y), 0);
        }
        none_box()
    }

    /// The entry of `sum(self)`: reads the two fields through R48 and
    /// returns their sum.
    unsafe extern "C" fn sum(
        ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(argc, 1, "R50 hands the instance alone to sum");
        // SAFETY: R50 hands one positional argument to the entry.
        let instance = unsafe { *argv };
        // SAFETY: `ctx` is a live thread state handed by R13.
        unsafe {
            let (status, x) = get(&mut *ctx, &instance, b"x");
            assert_eq!(status, 0);
            let (status, y) = get(&mut *ctx, &instance, b"y");
            assert_eq!(status, 0);
            int_box(x.payload as i64 + y.payload as i64)
        }
    }

    /// The entry of a method that returns the instance it received: `self`.
    unsafe extern "C" fn identity(
        _ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(argc, 1);
        // SAFETY: R13 hands one positional argument to the entry.
        unsafe { *argv }
    }

    fn function(
        name: &'static [u8],
        params: &[&'static [u8]],
        entry: AzroEntry,
    ) -> &'static AzroFnDesc {
        let params: Vec<AzroParam> = params
            .iter()
            .map(|name| AzroParam {
                name: name.as_ptr(),
                name_len: name.len() as u64,
                has_default: 0,
                reserved: [0; 7],
            })
            .collect();
        let leaked: &'static [AzroParam] = Box::leak(params.into_boxed_slice());
        Box::leak(Box::new(AzroFnDesc {
            name: name.as_ptr(),
            name_len: name.len() as u64,
            param_count: leaked.len() as u64,
            params: leaked.as_ptr(),
            entry: Some(entry),
            env: std::ptr::null_mut::<c_void>(),
        }))
    }

    /// The static descriptor of `Point`: the fields `x` and `y` in shape
    /// order, and the methods `__init__` and `sum`.
    fn point() -> &'static AzroClassDesc {
        Box::leak(Box::new({
            let fields: &'static [AzroClassField] = Box::leak(
                [b"x".as_slice(), b"y"]
                    .into_iter()
                    .map(|name| AzroClassField {
                        name: name.as_ptr(),
                        name_len: name.len() as u64,
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
            );
            let methods: &'static [AzroClassMethod] = Box::leak(
                [
                    (
                        "__init__",
                        function(
                            b"<class Point>.__init__",
                            &[b"self", b"x", b"y"],
                            init_point,
                        ),
                    ),
                    ("sum", function(b"<class Point>.sum", &[b"self"], sum)),
                    (
                        "self",
                        function(b"<class Point>.self", &[b"self"], identity),
                    ),
                ]
                .into_iter()
                .map(|(name, descriptor)| AzroClassMethod {
                    name: name.as_ptr(),
                    name_len: name.len() as u64,
                    descriptor,
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            );
            AzroClassDesc {
                name: b"Point".as_ptr(),
                name_len: 5,
                field_count: fields.len() as u64,
                fields: fields.as_ptr(),
                method_count: methods.len() as u64,
                methods: methods.as_ptr(),
            }
        }))
    }

    /// The static descriptor of `Empty`: no field, no method.
    fn empty() -> &'static AzroClassDesc {
        Box::leak(Box::new(AzroClassDesc {
            name: b"Empty".as_ptr(),
            name_len: 5,
            field_count: 0,
            fields: std::ptr::null(),
            method_count: 0,
            methods: std::ptr::null(),
        }))
    }

    /// The static descriptor of `Animal`, the base of `Dog` (AZ-0158): one
    /// field `name`, the constructor that stores it, and `speak`.
    fn animal() -> &'static AzroClassDesc {
        Box::leak(Box::new({
            let fields: &'static [AzroClassField] = Box::leak(Box::new([AzroClassField {
                name: b"name".as_ptr(),
                name_len: 4,
            }]));
            let methods: &'static [AzroClassMethod] = Box::leak(Box::new([AzroClassMethod {
                name: b"__init__".as_ptr(),
                name_len: 8,
                descriptor: function(b"<class Animal>.__init__", &[b"self", b"name"], init_animal),
            }]));
            AzroClassDesc {
                name: b"Animal".as_ptr(),
                name_len: 6,
                field_count: 1,
                fields: fields.as_ptr(),
                method_count: 1,
                methods: methods.as_ptr(),
            }
        }))
    }

    /// The entry of `Animal.__init__(self, name)`.
    unsafe extern "C" fn init_animal(
        ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(argc, 2);
        // SAFETY: R47 hands two positional arguments to the entry.
        let (instance, name) = unsafe { (*argv, *argv.add(1)) };
        // SAFETY: `ctx` is a live thread state handed by R13.
        unsafe {
            assert_eq!(set(&mut *ctx, &instance, b"name", &name), 0);
        }
        none_box()
    }

    /// The static descriptor of `Dog`, whose base is `Animal`: the shape of
    /// its base, and the table of its base with its own method `speak` added.
    fn dog() -> &'static AzroClassDesc {
        Box::leak(Box::new({
            let methods: &'static [AzroClassMethod] = Box::leak(Box::new([
                AzroClassMethod {
                    name: b"__init__".as_ptr(),
                    name_len: 8,
                    descriptor: function(
                        b"<class Animal>.__init__",
                        &[b"self", b"name"],
                        init_animal,
                    ),
                },
                AzroClassMethod {
                    name: b"speak".as_ptr(),
                    name_len: 5,
                    descriptor: function(b"<class Dog>.speak", &[b"self"], speak),
                },
            ]));
            AzroClassDesc {
                name: b"Dog".as_ptr(),
                name_len: 3,
                field_count: animal().field_count,
                fields: animal().fields,
                method_count: methods.len() as u64,
                methods: methods.as_ptr(),
            }
        }))
    }

    /// The entry of `Dog.speak(self)`: the field `name` of the base shape.
    unsafe extern "C" fn speak(
        ctx: *mut AzroThread,
        argc: u64,
        argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        assert_eq!(argc, 1);
        // SAFETY: R50 hands one positional argument to the entry.
        let instance = unsafe { *argv };
        // SAFETY: `ctx` is a live thread state handed by R13.
        unsafe {
            let (status, name) = get(&mut *ctx, &instance, b"name");
            assert_eq!(status, 0);
            let _ = name;
        }
        static_box(b"woof")
    }

    /// R46 through the service, with an optional base.
    fn class(
        ctx: &mut AzroThread,
        descriptor: &'static AzroClassDesc,
        base: Option<&AzroValue>,
    ) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the descriptor is
        // static; the base, if any, is live.
        let status = unsafe {
            azro_class_new(
                ctx,
                descriptor,
                base.map_or(std::ptr::null(), |base| base as *const AzroValue),
                &mut out,
            )
        };
        (status, out)
    }

    /// R47 through the service.
    fn instance(
        ctx: &mut AzroThread,
        class: &AzroValue,
        arguments: &[AzroValue],
    ) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe {
            azro_instance_new(
                ctx,
                class,
                arguments.len() as u64,
                arguments.as_ptr(),
                &mut out,
            )
        };
        (status, out)
    }

    /// R50 through the service, without arguments.
    fn call(ctx: &mut AzroThread, instance: &AzroValue, name: &'static [u8]) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the box is live;
        // the name is static.
        let status = unsafe {
            azro_instance_call(
                ctx,
                instance,
                name.as_ptr(),
                name.len() as u64,
                0,
                std::ptr::null(),
                &mut out,
            )
        };
        (status, out)
    }

    fn list(ctx: &mut AzroThread, values: &[AzroValue]) -> AzroValue {
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; `values` is live.
        let status = unsafe { azro_list_new(ctx, values.len() as u64, values.as_ptr(), &mut out) };
        assert_eq!(status, 0);
        out
    }

    /// What `read` prints on the standard output, captured through a
    /// temporary file on descriptor 1.
    pub(super) fn printed(read: impl FnOnce()) -> String {
        let path =
            std::env::temp_dir().join(format!("azro-class-print-{}.txt", std::process::id()));
        let path = CString::new(path.as_os_str().to_string_lossy().as_bytes()).expect("a path");
        let _ = std::io::Write::flush(&mut std::io::stdout());
        // SAFETY: the descriptor is duplicated and restored around the read;
        // the file is created for the call alone.
        unsafe {
            let saved = libc::dup(1);
            assert!(saved >= 0);
            let file = libc::open(
                path.as_ptr(),
                libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
                0o600,
            );
            assert!(file >= 0);
            libc::dup2(file, 1);
            read();
            let _ = std::io::Write::flush(&mut std::io::stdout());
            libc::dup2(saved, 1);
            libc::close(saved);
            libc::close(file);
        }
        std::fs::read_to_string(path.to_str().expect("a path")).expect("the captured text")
    }

    /// The services build a class and an instance, read and write a field,
    /// call a method, and refuse as their contracts say: a class is not
    /// callable (R13), a value that is no class is not callable (R47), the
    /// arity of the constructor is that of R13, and a class without a
    /// constructor takes no argument.
    pub(super) fn services_scenario() {
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(point.kind(), kind::CLASS);
        assert_eq!(
            point.meta,
            u64::from(kind::CLASS),
            "nothing above the kind byte"
        );
        // R13 on a class box: not callable (the decision (452)).
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe {
            azro_dy_call(
                &mut *ctx,
                &point,
                0,
                std::ptr::null(),
                0,
                std::ptr::null(),
                &mut out,
            )
        };
        assert_eq!(status, err::NOT_CALLABLE);
        assert_eq!(ctx.text, "`class` is not callable");
        ctx.pending_error = 0;
        // R47 on a box that is no class.
        let (status, _) = instance(&mut ctx, &int_box(1), &[]);
        assert_eq!(status, err::NOT_CALLABLE);
        assert_eq!(ctx.text, "`int` is not callable");
        let (status, _) = instance(&mut ctx, &none_box(), &[]);
        assert_eq!(status, err::NOT_CALLABLE);
        assert_eq!(ctx.text, "`none` is not callable");
        ctx.pending_error = 0;
        // The constructor runs with the instance first.
        let (status, p) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(p.kind(), kind::INSTANCE);
        assert_eq!(p.meta, u64::from(kind::INSTANCE));
        assert_eq!(ctx.call_depth, 0, "the bracket of R13 is closed");
        assert_eq!(get(&mut ctx, &p, b"x"), (0, int_box(1)));
        assert_eq!(get(&mut ctx, &p, b"y"), (0, int_box(2)));
        let (status, sum) = call(&mut ctx, &p, b"sum");
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(sum, int_box(3));
        assert_eq!(set(&mut ctx, &p, b"x", &int_box(10)), 0);
        let (status, sum) = call(&mut ctx, &p, b"sum");
        assert_eq!((status, sum), (0, int_box(12)));
        // The arity of the constructor: three parameters, the instance
        // counted, as R13 checks it.
        let (status, _) = instance(&mut ctx, &point, &[int_box(1)]);
        assert_eq!(status, err::WRONG_ARG_COUNT);
        assert_eq!(ctx.text, "wrong number of arguments: expected 3, got 2");
        let (status, _) = instance(&mut ctx, &point, &[int_box(1), int_box(2), int_box(3)]);
        assert_eq!(status, err::WRONG_ARG_COUNT);
        assert_eq!(ctx.text, "wrong number of arguments: expected 3, got 4");
        // The arity of a method call: one parameter, the instance counted.
        let one = int_box(1);
        let mut out = AzroValue {
            meta: 7,
            payload: 9,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status =
            unsafe { azro_instance_call(&mut *ctx, &p, b"sum".as_ptr(), 3, 1, &one, &mut out) };
        assert_eq!(status, err::WRONG_ARG_COUNT);
        assert_eq!(ctx.text, "wrong number of arguments: expected 1, got 2");
        ctx.pending_error = 0;
        // A method that returns the instance it received answers the box of
        // the caller: the callee borrows the handle and never releases it.
        let (status, same) = call(&mut ctx, &p, b"self");
        assert_eq!((status, same), (0, p));
        // A class without a constructor takes no argument.
        let (status, empty) = class(&mut ctx, empty(), None);
        assert_eq!(status, 0);
        let (status, e) = instance(&mut ctx, &empty, &[]);
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(e.kind(), kind::INSTANCE);
        let (status, _) = instance(&mut ctx, &empty, &[int_box(1)]);
        assert_eq!(status, err::WRONG_ARG_COUNT);
        assert_eq!(ctx.text, "wrong number of arguments: expected 0, got 1");
        ctx.pending_error = 0;
        // A failed creation roots nothing (A4), and a method that answers
        // the instance it received roots nothing: the live slots are those
        // of the two classes and of the two instances.
        assert_eq!(same.payload, p.payload);
        assert_eq!(ctx.roots().live_slots(), 4);
        for handle in [point.payload, p.payload, empty.payload, e.payload] {
            // SAFETY: `ctx` is live and owned by the scenario.
            assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, handle) }, 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(ctx.pending_error, err::OK);
    }

    /// The refusals of the class services: the code 19 and its texts on an
    /// instance, on a field not yet assigned, on another kind, and on a
    /// method call; the error 8 of a store into another kind; the error 7 of
    /// the all-zero box and of a dead handle.
    pub(super) fn refusals_scenario() {
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0);
        let (status, p) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0);
        // A name that is no field and no method.
        let (status, _) = get(&mut ctx, &p, b"z");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `z` not found on `Point`");
        // A store of a name outside the shape.
        assert_eq!(set(&mut ctx, &p, b"z", &int_box(1)), err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `z` not found on `Point`");
        // A method call of a name that is no method.
        let (status, _) = call(&mut ctx, &p, b"z");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `z` not found on `Point`");
        // The method `sum` read as a value: a function box naming its
        // descriptor.
        let (status, method) = get(&mut ctx, &p, b"sum");
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(method.kind(), kind::FUNCTION);
        assert_eq!(
            method.meta,
            u64::from(kind::FUNCTION),
            "a plain function, not a closure"
        );
        assert_ne!(method.payload, 0);
        // A field not yet assigned is a missing attribute.
        let (status, empty) = class(&mut ctx, empty(), None);
        assert_eq!(status, 0);
        let (status, e) = instance(&mut ctx, &empty, &[]);
        assert_eq!(status, 0);
        let (status, _) = get(&mut ctx, &e, b"x");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `x` not found on `Empty`");
        let (status, _) = call(&mut ctx, &e, b"sum");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `sum` not found on `Empty`");
        // On a box of another kind the text names the kind.
        let five = int_box(5);
        let (status, _) = get(&mut ctx, &five, b"x");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `x` not found on `int`");
        let (status, _) = call(&mut ctx, &five, b"sum");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `sum` not found on `int`");
        let text = static_box(b"hello");
        let (status, _) = get(&mut ctx, &text, b"upper");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `upper` not found on `str`");
        // A store into a box of another kind: the text of the interpreter.
        assert_eq!(set(&mut ctx, &five, b"x", &int_box(1)), err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: int does not support attribute assignment"
        );
        assert_eq!(set(&mut ctx, &text, b"x", &int_box(1)), err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: str does not support attribute assignment"
        );
        // A class box holds no instance attribute either: the error names the
        // class (the decision (481)).
        let (status, _) = get(&mut ctx, &point, b"x");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `x` not found on `Point`");
        let (status, _) = call(&mut ctx, &point, b"sum");
        assert_eq!(status, err::ATTRIBUTE);
        assert_eq!(ctx.text, "attribute `sum` not found on `Point`");
        // The all-zero box and a dead handle are internal errors.
        let zero = AzroValue {
            meta: 0,
            payload: 0,
        };
        let (status, _) = get(&mut ctx, &zero, b"x");
        assert_eq!(status, err::INTERNAL);
        assert_eq!(set(&mut ctx, &zero, b"x", &int_box(1)), err::INTERNAL);
        let (status, _) = call(&mut ctx, &zero, b"sum");
        assert_eq!(status, err::INTERNAL);
        let (status, _) = instance(&mut ctx, &zero, &[]);
        assert_eq!(status, err::INTERNAL);
        ctx.pending_error = 0;
        // SAFETY: `ctx` is live and owned by the scenario.
        assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, p.payload) }, 0);
        let (status, _) = get(&mut ctx, &p, b"x");
        assert_eq!(status, err::INTERNAL);
        let (status, _) = call(&mut ctx, &p, b"sum");
        assert_eq!(status, err::INTERNAL);
        ctx.pending_error = 0;
        // The errors stay recorded until the next service answers.
        assert_eq!(set(&mut ctx, &e, b"z", &int_box(1)), err::ATTRIBUTE);
        assert_eq!(ctx.pending_error, err::ATTRIBUTE);
        ctx.pending_error = 0;
        for handle in [point.payload, empty.payload, e.payload] {
            // SAFETY: `ctx` is live and owned by the scenario.
            assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, handle) }, 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `==` on an instance is refused before any walk with the interpreter's
    /// text, naming the kinds (the decision (454)); `is` compares two handles
    /// to one instance as R34 compares two handles to one object.
    pub(super) fn equality_scenario() {
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0);
        let (status, p) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0);
        let (status, q) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0);
        let mut equal = 9u8;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &p, &q, &mut equal) };
        assert_eq!(
            (status, equal),
            (err::TYPE, 9),
            "nothing is written on a refusal"
        );
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: instance and instance"
        );
        let five = int_box(5);
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &p, &five, &mut equal) };
        assert_eq!(status, err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: instance and int"
        );
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &five, &q, &mut equal) };
        assert_eq!(status, err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: int and instance"
        );
        ctx.pending_error = 0;
        // Two class operands are refused before any walk (the decision
        // (480)), as an instance operand is: the kinds, left first, and
        // nothing written.
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &point, &point, &mut equal) };
        assert_eq!(
            (status, equal),
            (err::TYPE, 9),
            "nothing is written on a refusal"
        );
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: class and class"
        );
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &point, &five, &mut equal) };
        assert_eq!(status, err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: class and int"
        );
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &five, &point, &mut equal) };
        assert_eq!(status, err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: int and class"
        );
        ctx.pending_error = 0;
        // A class met inside the walk keeps the identity of its object: two
        // lists holding one class are equal without a walk, two lists holding
        // two classes are not.
        let (status, other_class) = class(&mut ctx, empty(), None);
        assert_eq!(status, 0);
        let classes = list(&mut ctx, &[point]);
        let twice = list(&mut ctx, &[point]);
        let others = list(&mut ctx, &[other_class]);
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &classes, &twice, &mut equal) };
        assert_eq!((status, equal), (0, 1));
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &classes, &others, &mut equal) };
        assert_eq!((status, equal), (0, 0));
        // The identity: the same instance through two boxes.
        let mut same = 9u8;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_is_same(&mut *ctx, &p, &p, &mut same) };
        assert_eq!((status, same), (0, 1));
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_is_same(&mut *ctx, &p, &q, &mut same) };
        assert_eq!((status, same), (0, 0));
        // A list of instances compares by the identity of its elements, and
        // two distinct instances inside are refused, never silently unequal.
        let one = list(&mut ctx, &[p]);
        let other = list(&mut ctx, &[q]);
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &one, &other, &mut equal) };
        assert_eq!(status, err::TYPE);
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: instance and instance"
        );
        // The retired interpreter refused the same instance under `==` too
        // (`apply_binop` has no instance arm), so two lists holding one
        // instance are refused, never silently equal or unequal.
        let again = list(&mut ctx, &[p]);
        equal = 9;
        // SAFETY: `ctx` is live and owned by the scenario; the boxes are live.
        let status = unsafe { azro_value_eq(&mut *ctx, &one, &again, &mut equal) };
        assert_eq!(
            (status, equal),
            (err::TYPE, 9),
            "the same instance in two lists"
        );
        assert_eq!(
            ctx.text,
            "type error: unsupported operand types for Eq: instance and instance"
        );
        ctx.pending_error = 0;
        for handle in [
            point.payload,
            p.payload,
            q.payload,
            one.payload,
            other.payload,
            again.payload,
            other_class.payload,
            twice.payload,
            classes.payload,
            others.payload,
        ] {
            // SAFETY: `ctx` is live and owned by the scenario.
            assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, handle) }, 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// R3 prints an instance as `<K instance>` and a class as `<class K>`
    /// (the decision (453)), and an instance inside a list the same way.
    pub(super) fn print_scenario() {
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0);
        let (status, p) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0);
        let holder = list(&mut ctx, &[p]);
        let text = printed(|| {
            // SAFETY: `ctx` is live and owned by the scenario; the boxes are
            // live.
            unsafe {
                assert_eq!(azro_io_print_value(&mut *ctx, &p), 0, "{}", ctx.text);
                assert_eq!(azro_io_print_value(&mut *ctx, &point), 0, "{}", ctx.text);
                assert_eq!(azro_io_print_value(&mut *ctx, &holder), 0, "{}", ctx.text);
            }
        });
        assert_eq!(
            text,
            "<Point instance>\n<class Point>\n[<Point instance>]\n"
        );
        for handle in [point.payload, p.payload, holder.payload] {
            // SAFETY: `ctx` is live and owned by the scenario.
            assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, handle) }, 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// A class with a base (AZ-0158): the base slot of the subclass names
    /// the base class object, the shape of the subclass is that of its base,
    /// the constructor of the base runs for an instance of the subclass, the
    /// method of the subclass reads the field the base constructor stored,
    /// and the print names the subclass.
    pub(super) fn inheritance_scenario() {
        let mut ctx = thread();
        let (status, animal) = class(&mut ctx, animal(), None);
        assert_eq!(status, 0);
        let (status, dog) = class(&mut ctx, dog(), Some(&animal));
        assert_eq!(status, 0, "{}", ctx.text);
        let base = heap::class_of_handle(&mut ctx, animal.payload).expect("the base class");
        let base_reference = base.load(&mut ctx).expect("the base is live");
        let derived = heap::class_of_handle(&mut ctx, dog.payload).expect("the derived class");
        assert_eq!(
            heap::class_base(&mut ctx, &derived).expect("the base slot"),
            Some(base_reference),
            "the base slot names the base class object"
        );
        assert_eq!(
            heap::class_base(&mut ctx, &base).expect("the base slot"),
            None,
            "a class without a base holds zero in its slot"
        );
        assert_ne!(
            heap::class_descriptor(&mut ctx, &base).expect("the descriptor"),
            heap::class_descriptor(&mut ctx, &derived).expect("the descriptor")
        );
        // The inherited constructor stores the field of the base shape.
        let (status, rex) = instance(&mut ctx, &dog, &[static_box(b"Rex")]);
        assert_eq!(status, 0, "{}", ctx.text);
        let (status, name) = get(&mut ctx, &rex, b"name");
        assert_eq!((status, name), (0, static_box(b"Rex")));
        let (status, spoken) = call(&mut ctx, &rex, b"speak");
        assert_eq!((status, spoken), (0, static_box(b"woof")));
        // A store into the base shape through an instance of the subclass.
        assert_eq!(set(&mut ctx, &rex, b"name", &static_box(b"King")), 0);
        assert_eq!(get(&mut ctx, &rex, b"name"), (0, static_box(b"King")));
        // The method read as a value is the function of the base.
        let (status, init) = get(&mut ctx, &rex, b"__init__");
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(init.kind(), kind::FUNCTION);
        let text = printed(|| {
            // SAFETY: `ctx` is live and owned by the scenario; the boxes are
            // live.
            unsafe {
                assert_eq!(azro_io_print_value(&mut *ctx, &rex), 0, "{}", ctx.text);
                assert_eq!(azro_io_print_value(&mut *ctx, &dog), 0, "{}", ctx.text);
            }
        });
        assert_eq!(text, "<Dog instance>\n<class Dog>\n");
        // The base class object lives through the base slot of its subclass
        // alone (C5 of VERIFY-80): the handle of the base ends, the pause
        // scans the base slot of the derived class, and the base is read back
        // live from it.
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe {
            assert_eq!(azro_rt_release_handle(&mut *ctx, animal.payload), 0);
        }
        assert_eq!(
            ctx.roots().live_slots(),
            2,
            "the derived class and its instance"
        );
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let base_after = heap::class_base(&mut ctx, &derived)
            .expect("the base slot")
            .expect("the base slot still names the base class");
        assert!(
            heap::is_live(base_after),
            "the base class object survived the pause through the base slot"
        );
        for handle in [dog.payload, rex.payload] {
            // SAFETY: `ctx` is live and owned by the scenario.
            assert_eq!(unsafe { azro_rt_release_handle(&mut *ctx, handle) }, 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// C3 of VERIFY-80: the `carries_handle` arm of `list.map` for an
    /// instance. A callback that answers a new instance of `Point` puts a box
    /// whose handle names a root slot of the thread on the path of the map, as
    /// R47 built it; the map stores the instance by its reference and ends
    /// that handle, as it ends the handle of a list or of a tuple a callback
    /// answers: after the call the live slots of the thread are those of
    /// before, plus the one of the new list. Before the arm, each call left
    /// one slot behind. The instances stay alive by the reference of the new
    /// list, survive a pause, and read back through new handles.
    pub(super) fn map_scenario() {
        use crate::explicit::rooted::{RootHandle, Rooted};
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0);
        let source = list(&mut ctx, &[int_box(1), int_box(2), int_box(3)]);
        let before = ctx.roots().live_slots();
        let source =
            Rooted::<heap::ManagedList>::from_handle(RootHandle::from_bits(source.payload));
        // The live slots at the entry of each call, and while the call holds
        // the instance it built: the handle of the instance of the call
        // before has ended with its store.
        let mut at_entry = Vec::new();
        let mut holding = Vec::new();
        let built = heap::list_map(&mut ctx, &source, false, |ctx, element, result| {
            at_entry.push(ctx.roots().live_slots());
            let (status, made) =
                instance(ctx, &point, &[int_box(element.payload as i64), int_box(0)]);
            assert_eq!(status, 0, "{}", ctx.text);
            holding.push(ctx.roots().live_slots());
            *result = made;
            Ok(())
        })
        .expect("the map builds the list");
        assert_eq!(
            at_entry,
            [before + 1; 3],
            "the handle of the instance of each call ended with its store"
        );
        assert_eq!(
            holding,
            [before + 2; 3],
            "the new list and the instance of the current call"
        );
        assert_eq!(
            ctx.roots().live_slots(),
            before + 1,
            "the handle of every instance ended with its store"
        );
        assert_eq!(ctx.pending_error, err::OK, "{}", ctx.text);
        // The instances are held by the new list alone: they survive a pause
        // and read back with their fields.
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        for index in 0..3 {
            let element = heap::list_get(&mut ctx, &built, index).expect("the element reads");
            assert_eq!(element.meta as u8, kind::INSTANCE);
            assert!(
                heap::is_live(element.reference),
                "the instance survived the pause"
            );
        }
        assert_eq!(
            ctx.roots().live_slots(),
            before + 1,
            "the reads root nothing"
        );
        let (status, made) = instance(&mut ctx, &point, &[int_box(7), int_box(8)]);
        assert_eq!(status, 0);
        assert_eq!(get(&mut ctx, &made, b"x"), (0, int_box(7)));
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe {
            assert_eq!(azro_rt_release_handle(&mut *ctx, made.payload), 0);
            assert_eq!(azro_rt_release_handle(&mut *ctx, built.as_box().payload), 0);
            assert_eq!(azro_rt_release_handle(&mut *ctx, point.payload), 0);
            assert_eq!(
                azro_rt_release_handle(&mut *ctx, source.as_box().payload),
                0
            );
        }
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// An instance held by a module-level binding alone survives a moving
    /// pause with its fields; a field that holds a list keeps the list alive
    /// after the handle of the frame that built it is released; the class
    /// object lives through its instances after the handle of the frame that
    /// created it is released, so a method call and the print still read its
    /// descriptor; a store into a field goes through the barrier: the
    /// reference the field holds is the live address of the list after the
    /// pause, and a value a field no longer names is reclaimed.
    pub(super) fn survival_scenario() {
        use crate::explicit::rooted::{RootHandle, Rooted};
        let mut ctx = thread();
        let (status, point) = class(&mut ctx, point(), None);
        assert_eq!(status, 0);
        let (status, p) = instance(&mut ctx, &point, &[int_box(1), int_box(2)]);
        assert_eq!(status, 0, "{}", ctx.text);
        let (status, sum) = call(&mut ctx, &p, b"sum");
        assert_eq!((status, sum), (0, int_box(3)));
        // The frame stores a list into the field `y`, then lets its handles
        // go: the class is named by the instance, the list by the field.
        let items = list(&mut ctx, &[int_box(7), int_box(8)]);
        assert_eq!(set(&mut ctx, &p, b"y", &items), 0);
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe {
            assert_eq!(azro_rt_release_handle(&mut *ctx, point.payload), 0);
            assert_eq!(azro_rt_release_handle(&mut *ctx, items.payload), 0);
        }
        assert_eq!(
            ctx.roots().live_slots(),
            1,
            "the frame holds the instance alone"
        );
        // The module body stores the instance into a binding, then the frame
        // ends: the global slot roots the instance alone.
        let handle = heap::global_register(&mut ctx, p.payload).expect("the global slot");
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe {
            assert_eq!(azro_rt_release_handle(&mut *ctx, p.payload), 0);
        }
        assert_eq!(ctx.roots().live_slots(), 0, "no frame holds the instance");
        let binding = AzroValue {
            meta: p.meta,
            payload: handle,
        };
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(
            before, after,
            "the instance rooted by the global slot alone is evacuated"
        );
        assert!(heap::is_live(after));
        // The fields survived, the list through the reference word of the
        // field alone.
        assert_eq!(get(&mut ctx, &binding, b"x"), (0, int_box(1)));
        let (status, items_again) = get(&mut ctx, &binding, b"y");
        assert_eq!(status, 0, "{}", ctx.text);
        assert_ne!(
            items_again.payload, items.payload,
            "a new handle for the read"
        );
        assert_eq!(items_again.kind(), kind::LIST);
        let mut len = 0;
        // SAFETY: `ctx` is live and owned by the scenario; the box is live.
        assert_eq!(
            unsafe { azro_list_len(&mut *ctx, &items_again, &mut len) },
            0
        );
        assert_eq!(len, 2, "the list the field names is intact");
        // The store went through the barrier: the reference the field holds
        // is the live address of the list, the one the pause left in the
        // slot of the new handle.
        let instance = heap::instance_of_handle(&mut ctx, binding.payload).expect("the instance");
        let field = heap::instance_get(&mut ctx, &instance, 1).expect("the field y");
        assert_eq!(field.meta as u8, kind::LIST);
        assert!(heap::is_live(field.reference));
        let rooted =
            Rooted::<heap::ManagedList>::from_handle(RootHandle::from_bits(items_again.payload));
        assert_eq!(
            field.reference,
            heap::list_reference(&mut ctx, &rooted).expect("the list"),
            "the field names the live list"
        );
        // The class object lives through the instance: the call and the
        // print read its descriptor after the handle of the frame ended.
        let (status, method) = get(&mut ctx, &binding, b"sum");
        assert_eq!(status, 0, "{}", ctx.text);
        assert_eq!(method.kind(), kind::FUNCTION);
        let text = printed(|| {
            // SAFETY: `ctx` is live and owned by the scenario; the box is live.
            unsafe {
                assert_eq!(azro_io_print_value(&mut *ctx, &binding), 0, "{}", ctx.text);
            }
        });
        assert_eq!(text, "<Point instance>\n");
        // A store through the global handle, then a pause, then a read: the
        // method sees the change.
        let list_address = heap::list_reference(&mut ctx, &rooted).expect("the list");
        assert_eq!(set(&mut ctx, &binding, b"y", &int_box(5)), 0);
        // SAFETY: `ctx` is live and owned by the scenario.
        unsafe {
            assert_eq!(azro_rt_release_handle(&mut *ctx, items_again.payload), 0);
        }
        heap::collect(&mut ctx).expect("a second collection runs");
        assert_eq!(get(&mut ctx, &binding, b"y"), (0, int_box(5)));
        let (status, sum) = call(&mut ctx, &binding, b"sum");
        assert_eq!((status, sum), (0, int_box(6)));
        assert!(
            !heap::is_live(list_address),
            "the list the field no longer names is reclaimed"
        );
        assert_eq!(
            ctx.roots().live_slots(),
            0,
            "the reads left no handle behind"
        );
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
        assert_eq!(heap::global_live_slots(), 0);
    }
}

/// The `raise` of a value of every kind that is spelled through a handle
/// (R44 on the one text of a value, AZ-0157): the code 8 and `type error: `
/// followed by exactly what R3 prints for the same box. A process holds one
/// heap, so each scenario runs in a process of its own.
#[cfg(all(unix, feature = "managed-heap"))]
mod raised_values {
    use std::ffi::c_void;
    use std::sync::OnceLock;

    use crate::err;
    use crate::heap;
    use crate::{
        AzroClassDesc, AzroEntry, AzroFnDesc, AzroKwarg, AzroThread, AzroValue,
        DEFAULT_MAX_CALL_DEPTH, azro_class_new, azro_closure_new, azro_dict_new,
        azro_err_raise_value, azro_instance_new, azro_io_print_value, azro_list_new,
        azro_rt_release_handle, azro_str_concat, azro_tuple_new, kind,
    };

    const HEAP_BYTES: usize = 8 * 1024 * 1024;

    fn thread() -> Box<AzroThread> {
        static STARTED: OnceLock<bool> = OnceLock::new();
        assert!(
            *STARTED.get_or_init(|| heap::initialize(HEAP_BYTES).is_ok()),
            "the heap starts"
        );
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

    fn static_box(text: &'static [u8]) -> AzroValue {
        AzroValue {
            meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
            payload: text.as_ptr() as u64,
        }
    }

    fn release(ctx: &mut AzroThread, value: &AzroValue) {
        // SAFETY: `ctx` is live and owned by the scenario; the payload of the
        // box is the handle its service rooted.
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, value.payload) },
            err::OK
        );
    }

    /// The entry of the lifted function of the lambda below; R44 never
    /// calls it.
    unsafe extern "C" fn never_called(
        _ctx: *mut AzroThread,
        _argc: u64,
        _argv: *const AzroValue,
        _kwargc: u64,
        _kwargv: *const AzroKwarg,
    ) -> AzroValue {
        unreachable!("the entry of the raised closure is never called")
    }

    /// The static descriptor of the lifted function `<lambda 1:2>`, as the
    /// lowering emits one for a lambda.
    fn lambda() -> &'static AzroFnDesc {
        Box::leak(Box::new(AzroFnDesc {
            name: b"<lambda 1:2>".as_ptr(),
            name_len: 12,
            param_count: 0,
            params: std::ptr::null(),
            entry: Some(never_called as AzroEntry),
            env: std::ptr::null_mut::<c_void>(),
        }))
    }

    /// The static descriptor of `Point`, a class with no field and no method.
    fn point() -> &'static AzroClassDesc {
        Box::leak(Box::new(AzroClassDesc {
            name: b"Point".as_ptr(),
            name_len: 5,
            field_count: 0,
            fields: std::ptr::null(),
            method_count: 0,
            methods: std::ptr::null(),
        }))
    }

    /// R3 prints `value` as `printed` and one line; R44 then raises the same
    /// box as the type error, whose text is `type error: ` and that line: before
    /// any collection, and again after one that moved the object the handle
    /// names, since both services read the box through its handle at the
    /// call. The raise allocates nothing on the managed heap and takes no
    /// root: the live slots are those of before the print.
    fn raises_as_it_prints(what: &str, value: &AzroValue, printed: &str, ctx: &mut AzroThread) {
        let roots = ctx.roots().live_slots();
        let text = super::classes::printed(|| {
            // SAFETY: `ctx` is live and owned by the scenario; the box is live.
            unsafe {
                assert_eq!(
                    azro_io_print_value(&mut *ctx, value),
                    err::OK,
                    "{}",
                    ctx.text
                );
            }
        });
        assert_eq!(text, format!("{printed}\n"), "R3 on a {what}");
        let line = &text[..text.len() - 1];
        for pause in [false, true] {
            if pause {
                heap::collect(ctx).expect("the collection runs");
            }
            // SAFETY: `ctx` is live and owned by the scenario; the box is live.
            let status = unsafe { azro_err_raise_value(&mut *ctx, value) };
            assert_eq!(status, err::TYPE, "R44 on a {what}: {}", ctx.text);
            assert_eq!(ctx.pending_error, err::TYPE, "R44 on a {what}");
            assert_eq!(ctx.text, format!("type error: {line}"), "R44 on a {what}");
            assert_eq!(ctx.text, format!("type error: {printed}"));
            assert_eq!(
                ctx.roots().live_slots(),
                roots,
                "R44 on a {what} takes no root"
            );
        }
    }

    /// `raise "a" + "b"`: the string R18 builds on the managed heap.
    pub(super) fn string_scenario() {
        let mut ctx = thread();
        let mut string = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the operands are
        // static and `string` is the caller's slot.
        let status = unsafe {
            azro_str_concat(&mut *ctx, &static_box(b"a"), &static_box(b"b"), &mut string)
        };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(string.kind(), kind::STR);
        raises_as_it_prints("a managed string", &string, "ab", &mut ctx);
        release(&mut ctx, &string);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise [1, 2]`: the list R23 builds.
    pub(super) fn list_scenario() {
        let mut ctx = thread();
        let elements = [int_box(1), int_box(2)];
        let mut list = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the elements are
        // live and `list` is the caller's slot.
        let status = unsafe { azro_list_new(&mut *ctx, 2, elements.as_ptr(), &mut list) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(list.kind(), kind::LIST);
        raises_as_it_prints("a list", &list, "[1, 2]", &mut ctx);
        release(&mut ctx, &list);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise {"a": 1}`: the dict R28 builds.
    pub(super) fn dict_scenario() {
        let mut ctx = thread();
        let (key, value) = (static_box(b"a"), int_box(1));
        let mut dict = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the key and the
        // value are live and `dict` is the caller's slot.
        let status = unsafe { azro_dict_new(&mut *ctx, 1, &key, &value, &mut dict) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(dict.kind(), kind::DICT);
        raises_as_it_prints("a dict", &dict, "{'a': 1}", &mut ctx);
        release(&mut ctx, &dict);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise (1, 2)`: the tuple R45 builds.
    pub(super) fn tuple_scenario() {
        let mut ctx = thread();
        let elements = [int_box(1), int_box(2)];
        let mut tuple = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the elements are
        // live and `tuple` is the caller's slot.
        let status = unsafe { azro_tuple_new(&mut *ctx, 2, elements.as_ptr(), &mut tuple) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(tuple.kind(), kind::TUPLE);
        raises_as_it_prints("a tuple", &tuple, "(1, 2)", &mut ctx);
        release(&mut ctx, &tuple);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise` of an instance of `Point`, which R47 builds over the class
    /// object R46 builds; the instance names its class after the handle of
    /// the class is released.
    pub(super) fn instance_scenario() {
        let mut ctx = thread();
        let mut class = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the descriptor is
        // static, there is no base and `class` is the caller's slot.
        let status = unsafe { azro_class_new(&mut *ctx, point(), std::ptr::null(), &mut class) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(class.kind(), kind::CLASS);
        let mut instance = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the class box is
        // live, there is no argument and `instance` is the caller's slot.
        let status =
            unsafe { azro_instance_new(&mut *ctx, &class, 0, std::ptr::null(), &mut instance) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(instance.kind(), kind::INSTANCE);
        release(&mut ctx, &class);
        raises_as_it_prints("an instance", &instance, "<Point instance>", &mut ctx);
        release(&mut ctx, &instance);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise` of the class `Point`, which R46 builds.
    pub(super) fn class_scenario() {
        let mut ctx = thread();
        let mut class = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the descriptor is
        // static, there is no base and `class` is the caller's slot.
        let status = unsafe { azro_class_new(&mut *ctx, point(), std::ptr::null(), &mut class) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(class.kind(), kind::CLASS);
        raises_as_it_prints("a class", &class, "<class Point>", &mut ctx);
        release(&mut ctx, &class);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    /// `raise` of a lambda: the closure R39 builds over an environment that
    /// names the descriptor of its lifted function.
    pub(super) fn closure_scenario() {
        let mut ctx = thread();
        let mut closure = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the descriptor is
        // static, the lambda captures nothing and `closure` is the caller's
        // slot.
        let status =
            unsafe { azro_closure_new(&mut *ctx, lambda(), 0, std::ptr::null(), &mut closure) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(closure.kind(), kind::FUNCTION);
        assert_ne!(closure.meta & kind::FUNCTION_CLOSURE, 0);
        raises_as_it_prints("a closure", &closure, "<function <lambda 1:2>>", &mut ctx);
        release(&mut ctx, &closure);
        assert_eq!(ctx.roots().live_slots(), 0);
    }
}

/// The text of a value (R51, AZ-0161): `$"n = ${n}"` with `n = 42` is the
/// `value.text` of the box of `42`, joined by R18 to the literal part; a
/// module-level binding roots the result by its global slot alone, and a
/// forced pause that moves it is followed by a read back intact.
#[cfg(all(unix, feature = "managed-heap"))]
mod value_text {
    use crate::err;
    use crate::heap;
    use crate::{
        AzroThread, AzroValue, DEFAULT_MAX_CALL_DEPTH, azro_rt_global_register,
        azro_rt_release_handle, azro_str_concat, azro_value_text, kind,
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

    /// R51 on `value`, through the service of the ABI.
    fn text_of(ctx: &mut AzroThread, value: &AzroValue) -> (i32, AzroValue) {
        let mut out = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: `ctx` is live and owned by the scenario; the box is live and
        // `out` is the caller's slot.
        let status = unsafe { azro_value_text(&mut *ctx, value, &mut out) };
        (status, out)
    }

    pub(super) fn string_scenario() {
        let mut ctx = thread();
        let (status, text) = text_of(&mut ctx, &int_box(42));
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(text.kind(), kind::STR);
        assert_eq!(ctx.roots().live_slots(), 1, "R51 roots its string once");
        let literal = static_box(b"n = ");
        let mut joined = AzroValue {
            meta: 0,
            payload: 0,
        };
        // SAFETY: as above; the literal is static and `joined` is the caller's slot.
        let status = unsafe { azro_str_concat(&mut *ctx, &literal, &text, &mut joined) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, text.payload) },
            err::OK
        );
        // The frame ends: the global slot of a binding roots the string alone.
        // SAFETY: `ctx` is live and bound; the handle names a live slot.
        let mut handle = 0u64;
        let status = unsafe { azro_rt_global_register(&mut *ctx, joined.payload, &mut handle) };
        assert_eq!(status, err::OK, "{}", ctx.text);
        assert_eq!(
            unsafe { azro_rt_release_handle(&mut *ctx, joined.payload) },
            err::OK
        );
        assert_eq!(ctx.roots().live_slots(), 0);
        let before = heap::global_load(&mut ctx, handle).expect("the reference");
        assert!(heap::collect(&mut ctx).expect("the collection runs"));
        let after = heap::global_load(&mut ctx, handle).expect("the reference");
        assert_ne!(before, after, "the string is moved by the pause");
        assert!(heap::is_live(after));
        let binding = AzroValue {
            meta: joined.meta,
            payload: handle,
        };
        let read = heap::with_string_handle(&mut ctx, binding.payload, |bytes| bytes.to_vec())
            .expect("the binding reads through its global handle");
        assert_eq!(read, b"n = 42");
        assert_eq!(ctx.pending_error, err::OK);
        heap::global_release(&mut ctx, handle).expect("the release");
    }
}

/// The conversions of the built-ins (R57 to R59, AZ-0165).
#[cfg(all(unix, feature = "managed-heap"))]
mod conversions;
/// The snapshot of the keys of a dict (R56, AZ-0165).
#[cfg(all(unix, feature = "managed-heap"))]
mod dict_keys;
/// The methods of a string value (R60 to R62, AZ-0171).
mod string_methods;
