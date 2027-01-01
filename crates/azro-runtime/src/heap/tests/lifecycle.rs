//! The tests of the lifecycle of the managed heap of a process (AZ-0179,
//! AZ-0197, AZ-0205, AZ-0206, AZ-0215).
//!
//! The heap of a process starts once: a start while it lives is idempotent
//! (the heap and its size stay as they are), and a start after its shutdown
//! is refused at once, by name, before any lock, join or collection. One
//! thread holds one bound state: a second one is refused by name, and a
//! state that was unbound, or whose thread ended, holds no pause; an unbound
//! state is refused a rebinding by its real cause. A state left during a
//! pause — unbound, or its thread ended — holds no collection: the mark of
//! its entry wakes the worker that waited for it, and a thread that unbinds
//! during the pause parks first. A call that does not return would
//! hang its process for ever, so every scenario here runs in a child process
//! under a watchdog the test controls: the child prints each step it enters
//! and the time the step took, a watchdog of the child ends the process with
//! a line that names the step that did not return and the threads of the
//! process at that moment, and the test polls the child under a limit of its
//! own and kills it if the watchdog itself fails. Nothing here waits on a
//! bare blocking call.

use std::io::Read;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::{SCENARIO, child_command};
use crate::err;
use crate::explicit::rooted::Rooted;
use crate::explicit::status::Status;
use crate::heap::{self, HeapError, ManagedString, state};
use crate::{ABI_VERSION_1, AzroThread, DEFAULT_MAX_CALL_DEPTH, azro_rt_init, azro_rt_shutdown};

/// The refusal of a start after the shutdown, as `HeapError::Runtime`
/// carries it.
const REFUSAL: &str = "the heap of the process was shut down and starts once";

/// The refusal of a second bound state on a thread, as the cause of
/// `HeapError::Unavailable`.
const ONE_BOUND_STATE_PER_THREAD: &str =
    "a thread holds a bound state already: one bound state per thread";

/// A heap large enough that the few allocations of a scenario never ask
/// for a collection: the pause of a scenario is the one it requests.
const HEAP_BYTES: usize = 8 * 1024 * 1024;

/// The refusal of a rebinding of an unbound state (AZ-0206), as the cause of
/// `HeapError::Unavailable`.
const UNBOUND_STATE: &str = "a state that was unbound: the ABI invalidates it at R2";

/// What a start that returns at once may take: the workers of a heap that
/// stops are joined in milliseconds, under a watchdog of 10 s of their own.
const AT_ONCE: Duration = Duration::from_secs(1);

/// What the watchdog of the child gives its scenario: far more than a start
/// or a shutdown that ends at once, and half the watchdog of the shutdown.
const WATCHDOG: Duration = Duration::from_secs(5);

/// What the test gives its child before it kills it: the watchdog of the
/// child fires first, and the test never waits without an end.
const LIMIT: Duration = Duration::from_secs(20);

/// The status the watchdog of the child exits with.
const WATCHDOG_STATUS: i32 = 99;

/// The step the scenario entered last and when: the watchdog names it.
static STEP: Mutex<(&'static str, Option<Instant>)> = Mutex::new(("", None));

/// The step the scenario is in: prints the time the previous step took and
/// records this one, so that the watchdog names it if it does not return.
fn step(name: &'static str) {
    let now = Instant::now();
    let mut step = STEP.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    if let (previous, Some(began)) = *step {
        eprintln!("the step {previous:?} returned in {:?}", now - began);
    }
    eprintln!(
        "the step {name:?} begins on the thread {:?}",
        std::thread::current().name()
    );
    *step = (name, Some(now));
}

/// The threads of the process and what each waits on in the kernel, for the
/// reading of a step that did not return.
#[cfg(target_os = "linux")]
fn print_threads() {
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
        return;
    };
    for task in tasks.flatten() {
        let base = task.path();
        let read = |file: &str| {
            std::fs::read_to_string(base.join(file))
                .unwrap_or_default()
                .trim()
                .to_owned()
        };
        eprintln!(
            "    thread {:>7} {:>16}: {}",
            task.file_name().to_string_lossy(),
            read("comm"),
            read("wchan")
        );
    }
}

/// Ends the process with a line naming the step that did not return, when
/// the scenario is still running once [`WATCHDOG`] has passed; `done` says
/// that the scenario ended.
fn watch(name: &'static str, done: Arc<AtomicBool>) {
    std::thread::Builder::new()
        .name("watchdog".to_owned())
        .spawn(move || {
            let began = Instant::now();
            while began.elapsed() < WATCHDOG {
                if done.load(Ordering::SeqCst) {
                    return;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            let (step, since) = *STEP.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            eprintln!(
                "watchdog: the scenario {name} did not end within {WATCHDOG:?}: the step \
                 {step:?} began {:?} ago and did not return; the threads of the process:",
                since.map_or(Duration::ZERO, |began| began.elapsed())
            );
            #[cfg(target_os = "linux")]
            print_threads();
            std::process::exit(WATCHDOG_STATUS);
        })
        .expect("the watchdog thread starts");
}

/// Runs `scenario` in a child process under a watchdog, or runs it here
/// when this is the child started for `name`. The scenario ends well with
/// the status 0 and the marker `scenario <name> ran` on its output; anything
/// else is reported with all the child wrote.
fn in_child_under_watchdog(name: &'static str, scenario: fn()) {
    in_child_under_watchdog_with(name, &[], scenario);
}

/// The same with `env` in the environment of the child: a scenario of
/// variants reads it to know which one it runs.
fn in_child_under_watchdog_with(name: &'static str, env: &[(&str, &str)], scenario: fn()) {
    if std::env::var(SCENARIO).ok().as_deref() == Some(name) {
        let done = Arc::new(AtomicBool::new(false));
        watch(name, Arc::clone(&done));
        scenario();
        done.store(true, Ordering::SeqCst);
        println!("scenario {name} ran");
        std::process::exit(0);
    }
    let mut command = child_command(name, &format!("heap::tests::lifecycle::{name}"), env);
    let output = run_under_limit(&mut command);
    assert!(
        output.status.success() && stdout(&output).contains(&format!("scenario {name} ran")),
        "the scenario {name} failed in its process\n{}",
        report(&output)
    );
}

/// Runs `command` to its end under [`LIMIT`], reading its pipes while it
/// runs. The child is polled, never waited for; one still running at the
/// limit is killed, and polled until it has ended.
fn run_under_limit(command: &mut Command) -> Output {
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    let began = Instant::now();
    let mut child = command.spawn().expect("the child process starts");
    let stdout = drain(
        child
            .stdout
            .take()
            .expect("the output of the child is piped"),
    );
    let stderr = drain(
        child
            .stderr
            .take()
            .expect("the error output of the child is piped"),
    );
    let mut killed = false;
    let status = loop {
        if let Some(status) = child.try_wait().expect("the child is polled") {
            break status;
        }
        if !killed && began.elapsed() >= LIMIT {
            killed = true;
            eprintln!("the child did not end within {LIMIT:?} and is killed");
            // The child may have ended between the poll and this call.
            let _ = child.kill();
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    Output {
        status,
        stdout: stdout.join().unwrap_or_default().into_bytes(),
        stderr: stderr.join().unwrap_or_default().into_bytes(),
    }
}

/// Reads a pipe of the child on a thread of its own until the pipe closes.
fn drain(mut pipe: impl Read + Send + 'static) -> JoinHandle<String> {
    std::thread::spawn(move || {
        let mut text = String::new();
        let _ = pipe.read_to_string(&mut text);
        text
    })
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// What the child ended with and what it wrote.
fn report(output: &Output) -> String {
    format!(
        "status: {}\n--- the child wrote on its output ---\n{}\n--- and on its error output ---\n{}",
        output.status,
        stdout(output),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// A thread bound as the mutator of a heap of `heap_bytes`, after the start
/// of the heap.
fn bound(heap_bytes: usize) -> Box<AzroThread> {
    heap::initialize(heap_bytes).expect("the heap starts");
    let mut ctx = Box::new(AzroThread::new(DEFAULT_MAX_CALL_DEPTH));
    heap::bind(&mut ctx).expect("the thread binds");
    ctx
}

/// The first life of the heap on the smallest heap: the heap starts, a
/// thread binds and roots a string.
fn first_life() -> (Box<AzroThread>, Rooted<ManagedString>) {
    step("the first start and the binding of a thread");
    let mut ctx = bound(heap::MIN_HEAP_BYTES);
    step("the first allocation");
    let string = heap::new_string(&mut ctx, b"the first life").expect("the string");
    (ctx, string)
}

/// Ends the life of the heap: the thread unbinds and the heap shuts down.
fn end_life(ctx: &mut AzroThread, string: Rooted<ManagedString>) {
    step("the release of the root and the unbinding of the thread");
    assert_eq!(string.remove(ctx), Status::Ok);
    heap::unbind(ctx);
    step("the shutdown");
    heap::shutdown().expect("the workers stop");
}

/// AZ-0179: the heap of a process starts once. A start after the shutdown
/// is refused at once by name (`HeapError::Runtime`, the code 7), whatever
/// the size asked, and it starts nothing: no worker is requested again and
/// no thread binds.
#[test]
fn a_start_after_the_shutdown_is_refused_at_once_by_name() {
    in_child_under_watchdog(
        "a_start_after_the_shutdown_is_refused_at_once_by_name",
        || {
            let (mut ctx, string) = first_life();
            let workers = state::workers_requested();
            end_life(&mut ctx, string);
            drop(ctx);
            step("the second start");
            let began = Instant::now();
            let second = heap::initialize(heap::MIN_HEAP_BYTES);
            let took = began.elapsed();
            step("a start of another size");
            let other_size = heap::initialize(2 * heap::MIN_HEAP_BYTES);
            step("the binding of a new thread");
            let mut late = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
            let bound = heap::bind(&mut late);
            step("the checks");
            eprintln!("the second start answered {second:?} in {took:?}");
            eprintln!("a start of another size answered {other_size:?}");
            eprintln!("the binding of a new thread answered {bound:?}");
            let refused = || Err(HeapError::Runtime(REFUSAL.to_owned()));
            assert_eq!(second, refused(), "the second start is refused by name");
            assert!(
                took < AT_ONCE,
                "the refusal returns at once, not in {took:?}"
            );
            assert_eq!(
                other_size,
                refused(),
                "the refusal is not a matter of the size"
            );
            assert_eq!(
                state::workers_requested(),
                workers,
                "no worker was requested again"
            );
            assert_eq!(
                bound,
                Err(HeapError::Unavailable { cause: None }),
                "nothing binds to it"
            );
            assert_eq!(late.pending_error, err::INTERNAL);
            assert_eq!(
                late.text,
                "internal error: the managed heap is not available on this thread"
            );
            assert_eq!(heap::number_of_mutators(), 0);
        },
    );
}

/// AZ-0179: a start while the heap lives is idempotent: `Ok` at once, and
/// the heap and its size are left alone: the same collector at the same
/// address, started with the first size, and no worker requested again.
/// The heap then serves its thread as before. The test binds one thread
/// state: two states of one thread can never both park, so the next pause
/// would not end, whichever start answered.
#[test]
fn a_second_start_while_the_heap_lives_is_the_same_heap() {
    in_child_under_watchdog(
        "a_second_start_while_the_heap_lives_is_the_same_heap",
        || {
            let (mut ctx, string) = first_life();
            let started = state::first_start().expect("the heap started");
            let workers = state::workers_requested();
            step("the second start while the heap lives");
            let began = Instant::now();
            let second = heap::initialize(2 * heap::MIN_HEAP_BYTES);
            let took = began.elapsed();
            step("the checks of the collector");
            eprintln!("the second start answered {second:?} in {took:?}");
            assert_eq!(second, Ok(()), "a start while the heap lives is idempotent");
            assert!(
                took < AT_ONCE,
                "the idempotent start returns at once, not in {took:?}"
            );
            assert_eq!(
                state::first_start(),
                Some(started),
                "the same collector at the same address, with the size of the first start"
            );
            assert_eq!(
                state::workers_requested(),
                workers,
                "no worker was requested again"
            );
            step("an allocation and a collection after the second start");
            let other = heap::new_string(&mut ctx, b"after the second start").expect("the string");
            assert!(heap::collect(&mut ctx).expect("the collection runs"));
            let kept =
                heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec).expect("it reads");
            step("the end of the heap");
            assert_eq!(kept, b"the first life");
            assert_eq!(other.remove(&mut ctx), Status::Ok);
            end_life(&mut ctx, string);
        },
    );
}

/// AZ-0179: the edge of R1. A second R1 after R2 in one process reaches the
/// refusal and ends the process as R1 ends a start that fails: one line on
/// stderr naming the shutdown, and the status 1.
#[test]
fn r1_after_r2_is_refused_by_name_through_the_exit_of_r1() {
    let name = "r1_after_r2_is_refused_by_name_through_the_exit_of_r1";
    if std::env::var(SCENARIO).ok().as_deref() == Some(name) {
        // SAFETY: R1 and R2 are called as a program calls them, once each on
        // this thread before the second R1, which ends the process here.
        unsafe {
            let ctx = azro_rt_init(ABI_VERSION_1);
            azro_rt_shutdown(ctx);
            azro_rt_init(ABI_VERSION_1);
        }
        panic!("the second R1 returned a state");
    }
    let mut command = child_command(name, &format!("heap::tests::lifecycle::{name}"), &[]);
    let output = run_under_limit(&mut command);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(1),
        "the second R1 ends the process with the status 1\n{}",
        report(&output)
    );
    let line = format!(
        "error: azro runtime: cannot start the managed heap: internal error: the managed heap \
         failed: {REFUSAL}\n"
    );
    assert_eq!(
        stderr,
        line,
        "one line naming the shutdown\n{}",
        report(&output)
    );
    // The child is the test binary: its output carries the header of the
    // harness and not the marker of a scenario that ended.
    assert!(!stdout(&output).contains("scenario"), "{}", report(&output));
}

/// AZ-0179: the edge of R1 answers the refusal through the thread state,
/// as every failing entry of the heap does: the start that R1 makes on a
/// state is refused by name after the shutdown, and the state carries the
/// code 7 and the text of the refusal.
#[test]
fn the_r1_edge_answers_the_refusal_through_the_thread_state() {
    in_child_under_watchdog(
        "the_r1_edge_answers_the_refusal_through_the_thread_state",
        || {
            let (mut ctx, string) = first_life();
            end_life(&mut ctx, string);
            drop(ctx);
            step("the start of R1 on a new state");
            let mut late = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
            let refused = crate::start_heap(&mut late, heap::MIN_HEAP_BYTES);
            step("the checks");
            eprintln!("the start of R1 answered {refused:?}");
            assert_eq!(refused, Err(HeapError::Runtime(REFUSAL.to_owned())));
            assert_eq!(late.pending_error, err::INTERNAL);
            assert_eq!(
                late.text,
                format!("internal error: the managed heap failed: {REFUSAL}")
            );
            assert_eq!(heap::number_of_mutators(), 0, "the state was not bound");
        },
    );
}

/// AZ-0197: one bound state per thread. A second thread state bound on a
/// thread that holds one is refused by name (`HeapError::Unavailable`, the
/// code 7) and the first stays bound; the collection through the first
/// state ends, and the refused state serves nothing. Before, the second state
/// bound and the pause waited for it for ever: a thread parks one state and
/// blocks.
#[test]
fn a_second_bound_state_on_one_thread_is_refused_by_name_and_the_pause_ends() {
    in_child_under_watchdog(
        "a_second_bound_state_on_one_thread_is_refused_by_name_and_the_pause_ends",
        || {
            let (mut first, string) = first_life();
            step("the binding of a second state on the same thread");
            let mut second = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
            let refused = heap::bind(&mut second);
            step("the collection through the first state");
            let collected = heap::collect(&mut first);
            let kept = heap::with_string_bytes(&mut first, &string, <[u8]>::to_vec);
            step("the checks");
            eprintln!("the second binding answered {refused:?}");
            eprintln!("the collection answered {collected:?}");
            assert_eq!(
                refused,
                Err(HeapError::Unavailable {
                    cause: Some(ONE_BOUND_STATE_PER_THREAD)
                }),
                "the second state is refused by name"
            );
            assert_eq!(second.pending_error, err::INTERNAL);
            assert_eq!(
                second.text,
                format!("internal error: {ONE_BOUND_STATE_PER_THREAD}")
            );
            assert_eq!(heap::number_of_mutators(), 1, "the first state stays bound");
            assert_eq!(
                collected,
                Ok(true),
                "the collection through the first state ends"
            );
            assert_eq!(kept, Ok(b"the first life".to_vec()));
            assert_eq!(
                heap::new_string(&mut second, b"refused"),
                Err(HeapError::Unavailable { cause: None }),
                "the refused state serves nothing"
            );
            end_life(&mut first, string);
        },
    );
}

/// AZ-0197: a state that was unbound holds no pause, even when its thread
/// drops it: `unbind` marks its entry, the wait of the pause skips it, no
/// longer counts it, and the collection of another thread ends. An unbound
/// state serves nothing. Before, the entry stayed registered and every later
/// pause waited for it for ever.
#[test]
fn a_state_unbound_and_dropped_by_its_thread_holds_no_pause() {
    in_child_under_watchdog(
        "a_state_unbound_and_dropped_by_its_thread_holds_no_pause",
        || {
            // Another thread binds a state, unbinds it and ends: the shape
            // of a host thread after its R2 while another thread still
            // allocates.
            let other = std::thread::Builder::new()
                .name("other-thread".to_owned())
                .spawn(|| {
                    let mut ctx = bound(HEAP_BYTES);
                    let string = heap::new_string(&mut ctx, b"unbound soon").expect("the string");
                    assert_eq!(string.remove(&mut ctx), Status::Ok);
                    step("the unbinding of the state by its thread");
                    heap::unbind(&mut ctx);
                    let mutators = heap::number_of_mutators();
                    let late = heap::new_string(&mut ctx, b"after the unbinding");
                    drop(ctx);
                    (mutators, late.map(|_| ()))
                })
                .expect("the other thread starts");
            let (after_unbind, late) = other.join().expect("the other thread ends");
            step("the binding of a state on this thread");
            let mut ctx = bound(HEAP_BYTES);
            let string = heap::new_string(&mut ctx, b"collected after").expect("the string");
            step("a collection after the state of the other thread was dropped");
            let collected = heap::collect(&mut ctx);
            let kept = heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec);
            step("the checks");
            eprintln!(
                "mutators after the unbinding: {after_unbind}; an allocation through the unbound state: {late:?}"
            );
            eprintln!("the collection answered {collected:?}");
            assert_eq!(after_unbind, 0, "an unbound state is not a mutator");
            assert_eq!(
                late,
                Err(HeapError::Unavailable { cause: None }),
                "an unbound state serves nothing"
            );
            assert_eq!(collected, Ok(true), "the collection ends");
            assert_eq!(kept, Ok(b"collected after".to_vec()));
            end_life(&mut ctx, string);
        },
    );
}

/// AZ-0197: the same refusal in the process of the tests, where every test
/// that binds shares one collector on a thread of its own. The test requests
/// no pause and no shutdown: a pause there would wait for the states of the
/// tests running concurrently, and it unbinds its state, so that its entry
/// holds no pause for them.
#[test]
fn a_second_bound_state_on_one_thread_is_refused_in_the_process_of_the_tests() {
    heap::initialize(HEAP_BYTES).expect("the heap starts");
    let mut first = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    heap::bind(&mut first).expect("the first state binds");
    let mut second = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    let refused = heap::bind(&mut second);
    heap::unbind(&mut first);
    assert_eq!(
        refused,
        Err(HeapError::Unavailable {
            cause: Some(ONE_BOUND_STATE_PER_THREAD)
        }),
        "the second state is refused by name"
    );
    assert_eq!(second.pending_error, err::INTERNAL);
    assert_eq!(
        second.text,
        format!("internal error: {ONE_BOUND_STATE_PER_THREAD}")
    );
}

/// A local of a thread that records the count of mutators when it is
/// dropped, in the order of the drops: a local declared first is dropped
/// last, the state among the locals of its thread.
struct CountOnDrop(Arc<Mutex<Vec<usize>>>);
impl Drop for CountOnDrop {
    fn drop(&mut self) {
        self.0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .push(heap::number_of_mutators());
    }
}

/// AZ-0205: a thread binds a state, allocates through it and ends, dropping
/// the state without `unbind`: the drop of the state marks its entry, as an
/// unbinding marks it, among the locals of the thread and before the thread
/// ends, and a collection of another thread ends. The probes give the order
/// of the drops: the local declared after the state is dropped while the
/// state is still there (one mutator), the local declared before it is
/// dropped after the state (no mutator left). Before, the entry stayed held
/// and not parked, and the next pause waited for it for ever.
#[test]
fn a_state_dropped_unbound_by_an_ended_thread_holds_no_pause() {
    in_child_under_watchdog(
        "a_state_dropped_unbound_by_an_ended_thread_holds_no_pause",
        || {
            let drops = Arc::new(Mutex::new(Vec::new()));
            let probe = Arc::clone(&drops);
            let probe_again = Arc::clone(&drops);
            let other = std::thread::Builder::new()
                .name("other-thread".to_owned())
                .spawn(move || {
                    let _before_the_state = CountOnDrop(probe);
                    let mut ctx = bound(HEAP_BYTES);
                    let _string =
                        heap::new_string(&mut ctx, b"dropped with its state").expect("the string");
                    let _after_the_state = CountOnDrop(probe_again);
                    step("the end of the thread, its state dropped without an unbinding");
                })
                .expect("the other thread starts");
            other.join().expect("the other thread ends");
            let at_end = heap::number_of_mutators();
            let drops = drops
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .clone();
            step("the binding of a state on this thread");
            let mut ctx = bound(HEAP_BYTES);
            let string = heap::new_string(&mut ctx, b"collected after").expect("the string");
            step("a collection after the state of the other thread was dropped");
            let collected = heap::collect(&mut ctx);
            let kept = heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec);
            step("the checks");
            eprintln!(
                "mutators at the drops of the locals, in order: {drops:?}; after the thread: {at_end}"
            );
            eprintln!("the collection answered {collected:?}");
            assert_eq!(
                drops,
                [1, 0],
                "the local after the state drops first, the state marks, then the local before it"
            );
            assert_eq!(at_end, 0, "nothing holds a pause after the thread");
            assert_eq!(collected, Ok(true), "the collection ends");
            assert_eq!(kept, Ok(b"collected after".to_vec()));
            end_life(&mut ctx, string);
        },
    );
}

/// AZ-0205: the marking at the end of a thread is the drop of the value its
/// thread-local holds. A state that is never dropped (kept beyond its
/// thread) is marked when its thread ends, which binds the order of the
/// drops: the entry is still held when the last local of the thread is
/// dropped, and marked once the thread has ended; then a collection of
/// another thread ends.
#[test]
fn a_state_kept_by_its_ended_thread_is_marked_by_its_thread_local() {
    in_child_under_watchdog(
        "a_state_kept_by_its_ended_thread_is_marked_by_its_thread_local",
        || {
            let drops = Arc::new(Mutex::new(Vec::new()));
            let probe = Arc::clone(&drops);
            let other = std::thread::Builder::new()
                .name("kept-thread".to_owned())
                .spawn(move || {
                    let _last_local = CountOnDrop(probe);
                    let _ctx: &'static mut AzroThread = Box::leak(bound(HEAP_BYTES));
                    let _string =
                        heap::new_string(_ctx, b"kept with its state").expect("the string");
                    step("the end of the thread of a kept state");
                })
                .expect("the other thread starts");
            other.join().expect("the other thread ends");
            let at_end = heap::number_of_mutators();
            let drops = drops
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .clone();
            step("the binding of a state on this thread");
            let mut ctx = bound(HEAP_BYTES);
            let string = heap::new_string(&mut ctx, b"collected after").expect("the string");
            step("a collection after the thread of the kept state ended");
            let collected = heap::collect(&mut ctx);
            let kept = heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec);
            step("the checks");
            eprintln!(
                "mutators at the drop of the last local: {drops:?}; after the thread: {at_end}"
            );
            eprintln!("the collection answered {collected:?}");
            assert_eq!(
                drops,
                [1],
                "the entry is still held when the locals of the thread are dropped"
            );
            assert_eq!(
                at_end, 0,
                "marked when the thread ended, by the drop of the value its thread-local holds"
            );
            assert_eq!(collected, Ok(true), "the collection ends");
            assert_eq!(kept, Ok(b"collected after".to_vec()));
            end_life(&mut ctx, string);
        },
    );
}

/// AZ-0206: a state that was unbound is refused a rebinding by its real
/// cause, never by the text of a state bound twice, and its mutator context
/// is gone from it; the thread binds a new state, and the pause ends. The
/// ABI invalidates a thread state at R2.
#[test]
fn a_state_unbound_is_refused_a_rebinding_by_its_real_cause() {
    in_child_under_watchdog(
        "a_state_unbound_is_refused_a_rebinding_by_its_real_cause",
        || {
            let (mut ctx, string) = first_life();
            step("the unbinding of the state");
            assert_eq!(string.remove(&mut ctx), Status::Ok);
            heap::unbind(&mut ctx);
            step("the rebinding of the unbound state");
            let refused = heap::bind(&mut ctx);
            step("a new state on the same thread");
            let mut fresh = bound(heap::MIN_HEAP_BYTES);
            let collected = heap::collect(&mut fresh);
            step("the checks");
            eprintln!("the rebinding of the unbound state answered {refused:?}");
            assert_eq!(
                refused,
                Err(HeapError::Unavailable {
                    cause: Some(UNBOUND_STATE)
                }),
                "the unbound state is refused by its real cause"
            );
            assert_eq!(ctx.pending_error, err::INTERNAL);
            assert_eq!(ctx.text, format!("internal error: {UNBOUND_STATE}"));
            assert!(
                ctx.mutator_mut().is_none(),
                "the mutator context is off the unbound state"
            );
            assert_eq!(heap::number_of_mutators(), 1, "the new state alone");
            assert_eq!(collected, Ok(true), "the pause ends");
            let string = kept_string(&mut fresh);
            end_life(&mut fresh, string);
            heap::shutdown().expect("the workers stop");
        },
    );
}

/// A string rooted by `ctx`, for the end of a life of the heap.
fn kept_string(ctx: &mut AzroThread) -> Rooted<ManagedString> {
    heap::new_string(ctx, b"the life of the heap").expect("the string")
}

/// The environment variables of the variants of a scenario of the pause: the
/// size of the heap in bytes, and how the second thread leaves its bound
/// state during the pause.
const PAUSE_BYTES_ENV: &str = "AZRO_LIFECYCLE_PAUSE_BYTES";
const LEAVE_ENV: &str = "AZRO_LIFECYCLE_LEAVE";

/// The second thread unbinds its state (R2).
const UNBINDS: &str = "unbinds";
/// The second thread ends, its state dropped among its locals.
const DROPS: &str = "drops";
/// The second thread ends, its state kept beyond the thread (AZ-0205).
const KEEPS: &str = "keeps";

/// What the second thread of the scenario gives the collection of the first
/// thread before it leaves its state: the worker that collects reaches its
/// wait for the second thread in far less, and the collection cannot end
/// before that thread parks or leaves.
const PAUSE_BEGINS: Duration = Duration::from_millis(300);

/// AZ-0215: a second thread that binds a state, allocates through it and
/// leaves it — unbinds it, or ends its thread with the state dropped or kept
/// — while the collection of another thread waits for it. The mark of the
/// entry wakes the worker that waited for it, and a thread that unbinds
/// during the pause parks first, so the collection ends at every heap size.
/// Before, the mark never woke the worker and the collection never ended, at
/// any heap size; the unbind also destroyed its mutator during the pause.
#[test]
fn a_state_left_during_a_pause_holds_no_collection() {
    let variants = [
        (heap::MIN_HEAP_BYTES, UNBINDS),
        (512 * 1024, UNBINDS),
        (1024 * 1024, UNBINDS),
        (HEAP_BYTES, UNBINDS),
        (heap::MIN_HEAP_BYTES, DROPS),
        (HEAP_BYTES, DROPS),
        (heap::MIN_HEAP_BYTES, KEEPS),
        (HEAP_BYTES, KEEPS),
    ];
    for (bytes, leave) in variants {
        let text = bytes.to_string();
        in_child_under_watchdog_with(
            "a_state_left_during_a_pause_holds_no_collection",
            &[(PAUSE_BYTES_ENV, text.as_str()), (LEAVE_ENV, leave)],
            leave_during_the_pause,
        );
    }
}

/// The scenario of a state left during a pause: the second thread binds a
/// state and allocates through it, then the first thread collects, and while
/// the worker of the collection waits for the second thread that thread
/// leaves its state the way its environment names.
fn leave_during_the_pause() {
    let bytes: usize = std::env::var(PAUSE_BYTES_ENV)
        .expect("the heap size of the variant")
        .parse()
        .expect("a number of bytes");
    let leave = std::env::var(LEAVE_ENV).expect("the way the second thread leaves its state");
    let leave_of_the_thread = leave.clone();
    let bound_state = Arc::new(AtomicBool::new(false));
    let collecting = Arc::new(AtomicBool::new(false));
    let bound_here = Arc::clone(&bound_state);
    let collecting_here = Arc::clone(&collecting);
    let second = std::thread::Builder::new()
        .name("second-thread".to_owned())
        .spawn(move || {
            let mut ctx = bound(bytes);
            let string = heap::new_string(&mut ctx, b"left during the pause").expect("the string");
            bound_here.store(true, Ordering::SeqCst);
            while !collecting_here.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            std::thread::sleep(PAUSE_BEGINS);
            step("the second thread leaves its state during the pause");
            match leave_of_the_thread.as_str() {
                // The thread ends: the root, then the state, are dropped.
                DROPS => {}
                KEEPS => {
                    let _kept: &'static mut AzroThread = Box::leak(ctx);
                }
                _ => {
                    assert_eq!(string.remove(&mut ctx), Status::Ok);
                    heap::unbind(&mut ctx);
                }
            }
            step("the second thread left its state");
        })
        .expect("the second thread starts");
    while !bound_state.load(Ordering::SeqCst) {
        std::thread::sleep(Duration::from_millis(1));
    }
    step("the binding of a state on this thread");
    let mut ctx = bound(bytes);
    let string = heap::new_string(&mut ctx, b"collected at last").expect("the string");
    step("the collection during which the second thread leaves its state");
    collecting.store(true, Ordering::SeqCst);
    let collected = heap::collect(&mut ctx);
    let kept = heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec);
    second.join().expect("the second thread ends");
    step("the checks");
    eprintln!("the collection answered {collected:?} at {bytes} bytes, the second thread {leave}");
    assert_eq!(collected, Ok(true), "the collection ends");
    assert_eq!(kept, Ok(b"collected at last".to_vec()));
    assert_eq!(
        heap::number_of_mutators(),
        1,
        "the state of the first thread alone is held"
    );
    end_life(&mut ctx, string);
}

/// AZ-0215: an unbind during a pause parks first. The second thread binds a
/// state, allocates through it, and unbinds once the worker of the collection
/// of the first thread announced the pause: its `unbind` returns after a
/// pause ended, never during it, and the collection ends. Without the parking
/// the unbind would return at once, and destroy its mutator during the pause.
#[test]
fn an_unbind_during_a_pause_parks_until_the_pause_ends() {
    in_child_under_watchdog(
        "an_unbind_during_a_pause_parks_until_the_pause_ends",
        || {
            let bound_state = Arc::new(AtomicBool::new(false));
            let collecting = Arc::new(AtomicBool::new(false));
            let bound_here = Arc::clone(&bound_state);
            let collecting_here = Arc::clone(&collecting);
            let second = std::thread::Builder::new()
                .name("second-thread".to_owned())
                .spawn(move || {
                    let mut ctx = bound(HEAP_BYTES);
                    let string = heap::new_string(&mut ctx, b"unbound during the pause")
                        .expect("the string");
                    bound_here.store(true, Ordering::SeqCst);
                    while !collecting_here.load(Ordering::SeqCst) {
                        std::thread::sleep(Duration::from_millis(1));
                    }
                    step("the second thread waits for the pause of the collection");
                    while !state::pause_in_progress() {
                        std::thread::sleep(Duration::from_millis(1));
                    }
                    step("the unbinding of the second thread during the pause");
                    assert_eq!(string.remove(&mut ctx), Status::Ok);
                    let began = Instant::now();
                    heap::unbind(&mut ctx);
                    let returned = Instant::now();
                    step("the second thread is unbound: its checks");
                    let ended = state::resumes();
                    assert!(
                        ended.iter().any(|ended| (began..=returned).contains(ended)),
                        "the unbind returns after a pause ended: it began at {began:?} and \
                     returned at {returned:?}; the pauses ended at {ended:?}"
                    );
                })
                .expect("the second thread starts");
            while !bound_state.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            step("the binding of a state on this thread");
            let mut ctx = bound(HEAP_BYTES);
            let string =
                heap::new_string(&mut ctx, b"collected during the unbinding").expect("the string");
            step("the collection during which the second thread unbinds");
            collecting.store(true, Ordering::SeqCst);
            let collected = heap::collect(&mut ctx);
            let kept = heap::with_string_bytes(&mut ctx, &string, <[u8]>::to_vec);
            second
                .join()
                .expect("the second thread ends, its unbind returned");
            step("the checks");
            eprintln!("the collection answered {collected:?}");
            assert_eq!(collected, Ok(true), "the collection ends");
            assert_eq!(kept, Ok(b"collected during the unbinding".to_vec()));
            assert_eq!(
                heap::number_of_mutators(),
                1,
                "the state of the first thread alone is held"
            );
            end_life(&mut ctx, string);
        },
    )
}
