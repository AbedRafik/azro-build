//! The process-wide state of the managed heap: the MMTk instance, the bound
//! mutator threads and their parking, and the GC worker threads.
//!
//! One process holds one MMTk instance: MMTk keeps process-wide state of its
//! own (the map of its spaces), so the instance is created once, by the first
//! R1, and lives until the process ends. [`shutdown`] stops the GC workers and
//! joins them under a watchdog; from then on every entry refuses, and a start
//! is refused at once by name: the heap of a process starts once, for MMTk
//! cannot start its worker group a second time (`WorkerGroup::initial_spawn`
//! panics on a group that has already spawned).
//!
//! One thread holds one bound state (AZ-0197): a thread parks one state and
//! blocks for the pause, so a second state of the same thread could never
//! park, and a state that was unbound is skipped by every pause. [`bind`]
//! refuses a second state on a thread by name, [`unbind`] marks its entry,
//! and the wait reads the registry through one predicate, [`Bound::unparked`].
//!
//! A thread that ends marks the entry of its state the same way (AZ-0205):
//! the value its thread-local holds is dropped when the thread ends, after
//! the locals of the thread, the state among them, and its [`Held::drop`]
//! marks the entry by the registry, never through the state, which may be
//! freed already. A bound state that is dropped unbinds itself before that
//! ([`AzroThread::drop`]), so its buffers reach the collector; a state that
//! is never dropped is marked by its thread alone.
//!
//! An unbinding during a pause parks first (AZ-0215): a thread that unbinds
//! its state while a pause is in progress yields it as every mutator does, the
//! mutator context on the state, and destroys the context once the pause
//! ended, for MMTk does not expect a mutator to be destroyed during a pause.
//! The pause is announced where the GC worker begins to wait for the mutators
//! ([`wait_all_mutators_parked`]) and ends where it resumes them
//! ([`unpark_all_mutators`]); MMTk keeps no flag of it. The mark of an entry
//! wakes the worker that waited for it ([`release`]).
//!
//! A mutator thread is known to MMTk by an opaque thread pointer, which for
//! Azro is the address of the thread state: the mutator context hangs off the
//! state (rule M6), and so does the root structure the collector scans.

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock};
use std::time::{Duration, Instant};

use mmtk::util::Address;
use mmtk::util::opaque_pointer::{OpaquePointer, VMMutatorThread, VMThread, VMWorkerThread};
use mmtk::util::options::{GCTriggerSelector, PlanSelector};
use mmtk::vm::GCThreadContext;
use mmtk::{MMTK, MMTKBuilder, Mutator, memory_manager};

use super::HeapError;
use super::binding::{AzroSlot, AzroVM};
use crate::AzroThread;

/// How long shutdown waits for the GC workers to stop before it fails.
pub(crate) const SHUTDOWN_WATCHDOG: Duration = Duration::from_secs(10);

/// The text of the refusal of a start after the shutdown (AZ-0179).
const SHUT_DOWN_REFUSAL: &str = "the heap of the process was shut down and starts once";

/// The cause of the refusal of a second bound state on a thread (AZ-0197).
const ONE_BOUND_STATE_PER_THREAD: &str =
    "a thread holds a bound state already: one bound state per thread";

/// One thread state bound to the heap, as the registry keeps it. Its key is
/// the address of the state and the number of its binding: an address can be
/// that of a later state, the number never names two bindings (AZ-0205).
struct Bound {
    /// The address of the state, which MMTk knows the mutator thread by.
    address: usize,
    /// The number of the binding, from [`bind`].
    serial: u64,
    /// Whether the thread is parked in a pause.
    parked: bool,
    /// Whether its thread still holds this state bound: [`unbind`] clears it,
    /// and a pause skips the entry from then on (AZ-0197, AZ-0205).
    held: bool,
}

impl Bound {
    /// Whether a pause waits for this entry: its thread holds its state bound
    /// and is not parked. An unbound state holds no pause.
    fn unparked(&self) -> bool {
        self.held && !self.parked
    }

    /// Whether this is the entry of the binding `key`.
    fn names(&self, key: Binding) -> bool {
        self.address == key.address && self.serial == key.serial
    }
}

/// The bound mutator threads and whether each is parked in a pause.
struct Mutators {
    /// The bound thread states, in order of binding. An entry stays until the
    /// workers have joined ([`shutdown`]); [`unbind`] marks it unheld.
    threads: Vec<Bound>,
    /// Whether a pause is in progress: set where a GC worker begins to wait
    /// for the mutators ([`wait_all_mutators_parked`]) and cleared where it
    /// resumes them ([`unpark_all_mutators`]), under this mutex, so that a
    /// thread which reads it and parks ([`park_through_pause`]) cannot miss
    /// the resume.
    pausing: bool,
}

/// The GC worker threads that have not exited yet.
struct Workers {
    live: usize,
}

/// The state of the heap of the process. Every field is lock-free or behind
/// a mutex because MMTk calls the binding from its worker threads while the
/// mutator runs.
struct HeapState {
    /// The size the heap was initialised with, or the message of the failure.
    initialised: OnceLock<Result<usize, String>>,
    mmtk: OnceLock<&'static MMTK<AzroVM>>,
    mutators: Mutex<Mutators>,
    /// Signals a change of the parking state of a mutator.
    parked: Condvar,
    workers: Mutex<Workers>,
    /// Signals the exit of a GC worker.
    exited: Condvar,
    worker_ids: AtomicUsize,
    /// The message of a GC worker that could not start or was requested too
    /// early; `initialize` reports it.
    failure: Mutex<Option<String>>,
    /// Set by `shutdown` when it tells the collector to stop. Lock-free, so
    /// that a start after the shutdown is refused before any lock, join or
    /// collection (AZ-0179).
    shut_down: AtomicBool,
    /// The number of the next binding; each binding takes one.
    bindings: AtomicU64,
}

static STATE: HeapState = HeapState {
    initialised: OnceLock::new(),
    mmtk: OnceLock::new(),
    mutators: Mutex::new(Mutators {
        threads: Vec::new(),
        pausing: false,
    }),
    parked: Condvar::new(),
    workers: Mutex::new(Workers { live: 0 }),
    exited: Condvar::new(),
    worker_ids: AtomicUsize::new(1),
    failure: Mutex::new(None),
    shut_down: AtomicBool::new(false),
    bindings: AtomicU64::new(0),
};

/// The environment variable of the test hook of the heap: when it is set to
/// a value other than `0`, every allocation is preceded by a forced
/// collection. The runtime reads it once, at the first initialisation, and
/// writes nothing: the error stream of a program stays that of the contract.
pub const COLLECT_BEFORE_ALLOC_ENV: &str = "AZRO_HEAP_COLLECT_BEFORE_ALLOC";

/// Whether the test hook is on: a collection before every allocation.
static COLLECT_BEFORE_ALLOC: AtomicBool = AtomicBool::new(false);

/// The environment variable of the report of the collections: when it is set
/// to a value other than `0`, the runtime prints one line with the number of
/// collections of the process after the output of the program (R66). Read
/// once, at the first initialisation, like the test hook.
pub const REPORT_COLLECTIONS_ENV: &str = "AZRO_HEAP_REPORT_COLLECTIONS";

/// Whether the report of the collections was asked.
static REPORT_COLLECTIONS: AtomicBool = AtomicBool::new(false);

/// The number of collections the process has run: one unit per pause that
/// ended ([`unpark_all_mutators`]), which the coordinator of MMTk calls once
/// per collection.
static COLLECTIONS: AtomicU64 = AtomicU64::new(0);

/// The number of collections the managed heap of the process has run.
pub fn collection_count() -> u64 {
    COLLECTIONS.load(Ordering::Relaxed)
}

/// Whether the runtime reports the collections of the process at its end
/// (see [`REPORT_COLLECTIONS_ENV`]).
pub fn report_collections() -> bool {
    REPORT_COLLECTIONS.load(Ordering::Relaxed)
}

/// Whether an allocation ever succeeded in the Immix space of the plan, which
/// is so from the first allocation of the process on (`imp::prime_immix_chunk_map`).
/// MMTk cannot schedule a pause over an empty chunk map: it iterates the map
/// with a step of zero (`ChunkMap::generate_tasks_batched`) and the GC worker
/// panics. A collection the runtime requests before the first allocation is
/// answered without a pause.
static EVER_ALLOCATED_IMMIX: AtomicBool = AtomicBool::new(false);

/// Records that an allocation succeeded: `immix` says whether it went to the
/// Immix space.
pub(crate) fn note_allocation(immix: bool) {
    if immix {
        EVER_ALLOCATED_IMMIX.store(true, Ordering::Relaxed);
    }
}

/// Whether an allocation ever succeeded in the Immix space.
pub(crate) fn ever_allocated_immix() -> bool {
    EVER_ALLOCATED_IMMIX.load(Ordering::Relaxed)
}

/// Whether every allocation is preceded by a forced collection (the test
/// hook of the heap, see [`COLLECT_BEFORE_ALLOC_ENV`]).
pub fn collect_before_alloc() -> bool {
    COLLECT_BEFORE_ALLOC.load(Ordering::Relaxed)
}

thread_local! {
    /// The binding this thread holds ([`Held`]): the key of the entry of its
    /// state in the registry, or no binding. Set by `bind`, cleared by
    /// `unbind`; dropped when the thread ends, which marks the entry.
    static HELD: Held = const { Held(Cell::new(Binding::NONE)) };
    /// Set when MMTk reports an allocation it could not satisfy on this
    /// thread, so that the entry which asked can tell it from a refusal.
    static OUT_OF_MEMORY: Cell<bool> = const { Cell::new(false) };
    /// Set between the return of an allocation and the first rooting of the
    /// object it returned: the birth rule forbids a pause in that interval.
    static UNROOTED_BIRTH: Cell<bool> = const { Cell::new(false) };
}

/// The key of an entry of the registry: the address of the state and the
/// number of its binding.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Binding {
    address: usize,
    serial: u64,
}

impl Binding {
    /// No binding.
    const NONE: Self = Self {
        address: 0,
        serial: 0,
    };
}

/// The value a thread holds in its thread-local: the binding it holds, and a
/// drop that marks the entry of that binding when the thread ends (AZ-0205).
struct Held(Cell<Binding>);

impl Drop for Held {
    /// The thread ends with its binding held: its entry is marked as
    /// [`unbind`] marks it, so that a state dropped without an unbinding, or
    /// never dropped, holds no pause. The mark goes through the registry
    /// alone: the state is dropped before this runs, among the locals of the
    /// thread, and it may be freed. An entry is parked (its thread is
    /// blocked), unheld (skipped), or held and not parked (the worker waits
    /// for it and never visits it), so the worker never reaches a freed state.
    fn drop(&mut self) {
        let key = self.0.get();
        if key != Binding::NONE {
            release(key);
        }
    }
}

/// Marks the entry of the binding `key` unheld, as [`unbind`] does and as the
/// end of a thread does ([`Held::drop`]): from then on no pause waits for the
/// state, [`bound_mutators`] and [`number_of_mutators`] skip it, and
/// [`is_mutator`] answers false for it. The mark wakes a worker that waits for
/// the entry (AZ-0215): one function marks, one place notifies.
fn release(key: Binding) {
    let mut mutators = lock(&STATE.mutators);
    let Some(entry) = mutators.threads.iter_mut().find(|entry| entry.names(key)) else {
        return;
    };
    entry.held = false;
    STATE.parked.notify_all();
}

/// The collector of the process, or the error of an entry that cannot be
/// served: the heap was never initialised, or it is shut down.
pub(crate) fn mmtk() -> Result<&'static MMTK<AzroVM>, HeapError> {
    if STATE.shut_down.load(Ordering::Acquire) {
        return Err(HeapError::Unavailable { cause: None });
    }
    STATE
        .mmtk
        .get()
        .copied()
        .ok_or(HeapError::Unavailable { cause: None })
}

/// Creates the MMTk instance of the process with the plan LXR and a heap of
/// `heap_bytes`, and starts its GC workers. The first call creates it; a call
/// while the heap lives is idempotent: it finds the outcome of the first
/// start and leaves the heap and its size alone. The heap size is fixed
/// deliberately: MMTk triggers a collection when the reserved pages reach it,
/// and an allocation the heap cannot hold is the error 15, never a request for
/// more memory.
///
/// The heap of a process starts once (AZ-0179): a start after the shutdown
/// is refused at once, by name, before any lock, join or collection. Before,
/// such a start answered `Ok`, as if the heap were alive, and only the
/// binding that followed refused, blaming the thread.
///
/// A size below [`super::MIN_HEAP_BYTES`] is refused before anything is
/// created, and the refusal leaves the heap uninitialised: the plan at the
/// pinned revision never ends a pause on such a heap for some workloads,
/// which no caller could recover from (RTMEM-17, finding F3; RTMEM-18, F1).
pub(crate) fn initialize(heap_bytes: usize) -> Result<(), HeapError> {
    if STATE.shut_down.load(Ordering::Acquire) {
        return Err(HeapError::Runtime(SHUT_DOWN_REFUSAL.to_owned()));
    }
    if heap_bytes < super::MIN_HEAP_BYTES {
        return Err(HeapError::HeapTooSmall {
            requested: heap_bytes,
            minimum: super::MIN_HEAP_BYTES,
        });
    }
    let outcome = STATE.initialised.get_or_init(|| {
        COLLECT_BEFORE_ALLOC.store(
            std::env::var_os(COLLECT_BEFORE_ALLOC_ENV).is_some_and(|value| value != "0"),
            Ordering::Relaxed,
        );
        REPORT_COLLECTIONS.store(
            std::env::var_os(REPORT_COLLECTIONS_ENV).is_some_and(|value| value != "0"),
            Ordering::Relaxed,
        );
        let mut builder = MMTKBuilder::new_no_env_vars();
        builder.options.plan.set(PlanSelector::LXR);
        builder
            .options
            .gc_trigger
            .set(GCTriggerSelector::FixedHeapSize(heap_bytes));
        let mmtk = Box::leak(memory_manager::mmtk_init::<AzroVM>(&builder));
        crate::start_trace::mark("mmtk_init done");
        STATE
            .mmtk
            .set(mmtk)
            .map_err(|_| "the collector was initialised twice".to_owned())?;
        // The workers start through `spawn_gc_thread`, which records a
        // thread it could not start. The collection is initialised once:
        // a second `initialize_collection` would panic in MMTk, and this
        // closure never runs again.
        memory_manager::initialize_collection(mmtk, VMThread::UNINITIALIZED);
        crate::start_trace::mark("initialize_collection done");
        match lock(&STATE.failure).clone() {
            Some(message) => Err(message),
            None => Ok(heap_bytes),
        }
    });
    outcome.clone().map(|_| ()).map_err(HeapError::Runtime)
}

/// Binds `ctx` as a mutator of the heap: the thread state must not move until
/// [`unbind`] on the same thread, since MMTk knows the thread by its address.
///
/// One bound state per thread (AZ-0197): a thread parks one state and blocks
/// for the pause, so a second state of the same thread could never park and
/// every pause would wait for it for ever. A thread that holds a bound state
/// already is refused a second one, by name, before anything is created; the
/// first state stays bound.
pub(crate) fn bind(ctx: &mut AzroThread) -> Result<(), HeapError> {
    let mmtk = mmtk()?;
    if held_state() != Binding::NONE {
        return Err(HeapError::Unavailable {
            cause: Some(ONE_BOUND_STATE_PER_THREAD),
        });
    }
    let tls = tls_of(ctx);
    let key = Binding {
        address: tls.0.0.to_address().as_usize(),
        serial: STATE.bindings.fetch_add(1, Ordering::Relaxed),
    };
    let mutator = memory_manager::bind_mutator(mmtk, tls);
    crate::start_trace::mark("bind_mutator done");
    ctx.set_mutator(mutator);
    lock(&STATE.mutators).threads.push(Bound {
        address: key.address,
        serial: key.serial,
        parked: false,
        held: true,
    });
    HELD.with(|held| held.0.set(key));
    Ok(())
}

/// Ends the mutator of `ctx`: the mutator context is taken off the state and
/// destroyed, its buffers flushed into the collector, and its entry is marked
/// unheld (AZ-0197): a pause no longer waits for the state and no longer
/// counts it, and the state serves nothing more ([`is_bound_here`]) nor binds
/// again (AZ-0206: [`AzroThread::take_mutator`]). The entry stays until the
/// workers have joined ([`shutdown`]), so that a worker that took its address
/// still reaches a live state. The unbinding of a state that is not bound
/// does nothing.
///
/// An unbinding during a pause parks first (AZ-0215): the thread yields its
/// state for the pause, the mutator context on it, and takes the context only
/// once the pause ended ([`park_through_pause`]), so no pause visits a state
/// whose context is gone.
pub(crate) fn unbind(ctx: &mut AzroThread) {
    if ctx.mutator_mut().is_none() {
        return;
    }
    park_through_pause();
    let Some(mut mutator) = ctx.take_mutator() else {
        return;
    };
    memory_manager::destroy_mutator(&mut *mutator);
    drop(mutator);
    let held = held_state();
    let address = Address::from_ref(ctx).as_usize();
    let key = lock(&STATE.mutators)
        .threads
        .iter()
        .find(|entry| entry.held && entry.address == address)
        .map(|entry| Binding {
            address: entry.address,
            serial: entry.serial,
        });
    if held.address == address {
        release(held);
        HELD.with(|held| held.0.set(Binding::NONE));
    } else if let Some(key) = key {
        // Unbound from a thread other than the one that bound it: the entry
        // held at the address of the state.
        release(key);
    }
}

/// Parks the calling thread for as long as a pause is in progress (AZ-0215).
/// A thread that unbinds while a GC worker waits for the mutators, or after
/// they yielded, is a mutator like the others: it yields its state, the
/// mutator context on it, and the pause scans and flushes it; it goes on once
/// the pause ended, and destroys its context then. MMTk does not expect a
/// mutator to be created or destroyed during a pause (`destroy_mutator`). A
/// thread that holds no binding — the state it unbinds is that of another
/// thread — waits for the end of the pause instead. With no pause in progress
/// the thread returns at once.
fn park_through_pause() {
    let key = held_state();
    let mut mutators = lock(&STATE.mutators);
    while mutators.pausing {
        if key != Binding::NONE && mutators.threads.iter().any(|entry| entry.names(key)) {
            mutators = park_entry(mutators, key);
        } else {
            mutators = STATE
                .parked
                .wait_while(mutators, |mutators| mutators.pausing)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }
}

/// The binding this thread holds, or [`Binding::NONE`].
fn held_state() -> Binding {
    HELD.with(|held| held.0.get())
}

/// Whether `ctx` is the state its thread holds bound: the entries serve a
/// state only then. A state that was unbound is no longer a mutator, and no
/// pause waits for its thread, so nothing of the heap may run on it again
/// (AZ-0197).
pub(crate) fn is_bound_here(ctx: &AzroThread) -> bool {
    held_state().address == Address::from_ref(ctx).as_usize()
}

/// Stops the GC workers and joins them, under [`SHUTDOWN_WATCHDOG`]. The
/// heap is shut down from the call, whatever the join answers: every entry
/// refuses from it and a start is refused at once. After a failure the heap is
/// left as it is: a worker that did not stop may still reach the mutators, so
/// nothing is freed.
pub(crate) fn shutdown() -> Result<(), HeapError> {
    let Some(mmtk) = STATE.mmtk.get().copied() else {
        return Ok(());
    };
    STATE.shut_down.store(true, Ordering::Release);
    memory_manager::mmtk_shutdown(mmtk);
    let deadline = Instant::now() + SHUTDOWN_WATCHDOG;
    let mut workers = lock(&STATE.workers);
    while workers.live > 0 {
        let now = Instant::now();
        if now >= deadline {
            return Err(HeapError::Runtime(format!(
                "a GC worker did not stop within {} ms",
                SHUTDOWN_WATCHDOG.as_millis()
            )));
        }
        let (guard, _) = STATE
            .exited
            .wait_timeout(workers, deadline - now)
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        workers = guard;
    }
    drop(workers);
    lock(&STATE.mutators).threads.clear();
    Ok(())
}

/// For the tests: the collector of the first start and the size it fixed, or
/// `None` before a start succeeded. A start that answers `Ok` leaves both as
/// they are.
#[cfg(test)]
pub(crate) fn first_start() -> Option<(usize, usize)> {
    let size = STATE.initialised.get()?.clone().ok()?;
    let mmtk = STATE.mmtk.get().copied()?;
    Some((mmtk as *const MMTK<AzroVM> as usize, size))
}

/// For the tests: how many GC worker threads were requested in the process.
/// A start that created a collector requests more; the idempotent start
/// requests none.
#[cfg(test)]
pub(crate) fn workers_requested() -> usize {
    STATE.worker_ids.load(Ordering::Relaxed) - 1
}

/// The largest object the Immix allocator of the plan serves; a larger one
/// goes to the large-object space (the plan's `max_non_los_default_alloc_bytes`,
/// 16 KiB for LXR). Zero before the collector exists.
pub(crate) fn max_immix_object_bytes() -> usize {
    STATE.mmtk.get().copied().map_or(0, |mmtk| {
        mmtk.get_plan()
            .constraints()
            .max_non_los_default_alloc_bytes
    })
}

/// The opaque pointer MMTk knows a thread by: the address of its state.
pub(crate) fn tls_of(ctx: &mut AzroThread) -> VMMutatorThread {
    VMMutatorThread(VMThread(OpaquePointer::from_mut_ptr(ctx)))
}

/// The reference slots of the live root slots of the mutator thread `tls`: the
/// addresses of the words the handles name. The collector rewrites a slot in
/// place when the object it names moves.
pub(crate) fn root_slots(tls: VMMutatorThread) -> Vec<AzroSlot> {
    // SAFETY: `tls` is the address of a thread state that is bound, hence
    // alive and not moved (the binding contract), and the thread is parked or
    // the one calling, so its root structure is not being changed.
    let ctx = unsafe { &*ctx_of(tls.0) };
    ctx.roots()
        .live_slot_addresses()
        .map(|address| AzroSlot::from_address(Address::from_mut_ptr(address)))
        .collect()
}

/// Whether the thread `tls` holds its state bound as a mutator: a state
/// that was unbound is not a mutator any more (AZ-0197).
pub(crate) fn is_mutator(tls: VMThread) -> bool {
    let address = tls.0.to_address().as_usize();
    lock(&STATE.mutators)
        .threads
        .iter()
        .any(|entry| entry.held && entry.address == address)
}

/// The mutator threads that hold their state bound at the call, in order of
/// binding.
pub(crate) fn bound_mutators() -> Vec<VMMutatorThread> {
    lock(&STATE.mutators)
        .threads
        .iter()
        .filter(|entry| entry.held)
        .map(|entry| {
            VMMutatorThread(VMThread(OpaquePointer::from_address(
                // SAFETY: any integer is a valid address value for a thread token.
                unsafe { Address::from_usize(entry.address) },
            )))
        })
        .collect()
}

/// The number of thread states held bound to the heap.
pub fn number_of_mutators() -> usize {
    lock(&STATE.mutators)
        .threads
        .iter()
        .filter(|entry| entry.held)
        .count()
}

/// The mutator context of a bound thread.
pub(crate) fn mutator_of(tls: VMMutatorThread) -> &'static mut Mutator<AzroVM> {
    // SAFETY: the thread is bound, so its state is alive and unmoved, and it
    // holds its mutator context until R2; a thread that unbinds during a pause
    // parks first and takes its context only after the pause (AZ-0215), so
    // every state a pause visits holds its context, and no other caller
    // obtains the same context.
    let ctx = unsafe { &mut *ctx_of(tls.0) };
    ctx.mutator_mut()
        .expect("a bound thread holds its mutator context")
}

fn ctx_of(tls: VMThread) -> *mut AzroThread {
    tls.0.as_mut_ptr()
}

/// Blocks the calling thread (a GC worker) until every bound mutator is
/// parked, and announces the pause from here until [`unpark_all_mutators`]:
/// a thread that unbinds meanwhile parks first (AZ-0215). A state that was
/// unbound holds no pause (AZ-0197): the wait skips it, and the mark of its
/// entry wakes the wait ([`release`]). A thread with no bound mutator returns
/// at once.
pub(crate) fn wait_all_mutators_parked() {
    let mut mutators = lock(&STATE.mutators);
    mutators.pausing = true;
    if mutators.threads.iter().all(|entry| !entry.unparked()) {
        return;
    }
    let _parked = STATE
        .parked
        .wait_while(mutators, |mutators| {
            mutators.threads.iter().any(Bound::unparked)
        })
        .unwrap_or_else(|poisoned| poisoned.into_inner());
}

/// Parks the calling mutator until the pause is over: the entry parked is the
/// one of the binding its thread holds. A thread MMTk asked to park that
/// holds no binding — never bound, or unbound — returns at once: nothing
/// waits for it, and parking it would never end.
pub(crate) fn park_mutator() {
    let key = held_state();
    if key == Binding::NONE {
        return;
    }
    let mutators = lock(&STATE.mutators);
    if mutators.threads.iter().any(|entry| entry.names(key)) {
        let _resumed = park_entry(mutators, key);
    }
}

/// Parks the entry of `key`, wakes the worker that waits for it, and blocks
/// the calling thread until [`unpark_all_mutators`] resumes it; `mutators` is
/// the registry, locked, for the whole call.
fn park_entry(mut mutators: MutexGuard<'_, Mutators>, key: Binding) -> MutexGuard<'_, Mutators> {
    let Some(entry) = mutators.threads.iter_mut().find(|entry| entry.names(key)) else {
        return mutators;
    };
    entry.parked = true;
    STATE.parked.notify_all();
    STATE
        .parked
        .wait_while(mutators, |mutators| {
            mutators
                .threads
                .iter()
                .any(|entry| entry.names(key) && entry.parked)
        })
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Resumes every parked mutator: the end of a pause. The announcement of the
/// pause ends here, before the wake-up, so that a thread it resumed finds no
/// pause in progress (AZ-0215).
pub(crate) fn unpark_all_mutators() {
    let mut mutators = lock(&STATE.mutators);
    for entry in &mut mutators.threads {
        entry.parked = false;
    }
    mutators.pausing = false;
    COLLECTIONS.fetch_add(1, Ordering::Relaxed);
    #[cfg(test)]
    lock(&RESUMES).push(Instant::now());
    STATE.parked.notify_all();
}

/// For the tests: the instants at which the pauses of the process ended
/// ([`unpark_all_mutators`]).
#[cfg(test)]
static RESUMES: Mutex<Vec<Instant>> = Mutex::new(Vec::new());

/// For the tests: whether a pause is in progress, announced by a GC worker
/// and not ended yet.
#[cfg(test)]
pub(crate) fn pause_in_progress() -> bool {
    lock(&STATE.mutators).pausing
}

/// For the tests: the instants at which the pauses of the process ended.
#[cfg(test)]
pub(crate) fn resumes() -> Vec<Instant> {
    lock(&RESUMES).clone()
}

/// Starts a GC worker on a thread of its own. A panic in a worker would leave
/// every mutator parked for ever and the program hanging: the worker ends the
/// process instead, with a line that says why.
pub(crate) fn spawn_worker(context: GCThreadContext<AzroVM>) {
    let Some(mmtk) = STATE.mmtk.get().copied() else {
        record_failure("a GC worker was requested before the collector existed");
        return;
    };
    let id = STATE.worker_ids.fetch_add(1, Ordering::Relaxed);
    lock(&STATE.workers).live += 1;
    let spawned = std::thread::Builder::new()
        .name("mmtk-gc-worker".to_owned())
        .spawn(move || {
            let tls = VMWorkerThread(VMThread(OpaquePointer::from_address(
                // SAFETY: any integer is a valid address value for a thread token.
                unsafe { Address::from_usize(id) },
            )));
            let GCThreadContext::Worker(worker) = context;
            let run = || memory_manager::start_worker(mmtk, tls, worker);
            let outcome = catch_unwind(AssertUnwindSafe(run));
            worker_exited();
            if outcome.is_err() {
                crate::write_stderr_line(
                    "error: azro runtime: a GC worker of the managed heap panicked; aborting\n",
                );
                std::process::abort();
            }
        });
    if let Err(error) = spawned {
        worker_exited();
        record_failure(format!("cannot start a GC worker: {error}"));
    }
}

fn worker_exited() {
    lock(&STATE.workers).live -= 1;
    STATE.exited.notify_all();
}

fn record_failure(message: impl Into<String>) {
    let mut failure = lock(&STATE.failure);
    if failure.is_none() {
        *failure = Some(message.into());
    }
}

pub(crate) fn record_out_of_memory() {
    OUT_OF_MEMORY.with(|flag| flag.set(true));
}

/// Whether MMTk reported an unsatisfied allocation on this thread since the
/// last call.
pub(crate) fn take_out_of_memory() -> bool {
    OUT_OF_MEMORY.with(|flag| flag.replace(false))
}

/// Marks the birth of an object that is not rooted yet.
pub(crate) fn birth_unrooted() {
    UNROOTED_BIRTH.with(|flag| flag.set(true));
}

/// Marks the first rooting of the object whose birth [`birth_unrooted`] marked.
pub(crate) fn birth_rooted() {
    UNROOTED_BIRTH.with(|flag| flag.set(false));
}

/// The birth rule: no pause may fall between the birth of an object and its
/// first rooting, for an object born with no reference count is swept by a
/// pause that does not see it rooted.
pub(crate) fn assert_no_unrooted_birth() {
    UNROOTED_BIRTH.with(|flag| {
        debug_assert!(
            !flag.get(),
            "a collection was requested between the birth of an object and its rooting"
        );
    });
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}
