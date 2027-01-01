//! The binding of Azro to MMTk: the seven traits MMTk calls, implemented for
//! [`AzroVM`].
//!
//! MMTk reaches the VM through static traits, so the binding has no state of
//! its own: the process-wide state (the MMTk instance, the bound mutator
//! threads and their parking, the GC worker threads) lives in [`super::state`]
//! and the thread state of each mutator.
//!
//! The contracts the binding keeps:
//!
//! - **Layout.** A reference is the object start ([`super::object`]). The
//!   forwarding pointer and its two bits are the two low bits and the body of
//!   the header word, written before a copy and cleared after it; the log,
//!   mark and large-object bits are side metadata, so the collector writes
//!   into the header word of a live object only while it copies it.
//! - **Slots.** A reference slot is an [`AzroSlot`]: a word with a reference
//!   or zero, read and written atomically, which answers the address the
//!   per-field side metadata of LXR is indexed by.
//! - **Large objects.** An object above `MAX_IMMIX_OBJECT_SIZE` (16 KiB) is
//!   allocated in the large-object space with the semantics `Los`; the Immix
//!   allocator refuses such a size (a debug build panics, a release build
//!   would write past the block).
//! - **Scanning.** An object's reference slots are those of its kind and only
//!   those: for a container its one slot, for a storage object every `ref`
//!   word up to its capacity and nothing else (`meta`, `pay`, `hash` and
//!   `used` are never slots); for a class object its base slot alone, and for
//!   an instance its class word and the `ref` words of its fields (AZ-0158).
//!   The roots of a thread are the live slots of its
//!   root structure, which the collector rewrites in place (rule M1); the
//!   global slots of the module-level bindings are roots too, scanned once
//!   per pause ([`super::globals`]).
//! - **Threads.** A mutator parks in `block_for_gc` until `resume_mutators`;
//!   the GC worker threads are joined at shutdown by [`super::state`]. A panic
//!   in a GC worker would leave every mutator parked for ever, so the worker
//!   ends the process instead.
//! - **Memory.** An allocation MMTk cannot satisfy is reported through
//!   `out_of_memory`, which returns: `alloc` then returns a zero address and
//!   the entry turns it into the error 15. Nothing in the binding panics on a
//!   condition of the program.

use std::ops::Range;

use mmtk::Mutator;
use mmtk::util::copy::{CopySemantics, GCWorkerCopyContext};
use mmtk::util::opaque_pointer::{VMMutatorThread, VMThread, VMWorkerThread};
use mmtk::util::{Address, ObjectReference};
use mmtk::vm::slot::{MemorySlice, SimpleSlot, Slot};
use mmtk::vm::{
    ActivePlan, Collection, GCThreadContext, ObjectModel, ReferenceGlue, RootsWorkFactory,
    Scanning, SlotVisitor, VMBinding, VMGlobalFieldUnlogBitSpec, VMGlobalLogBitSpec,
    VMLocalForwardingBitsSpec, VMLocalForwardingPointerSpec, VMLocalLOSMarkNurserySpec,
    VMLocalMarkBitSpec,
};

use super::{globals, object, state};
use crate::kind;

/// The VM binding of Azro: a type with no state, as the traits of MMTk are
/// static. `MMTK<AzroVM>` is the collector of the managed heap.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct AzroVM;

impl VMBinding for AzroVM {
    type VMActivePlan = Self;
    type VMCollection = Self;
    type VMObjectModel = Self;
    type VMReferenceGlue = Self;
    type VMScanning = Self;
    /// A reference slot is a word holding the address of the object it names,
    /// or zero ([`AzroSlot`]).
    type VMSlot = AzroSlot;
    type VMMemorySlice = AzroMemorySlice;

    /// Every object is one word aligned, so a request of the size of an object
    /// reserves exactly that size: no alignment gap is ever needed.
    const MIN_ALIGNMENT: usize = object::OBJECT_ALIGN;
    const MAX_ALIGNMENT: usize = object::OBJECT_ALIGN;
    /// A reference is the object start: no allocation offset.
    const USE_ALLOCATION_OFFSET: bool = false;
}

/// A reference slot of Azro: a word holding the address of the object it
/// names, or zero. MMTk's own [`SimpleSlot`] does not implement
/// [`Slot::to_address`], which the field barrier of LXR calls to reach the
/// per-field side metadata (its `unimplemented!()` answered the first real
/// store into a field of a published object); this type adds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AzroSlot(SimpleSlot);

impl AzroSlot {
    /// The slot at `address`, a word holding a reference or zero.
    pub(crate) fn from_address(address: Address) -> Self {
        Self(SimpleSlot::from_address(address))
    }
}

// SAFETY: a slot is an address in the heap of the process, which every thread
// of the collector may access; it carries no data of its own.
unsafe impl Send for AzroSlot {}
// SAFETY: as for `Send`: the slot is a plain address.
unsafe impl Sync for AzroSlot {}

impl Slot for AzroSlot {
    fn load(&self) -> Option<ObjectReference> {
        self.0.load()
    }

    fn store(&self, object: ObjectReference) {
        self.0.store(object)
    }

    fn to_address(&self) -> Address {
        self.0.as_address()
    }
}

/// A range of heap memory whose words are reference slots ([`AzroSlot`]).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AzroMemorySlice {
    range: Range<Address>,
}

impl MemorySlice for AzroMemorySlice {
    type SlotType = AzroSlot;
    type SlotIterator = std::vec::IntoIter<AzroSlot>;

    fn iter_slots(&self) -> Self::SlotIterator {
        let mut slots = Vec::new();
        let mut cursor = self.range.start;
        while cursor < self.range.end {
            slots.push(AzroSlot::from_address(cursor));
            cursor += object::OBJECT_ALIGN;
        }
        slots.into_iter()
    }

    fn object(&self) -> Option<ObjectReference> {
        None
    }

    fn start(&self) -> Address {
        self.range.start
    }

    fn bytes(&self) -> usize {
        self.range.end.as_usize() - self.range.start.as_usize()
    }

    fn copy(src: &Self, tgt: &Self) {
        let length = src.bytes();
        // SAFETY: the two ranges are disjoint heap memory of the same length.
        unsafe {
            std::ptr::copy_nonoverlapping(
                src.range.start.to_ptr::<u8>(),
                tgt.range.start.to_mut_ptr::<u8>(),
                length,
            );
        }
    }
}

impl ObjectModel<AzroVM> for AzroVM {
    // The per-object bits of the collector are side metadata, except the
    // forwarding pointer and its bits: those are written only into objects
    // that are being evacuated, whose header word is dead by then. The log bit,
    // the field unlog bits, the mark bit and the large-object bits are all
    // written into live objects, so none of them may share the header word
    // with the kind and the length.
    const GLOBAL_LOG_BIT_SPEC: VMGlobalLogBitSpec = VMGlobalLogBitSpec::side_first();
    const GLOBAL_FIELD_UNLOG_BIT_SPEC: VMGlobalFieldUnlogBitSpec =
        VMGlobalFieldUnlogBitSpec::side_after(Self::GLOBAL_LOG_BIT_SPEC.as_spec());
    const LOCAL_FORWARDING_POINTER_SPEC: VMLocalForwardingPointerSpec =
        VMLocalForwardingPointerSpec::in_header(0);
    const LOCAL_FORWARDING_BITS_SPEC: VMLocalForwardingBitsSpec =
        VMLocalForwardingBitsSpec::in_header(0);
    const LOCAL_MARK_BIT_SPEC: VMLocalMarkBitSpec = VMLocalMarkBitSpec::side_first();
    const LOCAL_LOS_MARK_NURSERY_SPEC: VMLocalLOSMarkNurserySpec =
        VMLocalLOSMarkNurserySpec::side_after(Self::LOCAL_MARK_BIT_SPEC.as_spec());
    /// A reference is always the lowest address of its object.
    const OBJECT_REF_OFFSET_LOWER_BOUND: isize = 0;
    const UNIFIED_OBJECT_REFERENCE_ADDRESS: bool = true;

    /// Copies the whole object, header word first: the payload is plain bytes
    /// to the collector, which never interprets it.
    fn copy(
        from: ObjectReference,
        semantics: CopySemantics,
        copy_context: &mut GCWorkerCopyContext<Self>,
    ) -> ObjectReference {
        let bytes = Self::get_size_when_copied(from);
        let destination = copy_context.alloc_copy(from, bytes, object::OBJECT_ALIGN, 0, semantics);
        // SAFETY: `bytes` is the size of the object at `from` (its layout is
        // fixed for its whole life), the destination was reserved for exactly
        // that many bytes, and the two do not overlap (one is in the space
        // being evacuated, the other in the space receiving it).
        unsafe {
            std::ptr::copy_nonoverlapping(
                from.to_raw_address().to_ptr::<u8>(),
                destination.to_mut_ptr::<u8>(),
                bytes,
            );
        }
        let to = Self::reference_at(destination);
        copy_context.post_copy(to, bytes, semantics);
        to
    }

    /// Nothing in the layout prevents a copy, so an attempt is a copy.
    fn try_copy(
        from: ObjectReference,
        semantics: CopySemantics,
        copy_context: &mut GCWorkerCopyContext<Self>,
    ) -> Option<ObjectReference> {
        Some(Self::copy(from, semantics, copy_context))
    }

    fn copy_to(from: ObjectReference, to: ObjectReference, _region: Address) -> Address {
        let bytes = Self::get_size_when_copied(from);
        let destination = to.to_raw_address();
        // SAFETY: as for `copy`: the region was reserved for `bytes` bytes.
        unsafe {
            std::ptr::copy_nonoverlapping(
                from.to_raw_address().to_ptr::<u8>(),
                destination.to_mut_ptr::<u8>(),
                bytes,
            );
        }
        destination + bytes
    }

    /// The size follows from the header word, which the layout fixes for the
    /// whole life of the object.
    ///
    /// A debug build of MMTk may ask for the size of an object whose header
    /// word it has just overwritten: the dead-cycle sweeper stores `0xdead`
    /// there before it calls `unmark_straddle_object`
    /// (`plan/lxr/gc_work/mature_sweeping.rs`, `SweepDeadCycles::process_dead_object`,
    /// at the pinned revision). The size is then unknown, and the assertion
    /// says so with the word it read; a release build does not write there.
    fn get_current_size(object: ObjectReference) -> usize {
        let word = Self::header(object);
        let bytes = object::object_bytes(word);
        debug_assert!(
            bytes.is_some(),
            "{object:?}: the header word {word:#x} names no laid-out kind"
        );
        bytes.unwrap_or(object::HEADER_BYTES)
    }

    fn get_size_when_copied(object: ObjectReference) -> usize {
        Self::get_current_size(object)
    }

    fn get_align_when_copied(_object: ObjectReference) -> usize {
        object::OBJECT_ALIGN
    }

    fn get_align_offset_when_copied(_object: ObjectReference) -> usize {
        0
    }

    /// MMTk does not use this; an empty descriptor stands for no type name.
    fn get_type_descriptor(_reference: ObjectReference) -> &'static [i8] {
        &[]
    }

    fn get_reference_when_copied_to(_from: ObjectReference, to: Address) -> ObjectReference {
        Self::reference_at(to)
    }

    fn ref_to_object_start(object: ObjectReference) -> Address {
        object.to_raw_address()
    }

    /// The header word is the first word of the object.
    fn ref_to_header(object: ObjectReference) -> Address {
        object.to_raw_address()
    }

    fn dump_object(object: ObjectReference) {
        let word = Self::header(object);
        crate::write_stderr_line(&format!(
            "managed object {object:?}: kind {}, data {}, {} bytes\n",
            object::header_kind(word),
            object::header_data(word),
            object::object_bytes(word).unwrap_or(0)
        ));
    }
}

impl AzroVM {
    /// The reference of the object that starts at `start`: the start itself.
    pub(crate) fn reference_at(start: Address) -> ObjectReference {
        debug_assert!(!start.is_zero(), "a reference is never null");
        // SAFETY: callers hold the start address of an object, which MMTk
        // aligns to the word; `debug_assert` is the check a release build
        // leaves out, and a null start here would mean a binding fault.
        unsafe { ObjectReference::from_raw_address_unchecked(start) }
    }

    /// The header word of `object`.
    pub(crate) fn header(object: ObjectReference) -> u64 {
        // SAFETY: `object` is the start of a live object, whose first word is
        // the header.
        unsafe { object.to_raw_address().load::<u64>() }
    }
}

impl Scanning<AzroVM> for AzroVM {
    /// Every object reports its slots, so MMTk enqueues slots and never needs
    /// the edge-tracing form of the scan.
    fn support_slot_enqueuing(_tls: VMWorkerThread, _object: ObjectReference) -> bool {
        true
    }

    /// Hands the visitor the reference slots of the kind of the object, and
    /// nothing else: the bytes of a string are not references, and in a
    /// storage object only the `ref` words are. The capacity of a storage
    /// object is read from its header word, and every `ref` word up to it is
    /// a slot, the unused ones included: they hold zero, which the visitor
    /// loads as no object.
    fn scan_object(
        _tls: VMWorkerThread,
        object: ObjectReference,
        slot_visitor: &mut impl SlotVisitor<AzroSlot>,
    ) {
        let start = object.to_raw_address();
        let word = Self::header(object);
        let kind = object::header_kind(word);
        debug_assert!(object::object_bytes(object::header_word(kind, 0)).is_some());
        let capacity = object::header_data(word) as usize;
        match kind {
            kind::LIST_STORAGE => {
                visit_reference_words(
                    start,
                    object::list_reference_offsets(capacity),
                    slot_visitor,
                );
            }
            kind::DICT_STORAGE => {
                for words in object::dict_reference_offsets(capacity) {
                    visit_reference_words(start, words, slot_visitor);
                }
            }
            // The environment of a closure (AZ-0066, slice 2): its captured
            // values are elements, and only their `ref` words are slots.
            kind::ENVIRONMENT => {
                visit_reference_words(
                    start,
                    object::environment_reference_offsets(capacity),
                    slot_visitor,
                );
            }
            // An instance (AZ-0158): the word naming its class object, then
            // the `ref` words of its fields alone.
            kind::INSTANCE => {
                for words in object::instance_reference_offsets(capacity) {
                    visit_reference_words(start, words, slot_visitor);
                }
            }
            _ => {
                for offset in object::reference_slot_offsets(kind) {
                    slot_visitor.visit_slot(AzroSlot::from_address(start + *offset));
                }
            }
        }
    }

    /// The roots of a mutator thread are the live slots of its root structure
    /// (rule M1): the collector reads each slot, and rewrites it in place when
    /// the object it names moves.
    fn scan_roots_in_mutator_thread(
        _tls: VMWorkerThread,
        mutator: &mut Mutator<Self>,
        mut factory: impl RootsWorkFactory<AzroSlot>,
    ) {
        let slots = state::root_slots(mutator.mutator_tls);
        if !slots.is_empty() {
            factory.create_process_roots_work(slots);
        }
    }

    /// The other roots of the runtime are the global slots the module-level
    /// bindings name (AZ-0149, [`super::globals`]): the same slot work, once
    /// per pause. The collector calls this method once per pause, where it
    /// calls the one above once per thread; under LXR a slot counted twice
    /// would never be reclaimed, so the global slots are handed here and to
    /// no thread.
    fn scan_vm_specific_roots(_tls: VMWorkerThread, mut factory: impl RootsWorkFactory<AzroSlot>) {
        let slots = globals::root_slots();
        if !slots.is_empty() {
            factory.create_process_roots_work(slots);
        }
    }

    fn notify_initial_thread_scan_complete(_partial_scan: bool, _tls: VMWorkerThread) {}

    fn supports_return_barrier() -> bool {
        false
    }

    /// The root set is the live slots of the root structure at the call, so
    /// every round of a pause sees the same roots without preparation.
    fn prepare_for_roots_re_scanning() {}
}

impl Collection<AzroVM> for AzroVM {
    /// Waits until every bound mutator thread is parked, then hands each of
    /// them to MMTk. A thread parks in [`Self::block_for_gc`], at a point
    /// where its root structure is consistent, or in the unbinding of its
    /// state during the pause (AZ-0215), where nothing changes its roots. A
    /// state that was unbound holds no pause (AZ-0197): the wait skips it, and
    /// it is not handed over.
    fn stop_all_mutators<F>(_tls: VMWorkerThread, mut mutator_visitor: F)
    where
        F: FnMut(&'static mut Mutator<Self>),
    {
        state::wait_all_mutators_parked();
        for tls in state::bound_mutators() {
            mutator_visitor(state::mutator_of(tls));
        }
    }

    fn resume_mutators(_tls: VMWorkerThread) {
        state::unpark_all_mutators();
    }

    /// Parks the calling mutator until the pause that requested it is over,
    /// by the binding its thread holds. Nothing may park a thread between the
    /// birth of an object and its first rooting (the birth rule); the
    /// assertion is the check of that rule.
    fn block_for_gc(_tls: VMMutatorThread) {
        state::assert_no_unrooted_birth();
        state::park_mutator();
    }

    /// Starts a GC worker on a thread of its own; the thread is joined at
    /// shutdown by [`super::state::shutdown`].
    fn spawn_gc_thread(_tls: VMThread, context: GCThreadContext<Self>) {
        state::spawn_worker(context);
    }

    /// Answers MMTk's report of an allocation it could not satisfy. A heap
    /// OOM returns, so the allocation loop collects and the entry answers
    /// the error 15; the thread-local flag tells it apart from a refusal for
    /// another reason. A critical OOM, the operating system unable to give
    /// the heap memory, aborts the process: MMTk executes `unreachable!()`
    /// once this callback returns for that kind (`util/os/memory.rs`), so
    /// returning is not an option (condition C1 of the review of VERIFY-18).
    fn out_of_memory(_tls: VMThread, error: mmtk::util::alloc::AllocationError) {
        match out_of_memory_decision(&error) {
            OutOfMemory::Recover => state::record_out_of_memory(),
            OutOfMemory::Abort => abort_critical_out_of_memory(),
        }
    }
}

/// What the binding does with an allocation MMTk could not satisfy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutOfMemory {
    /// The heap is too small for the request: return, and the entry answers
    /// the error 15 after the collection MMTk ran.
    Recover,
    /// The operating system cannot give the heap memory: abort.
    Abort,
}

/// The decision for an allocation MMTk could not satisfy: the critical kind
/// aborts, the heap kind recovers (`AllocationError`, MMTk `util/alloc/allocator.rs`).
pub fn out_of_memory_decision(error: &mmtk::util::alloc::AllocationError) -> OutOfMemory {
    match error {
        mmtk::util::alloc::AllocationError::MmapOutOfMemory => OutOfMemory::Abort,
        mmtk::util::alloc::AllocationError::HeapOutOfMemory => OutOfMemory::Recover,
    }
}

/// Ends the process after a critical OOM: one line on stderr, in the form
/// of the lines of R1, then an abort. The line is the only write of the
/// runtime that is not a diagnostic of the contract: the process is dying
/// and MMTk would execute `unreachable!()` instead.
pub fn abort_critical_out_of_memory() -> ! {
    crate::write_stderr_line(
        "error: azro runtime: the operating system cannot give the managed heap more memory; aborting\n",
    );
    std::process::abort()
}

impl ActivePlan<AzroVM> for AzroVM {
    fn is_mutator(tls: VMThread) -> bool {
        state::is_mutator(tls)
    }

    fn mutator(tls: VMMutatorThread) -> &'static mut Mutator<Self> {
        state::mutator_of(tls)
    }

    /// The states held bound at the call, in order of binding. Every state a
    /// pause visits is parked (its thread is blocked) until the pause ends,
    /// and a thread that unbinds during the pause parks first and takes its
    /// mutator context only after it (AZ-0215), so each holds its context for
    /// the whole pause; a state that was unbound is skipped (AZ-0197).
    fn mutators<'a>() -> Box<dyn Iterator<Item = &'a mut Mutator<Self>> + 'a> {
        let mutators: Vec<&'a mut Mutator<Self>> = state::bound_mutators()
            .into_iter()
            .map(state::mutator_of)
            .collect();
        Box::new(mutators.into_iter())
    }

    fn number_of_mutators() -> usize {
        state::number_of_mutators()
    }
}

/// Hands the visitor every reference word from `words.0` to `words.1`, half
/// open, both offsets from `start` in bytes.
fn visit_reference_words(
    start: Address,
    words: (usize, usize),
    slot_visitor: &mut impl SlotVisitor<AzroSlot>,
) {
    let mut cursor = start + words.0;
    let end = start + words.1;
    while cursor < end {
        slot_visitor.visit_slot(AzroSlot::from_address(cursor));
        cursor += object::OBJECT_ALIGN;
    }
}

impl ReferenceGlue<AzroVM> for AzroVM {
    type FinalizableType = ObjectReference;

    // Azro exposes no weak reference and no finalizer in this slice, so no
    // object of a weak kind exists and none of these is reachable; the bodies
    // exist so that a later slice finds the seam, and they do nothing.

    fn clear_referent(_new_reference: ObjectReference) {}

    fn get_referent(_object: ObjectReference) -> Option<ObjectReference> {
        None
    }

    fn set_referent(_reference: ObjectReference, _referent: ObjectReference) {}

    fn enqueue_references(_references: &[ObjectReference], _tls: VMWorkerThread) {}
}
