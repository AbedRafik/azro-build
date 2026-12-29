//! `rooted<T>` handle registration and removal, and the wrapper (service 1 of
//! D-05).
//!
//! Rule M1 of the ABI (`RUNTIME_ABI.md`, section 8): generated code holds a
//! managed reference only as a handle carried in the `payload` of a box of
//! kind `AZVK_REF`; a handle names a slot of a root structure the runtime owns
//! and the collector scans, and it is not an address. The root structure of a
//! thread is [`RootStructure`], reached through [`AzroThread::roots`] and
//! [`AzroThread::roots_mut`]; it is state appended to the thread state (M6).
//!
//! The contract of the service:
//!
//! - The slot is a root the collector scans: [`RootStructure::scan`] hands
//!   every live slot to the collector binding.
//! - A write into the slot is a barrier: [`RootStructure::store`] calls the
//!   write barrier the binding installed, with the previous and the new
//!   reference, before it writes.
//! - Removal is deterministic: [`RootStructure::remove`] frees the slot at
//!   the call, and the handle that named it is refused afterwards with
//!   [`Status::UnknownHandle`].
//!
//! The managed heap of the runtime ([`crate::heap`]) is the collector that
//! scans these slots: a [`ManagedRef`] is the address of a managed object as
//! the collector sees it, and the live slots of the structure are the roots of
//! the thread. The explicit domain itself never dereferences a reference and
//! depends on no collector: the slots are words, and the heap reads them. A
//! store into a root slot needs no write barrier under LXR, which recounts the
//! roots at every pause, so the default barrier does nothing. A managed
//! reference crosses into explicit storage only as [`Rooted`], whose
//! representation is the box of kind `AZVK_REF` (proposal 2.2 and 5.3,
//! decision D-09).

use std::marker::PhantomData;

use crate::{AzroThread, AzroValue, kind};

use super::status::{Status, fail};

/// The reference of a managed object as the collector sees it: the address of
/// its header word, or zero for no object. This module never dereferences it:
/// it stores it, hands it to the scan, and compares its bits. Only the managed
/// heap reads through it, and only between collections (rule M2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct ManagedRef(u64);

impl ManagedRef {
    /// The reference whose bits are `bits`.
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }

    /// The bits of the reference.
    pub const fn bits(self) -> u64 {
        self.0
    }
}

/// A handle: it names a slot of the root structure of a thread (M1). It is an
/// index and a generation, never an address, and it rides in the `payload` of
/// the box of kind `AZVK_REF`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct RootHandle(u64);

impl RootHandle {
    /// The handle of the slot `index` born in `generation`.
    const fn new(index: u32, generation: u32) -> Self {
        Self(index as u64 | ((generation as u64) << 32))
    }

    /// The index of the slot in the structure.
    const fn index(self) -> usize {
        (self.0 & 0xffff_ffff) as usize
    }

    /// The generation of the slot the handle names.
    const fn generation(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// The bits of the handle: the `payload` of the box of kind `AZVK_REF`.
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// The handle whose bits are `bits`; the all-zero bits name no slot.
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }
}

/// The write barrier of a root slot. The collector binding installs it with
/// [`RootStructure::set_write_barrier`]; the runtime calls it before a new
/// reference is written into the slot, with the handle of the slot, the
/// reference the slot held and the reference it will hold.
pub type WriteBarrier = fn(handle: RootHandle, previous: ManagedRef, value: ManagedRef);

/// The barrier of version 1: there is no collector to inform.
fn no_barrier(_: RootHandle, _: ManagedRef, _: ManagedRef) {}

/// One slot of the structure: a reference the collector scans.
#[derive(Debug, Clone, Copy)]
struct Slot {
    reference: ManagedRef,
    generation: u32,
    live: bool,
}

/// The root structure of a thread: the slots the handles name (M1). It is
/// not a collector and it holds no managed object: it holds references.
#[derive(Debug)]
pub struct RootStructure {
    slots: Vec<Slot>,
    free: Vec<u32>,
    live: usize,
    barrier: WriteBarrier,
}

impl RootStructure {
    /// An empty structure with the barrier of version 1.
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            live: 0,
            barrier: no_barrier,
        }
    }

    /// Registers `reference` in a new slot and returns the handle that names
    /// it.
    pub fn register(&mut self, reference: ManagedRef) -> RootHandle {
        let index = match self.free.pop() {
            Some(index) => {
                let slot = &mut self.slots[index as usize];
                slot.reference = reference;
                slot.live = true;
                index
            }
            None => {
                self.slots.push(Slot {
                    reference,
                    generation: 1,
                    live: true,
                });
                u32::try_from(self.slots.len() - 1).unwrap_or(u32::MAX)
            }
        };
        self.live += 1;
        let slot = &self.slots[index as usize];
        RootHandle::new(index, slot.generation)
    }

    /// Removes the slot `handle` names: deterministic removal. A handle that
    /// names no live slot, because it was removed or it belongs to another
    /// structure, is [`Status::UnknownHandle`]; the removal of a removed slot
    /// is therefore refused, never applied twice.
    pub fn remove(&mut self, handle: RootHandle) -> Status {
        let Some(slot) = self.slots.get_mut(handle.index()) else {
            return Status::UnknownHandle;
        };
        if !slot.live || slot.generation != handle.generation() {
            return Status::UnknownHandle;
        }
        slot.live = false;
        slot.reference = ManagedRef::from_bits(0);
        // The generation never becomes zero: the all-zero box names no slot.
        slot.generation = slot.generation.wrapping_add(1).max(1);
        self.free.push(handle.index() as u32);
        self.live -= 1;
        Status::Ok
    }

    /// The reference the slot `handle` names holds. It is valid until the
    /// next collection-capable call (M2).
    pub fn load(&self, handle: RootHandle) -> Result<ManagedRef, Status> {
        self.slot(handle).map(|slot| slot.reference)
    }

    /// Writes `value` into the slot `handle` names through the write barrier,
    /// and returns the reference the slot held.
    pub fn store(&mut self, handle: RootHandle, value: ManagedRef) -> Result<ManagedRef, Status> {
        let previous = self.slot(handle)?.reference;
        (self.barrier)(handle, previous, value);
        let slot = &mut self.slots[handle.index()];
        slot.reference = value;
        Ok(previous)
    }

    /// Hands every live slot to `visit`, in order of registration. This is
    /// the scan of the collector: a slot may be updated through the reference
    /// it receives.
    pub fn scan(&mut self, mut visit: impl FnMut(&mut ManagedRef)) {
        for slot in &mut self.slots {
            if slot.live {
                visit(&mut slot.reference);
            }
        }
    }

    /// The addresses of the words that hold the references of the live slots,
    /// in order of registration. The collector scans and rewrites these words
    /// in place at a pause, which is how a handle survives a moving object:
    /// the address of a word is stable while the thread is bound (the vector
    /// grows only from the mutator thread, which is parked during a pause).
    pub fn live_slot_addresses(&self) -> impl Iterator<Item = *mut ManagedRef> + '_ {
        self.slots
            .iter()
            .filter(|slot| slot.live)
            .map(|slot| std::ptr::from_ref(&slot.reference).cast_mut())
    }

    /// The number of live slots.
    pub fn live_slots(&self) -> usize {
        self.live
    }

    /// Installs the write barrier of the collector binding.
    pub fn set_write_barrier(&mut self, barrier: WriteBarrier) {
        self.barrier = barrier;
    }

    /// The live slot `handle` names, or [`Status::UnknownHandle`].
    fn slot(&self, handle: RootHandle) -> Result<&Slot, Status> {
        match self.slots.get(handle.index()) {
            Some(slot) if slot.live && slot.generation == handle.generation() => Ok(slot),
            _ => Err(Status::UnknownHandle),
        }
    }
}

impl Default for RootStructure {
    fn default() -> Self {
        Self::new()
    }
}

/// The wrapper `rooted<T>`: a reference slot inside an explicit block that
/// keeps its object alive.
///
/// Its representation is the box of kind `AZVK_REF` whose `payload` is the
/// handle of the slot (M1), so a `Rooted<T>` is 16 bytes, like every box, and
/// `T` is erased at run time. The object stays reachable from the scan of the
/// thread's root structure from [`Rooted::register`] to [`Rooted::remove`].
///
/// A `Rooted<T>` is thread-confined: its slot lives in the root structure of
/// one thread, so the wrapper is neither transferable nor shareable between
/// threads (proposal 3.2, rule 10). A `Rooted<T>` that is dropped without
/// [`Rooted::remove`] keeps its slot registered: the object stays reachable,
/// which is safe and never dangling.
#[derive(Debug, PartialEq, Eq)]
pub struct Rooted<T> {
    box_: AzroValue,
    // A raw pointer: `*mut T` is neither `Send` nor `Sync` whatever `T` is, so the
    // wrapper is thread-confined as its documentation states, and the compiler
    // rejects a root passed to `transfer` or `share_scoped` (AZ-0132). The earlier
    // `PhantomData<fn() -> *mut T>` made `Rooted<T>` transferable and shareable for
    // every `T`, because a function pointer is `Send + Sync` whatever it returns.
    // `*mut T` keeps `T` invariant and is zero-sized: the wrapper stays 16 bytes.
    _managed: PhantomData<*mut T>,
}

impl<T> Rooted<T> {
    /// Registers `reference` as a root of `ctx` and returns the wrapper that
    /// names the slot.
    pub fn register(ctx: &mut AzroThread, reference: ManagedRef) -> Self {
        let handle = ctx.roots_mut().register(reference);
        Self {
            box_: AzroValue {
                meta: u64::from(kind::REF),
                payload: handle.bits(),
            },
            _managed: PhantomData,
        }
    }

    /// The wrapper that carries `handle` without registering a slot: a view
    /// on a root another owner registered, which the caller never removes.
    /// The managed heap uses it to read the object a box of generated code
    /// names, the `payload` of a box of kind `AZVK_LIST` (M1): the slot stays
    /// the caller's, and the handle is released by the frame that created it.
    #[cfg(all(unix, feature = "managed-heap"))]
    pub(crate) const fn from_handle(handle: RootHandle) -> Self {
        Self {
            box_: AzroValue {
                meta: kind::REF as u64,
                payload: handle.bits(),
            },
            _managed: PhantomData,
        }
    }

    /// Removes the slot the wrapper names: deterministic removal, exactly
    /// once. The wrapper is consumed, so the Rust API cannot remove it twice;
    /// a handle that no longer names a live slot is
    /// [`Status::UnknownHandle`].
    pub fn remove(self, ctx: &mut AzroThread) -> Status {
        let status = ctx.roots_mut().remove(self.handle());
        if status.is_ok() {
            status
        } else {
            fail(
                ctx,
                status,
                format_args!("root slot {} was already removed", self.handle().bits()),
            )
        }
    }

    /// The reference the slot holds, valid until the next collection-capable
    /// call (M2).
    pub fn load(&self, ctx: &mut AzroThread) -> Result<ManagedRef, Status> {
        ctx.roots_mut().load(self.handle()).map_err(|status| {
            fail(
                ctx,
                status,
                format_args!("root slot {}", self.handle().bits()),
            )
        })
    }

    /// Writes `value` into the slot through the write barrier and returns the
    /// reference the slot held.
    pub fn store(&mut self, ctx: &mut AzroThread, value: ManagedRef) -> Result<ManagedRef, Status> {
        ctx.roots_mut()
            .store(self.handle(), value)
            .map_err(|status| {
                fail(
                    ctx,
                    status,
                    format_args!("root slot {}", self.handle().bits()),
                )
            })
    }

    /// The handle the wrapper carries.
    pub const fn handle(&self) -> RootHandle {
        RootHandle::from_bits(self.box_.payload)
    }

    /// The box of kind `AZVK_REF` that carries the handle.
    pub const fn as_box(&self) -> AzroValue {
        self.box_
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;
    use crate::DEFAULT_MAX_CALL_DEPTH;

    fn reference(bits: u64) -> ManagedRef {
        ManagedRef::from_bits(bits)
    }

    /// What a collector sees: the references the scan hands out.
    fn scanned(ctx: &mut AzroThread) -> Vec<u64> {
        let mut seen = Vec::new();
        ctx.roots_mut().scan(|slot| seen.push(slot.bits()));
        seen
    }

    static BARRIERS: AtomicUsize = AtomicUsize::new(0);

    fn counting_barrier(handle: RootHandle, previous: ManagedRef, value: ManagedRef) {
        assert_eq!(previous.bits(), 0x10);
        assert_eq!(value.bits(), 0x20);
        assert_ne!(handle, RootHandle::from_bits(0));
        BARRIERS.fetch_add(1, Ordering::SeqCst);
    }

    #[test]
    fn a_registered_slot_is_a_root_the_scan_visits() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());

        let first = ctx.roots_mut().register(reference(0x10));
        let second = ctx.roots_mut().register(reference(0x20));
        assert_ne!(first, second);
        assert_eq!(ctx.roots().live_slots(), 2);
        assert_eq!(scanned(&mut ctx), [0x10, 0x20]);
        assert_eq!(ctx.roots().load(first), Ok(reference(0x10)));
        assert_eq!(ctx.roots().load(second), Ok(reference(0x20)));
        assert_eq!(ctx.pending_error, 0);
    }

    #[test]
    fn removal_is_deterministic_and_a_removed_handle_is_refused() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let handle = ctx.roots_mut().register(reference(0x10));
        assert_eq!(ctx.roots_mut().remove(handle), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());

        // The second removal of the same slot is refused, never applied twice.
        assert_eq!(ctx.roots_mut().remove(handle), Status::UnknownHandle);
        assert_eq!(ctx.roots().load(handle), Err(Status::UnknownHandle));
        assert_eq!(
            ctx.roots_mut().store(handle, reference(0x30)),
            Err(Status::UnknownHandle)
        );
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());

        // The all-zero box names no slot.
        let none = RootHandle::from_bits(0);
        assert_eq!(ctx.roots_mut().remove(none), Status::UnknownHandle);
        let beyond = RootHandle::from_bits(u64::MAX);
        assert_eq!(ctx.roots_mut().remove(beyond), Status::UnknownHandle);
    }

    #[test]
    fn a_slot_is_reused_under_a_new_generation_and_the_old_handle_stays_stale() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let old = ctx.roots_mut().register(reference(0x10));
        assert_eq!(ctx.roots_mut().remove(old), Status::Ok);
        let new = ctx.roots_mut().register(reference(0x20));
        assert_eq!(old.index(), new.index());
        assert_ne!(old, new);
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(ctx.roots().load(new), Ok(reference(0x20)));
        assert_eq!(ctx.roots().load(old), Err(Status::UnknownHandle));
        assert_eq!(scanned(&mut ctx), [0x20]);
        assert_eq!(ctx.roots_mut().remove(old), Status::UnknownHandle);
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(ctx.roots_mut().remove(new), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    #[test]
    fn a_write_into_a_slot_calls_the_barrier_then_writes() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        ctx.roots_mut().set_write_barrier(counting_barrier);
        let handle = ctx.roots_mut().register(reference(0x10));
        assert_eq!(BARRIERS.load(Ordering::SeqCst), 0);
        assert_eq!(
            ctx.roots_mut().store(handle, reference(0x20)),
            Ok(reference(0x10))
        );
        assert_eq!(BARRIERS.load(Ordering::SeqCst), 1);
        assert_eq!(ctx.roots().load(handle), Ok(reference(0x20)));
        assert_eq!(scanned(&mut ctx), [0x20]);
    }

    #[test]
    fn the_wrapper_is_a_ref_box_that_keeps_its_object_alive_until_removed() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let rooted = Rooted::<u8>::register(&mut ctx, reference(0x10));
        assert_eq!(rooted.as_box().kind(), kind::REF);
        assert_eq!(rooted.as_box().payload, rooted.handle().bits());
        assert_eq!(std::mem::size_of::<Rooted<u8>>(), 16);
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(rooted.load(&mut ctx), Ok(reference(0x10)));

        let mut other = Rooted::<u8>::register(&mut ctx, reference(0x20));
        assert_eq!(scanned(&mut ctx), [0x10, 0x20]);
        assert_eq!(other.store(&mut ctx, reference(0x30)), Ok(reference(0x20)));
        assert_eq!(scanned(&mut ctx), [0x10, 0x30]);

        assert_eq!(rooted.remove(&mut ctx), Status::Ok);
        assert_eq!(scanned(&mut ctx), [0x30]);
        assert_eq!(ctx.roots().live_slots(), 1);
        assert_eq!(other.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());
        assert_eq!(ctx.pending_error, 0);
    }

    #[test]
    fn a_wrapper_of_another_thread_is_refused_and_stored_in_the_thread_state() {
        let mut owner = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut other = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let rooted = Rooted::<u8>::register(&mut owner, reference(0x10));
        // The handle of a thread, used on another one, names no live slot.
        assert_eq!(rooted.load(&mut other), Err(Status::UnknownHandle));
        assert_eq!(other.pending_error, crate::err::INTERNAL);
        assert!(
            other
                .text
                .starts_with("internal error: unknown explicit handle: ")
        );
        assert_eq!(other.roots().live_slots(), 0);
        // The slot of its own thread is untouched.
        assert_eq!(rooted.load(&mut owner), Ok(reference(0x10)));
        assert_eq!(owner.pending_error, 0);
        let handle = rooted.handle();
        assert_eq!(rooted.remove(&mut other), Status::UnknownHandle);
        // The refusal consumed the wrapper; the slot of `owner` stays a root,
        // and the structure still removes it, by its handle.
        assert_eq!(owner.roots().live_slots(), 1);
        assert_eq!(owner.roots_mut().remove(handle), Status::Ok);
        assert_eq!(owner.roots().live_slots(), 0);
    }
}
