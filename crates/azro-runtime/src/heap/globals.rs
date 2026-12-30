//! The global roots of the managed heap: the slots a module-level binding
//! names (AZ-0149).
//!
//! A handle of generated code names a slot the collector scans and rewrites
//! in place (rule M1 of the ABI). The slots the handles of a thread name live
//! in the root structure of that thread
//! ([`crate::explicit::rooted::RootStructure`]) and end with the frame that
//! registered them or with the thread. A module-level binding outlives every
//! frame, so the value it holds is rooted in the table of this module
//! instead: one per process, scanned at every pause by
//! [`super::binding::AzroVM`] through the same work the slot roots of a
//! thread get. Under LXR that work counts each slot as a reference
//! (`CollectSlotRoots`, `plan/lxr/gc_work/rc.rs` at the pinned revision), and
//! a slot counted twice would never be reclaimed, so the table is scanned
//! exactly once per pause: the collector calls `scan_vm_specific_roots` once
//! per pause (`scheduler/gc_work.rs`, `StopMutators`) and
//! `scan_roots_in_mutator_thread` once per thread.
//!
//! The contracts:
//!
//! - **A global handle and a thread handle never alias.** A thread handle is
//!   an index and a generation, and a live slot of a thread never has the
//!   generation zero (`RootStructure::register` births a slot at 1 and
//!   `remove` never wraps a generation to zero). A global handle carries
//!   nothing in bits 32 to 63, where the generation of a thread handle
//!   lives. The all-zero handle names no slot in either table
//!   ([`super::NO_HANDLE`]). The entries of the heap tell the two apart by
//!   that bit range alone.
//! - **The birth rule.** [`super::global_register`] takes a value the caller
//!   holds through a slot of its thread and allocates nothing: the value is
//!   in a scanned slot before the call and in one after it, and no pause can
//!   fall between the two.
//! - **Stable words.** The table grows or frees a slot only from a mutator,
//!   and every mutator is parked while the collector holds the addresses of
//!   the live slots (the reasoning of `state::root_slots`).
//! - **No write barrier.** LXR recounts the roots at every pause, as for the
//!   slot of a thread (`explicit/rooted.rs`).

use std::sync::{Mutex, MutexGuard};

use mmtk::util::Address;

use super::HeapError;
use super::binding::AzroSlot;
use crate::explicit::rooted::ManagedRef;
use crate::explicit::status::Status;

/// The bits a global handle gives to the index of its slot: a table holds
/// at most 2^20 slots.
const INDEX_BITS: u32 = 20;
/// The mask of the index in a global handle.
const INDEX_MASK: u64 = (1 << INDEX_BITS) - 1;
/// The largest number of slots of the table.
const MAX_SLOTS: usize = 1 << INDEX_BITS;
/// The generations a slot cycles through, 1 to 4095: a handle of a removed
/// slot is refused unless it outlives that many reuses of its index.
const GENERATIONS: u32 = 4095;

/// A handle to a slot of the global root table: the `payload` of the box of
/// a module-level binding. It is an index and a generation, never an address.
/// Bits 32 to 63 are zero, which no handle of a thread has (the contract of
/// the module).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct GlobalHandle(u64);

impl GlobalHandle {
    /// The handle whose bits are `bits`.
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }

    /// The bits of the handle.
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// Whether `bits` are those of a global handle: not the all-zero handle,
    /// and nothing in bits 32 to 63. A thread handle carries its generation
    /// there, which is never zero, so the answer tells the two tables apart.
    pub const fn is_global(bits: u64) -> bool {
        bits != 0 && bits >> 32 == 0
    }

    const fn new(index: u32, generation: u32) -> Self {
        Self(index as u64 | ((generation as u64) << INDEX_BITS))
    }

    fn index(self) -> usize {
        (self.0 & INDEX_MASK) as usize
    }

    fn generation(self) -> u32 {
        ((self.0 >> INDEX_BITS) & GENERATIONS as u64) as u32
    }
}

/// One slot of the table: a reference the collector scans.
#[derive(Debug, Clone, Copy)]
struct Slot {
    reference: ManagedRef,
    generation: u32,
    live: bool,
}

/// The table of the global roots of a process.
#[derive(Debug, Default)]
struct Table {
    slots: Vec<Slot>,
    free: Vec<u32>,
    /// The number of live slots, kept as a counter instead of a walk of the
    /// table (V-4 of the review VERIFY-66).
    live: usize,
}

impl Table {
    /// Registers `reference` in a new slot and returns the handle that names
    /// it. A full table is an internal error: nothing is registered.
    fn register(&mut self, reference: ManagedRef) -> Result<GlobalHandle, HeapError> {
        let index = match self.free.pop() {
            Some(index) => {
                let slot = &mut self.slots[index as usize];
                slot.reference = reference;
                slot.live = true;
                index
            }
            None => {
                if self.slots.len() >= MAX_SLOTS {
                    return Err(HeapError::Runtime(format!(
                        "the table of the global roots holds its largest number of slots ({MAX_SLOTS})"
                    )));
                }
                self.slots.push(Slot {
                    reference,
                    generation: 1,
                    live: true,
                });
                (self.slots.len() - 1) as u32
            }
        };
        self.live += 1;
        Ok(GlobalHandle::new(
            index,
            self.slots[index as usize].generation,
        ))
    }

    /// Removes the slot `handle` names, deterministically. A handle that
    /// names no live slot is [`Status::UnknownHandle`], so the removal of a
    /// removed slot is refused, never applied twice. The generation moves to
    /// the next one, never to zero: a handle of the removed slot stays stale
    /// until the generation comes round again.
    fn remove(&mut self, handle: GlobalHandle) -> Status {
        let Some(slot) = self.slots.get_mut(handle.index()) else {
            return Status::UnknownHandle;
        };
        if !slot.live || slot.generation != handle.generation() {
            return Status::UnknownHandle;
        }
        slot.live = false;
        self.live -= 1;
        slot.reference = ManagedRef::from_bits(0);
        slot.generation = slot.generation % GENERATIONS + 1;
        self.free.push(handle.index() as u32);
        Status::Ok
    }

    /// The reference the slot `handle` names holds (M2).
    fn load(&self, handle: GlobalHandle) -> Result<ManagedRef, Status> {
        self.slot(handle).map(|slot| slot.reference)
    }

    /// Writes `value` into the slot `handle` names and returns the reference
    /// the slot held. No barrier: LXR recounts the roots at every pause.
    fn store(&mut self, handle: GlobalHandle, value: ManagedRef) -> Result<ManagedRef, Status> {
        let previous = self.slot(handle)?.reference;
        self.slots[handle.index()].reference = value;
        Ok(previous)
    }

    /// The addresses of the words that hold the references of the live slots,
    /// in order of the table. The collector rewrites these words in place at
    /// a pause.
    fn live_slot_addresses(&self) -> impl Iterator<Item = *mut ManagedRef> + '_ {
        self.slots
            .iter()
            .filter(|slot| slot.live)
            .map(|slot| std::ptr::from_ref(&slot.reference).cast_mut())
    }

    /// The number of live slots: O(1), whatever the size of the table.
    fn live_slots(&self) -> usize {
        self.live
    }

    /// The live slot `handle` names, or [`Status::UnknownHandle`].
    fn slot(&self, handle: GlobalHandle) -> Result<&Slot, Status> {
        match self.slots.get(handle.index()) {
            Some(slot) if slot.live && slot.generation == handle.generation() => Ok(slot),
            _ => Err(Status::UnknownHandle),
        }
    }
}

/// The table of the global roots of the process. It is empty until a binding
/// registers its first slot, and it is read by the collector alone through
/// [`root_slots`].
static GLOBALS: Mutex<Table> = Mutex::new(Table {
    slots: Vec::new(),
    free: Vec::new(),
    live: 0,
});

fn lock() -> MutexGuard<'static, Table> {
    GLOBALS
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Registers `reference` in a new slot of the table of the process.
pub(crate) fn register(reference: ManagedRef) -> Result<GlobalHandle, HeapError> {
    lock().register(reference)
}

/// Removes the slot `handle` names from the table of the process.
pub(crate) fn remove(handle: GlobalHandle) -> Status {
    lock().remove(handle)
}

/// The reference the slot `handle` names holds in the table of the process.
pub(crate) fn load(handle: GlobalHandle) -> Result<ManagedRef, Status> {
    lock().load(handle)
}

/// Writes `reference` into the slot `handle` names in the table of the
/// process.
pub(crate) fn store(handle: GlobalHandle, reference: ManagedRef) -> Result<ManagedRef, Status> {
    lock().store(handle, reference)
}

/// The number of live slots of the table of the process.
pub(crate) fn live_slots() -> usize {
    lock().live_slots()
}

/// The reference slots of the live global slots: the addresses of the words
/// the handles of the module-level bindings name. Called once per pause by
/// the binding, while every mutator is parked: no slot is registered,
/// removed or overwritten until the pause ends, so the addresses stay those
/// of the words the collector rewrites.
pub(crate) fn root_slots() -> Vec<AzroSlot> {
    lock()
        .live_slot_addresses()
        .map(|address| AzroSlot::from_address(Address::from_mut_ptr(address)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference(bits: u64) -> ManagedRef {
        ManagedRef::from_bits(bits)
    }

    /// What a collector sees: the words of the live slots, in order of the
    /// table.
    fn words_of(table: &Table) -> Vec<u64> {
        table
            .live_slot_addresses()
            .map(|address| unsafe { *address }.bits())
            .collect()
    }

    /// The two tables never alias: a handle of a thread carries a non-zero
    /// generation in bits 32 to 63, a global handle carries nothing there,
    /// and the all-zero handle names no slot in either.
    #[test]
    fn a_global_handle_is_told_apart_from_a_thread_handle() {
        assert!(!GlobalHandle::is_global(0));
        assert!(!GlobalHandle::is_global(1 << 32));
        assert!(!GlobalHandle::is_global(0xffff_ffff_0000_0000 | 7));
        assert!(!GlobalHandle::is_global(u64::MAX));
        assert!(GlobalHandle::is_global(1));
        assert!(GlobalHandle::is_global(u64::from(u32::MAX)));
    }

    /// The first slot is index 0 at the generation 1, and its handle is not
    /// the all-zero handle.
    #[test]
    fn a_registered_slot_reads_back_under_its_handle() {
        let mut table = Table::default();
        assert_eq!(table.live_slots(), 0);
        let first = table.register(reference(0x10)).expect("the slot");
        let second = table.register(reference(0x20)).expect("the slot");
        assert_ne!(first, second);
        assert_eq!(first.index(), 0);
        assert_eq!(first.generation(), 1);
        assert_eq!(second.index(), 1);
        assert_eq!(table.live_slots(), 2);
        assert_eq!(table.load(first), Ok(reference(0x10)));
        assert_eq!(table.load(second), Ok(reference(0x20)));
        assert_eq!(words_of(&table), [0x10, 0x20]);
    }

    /// A removed slot is refused, its index is reused under the next
    /// generation, and the handle of the removed slot stays stale. The
    /// generation never becomes zero.
    #[test]
    fn a_removed_slot_is_reused_under_a_new_generation() {
        let mut table = Table::default();
        let old = table.register(reference(0x10)).expect("the slot");
        assert_eq!(table.remove(old), Status::Ok);
        assert_eq!(table.live_slots(), 0);
        assert!(table.live_slot_addresses().next().is_none());
        assert_eq!(table.load(old), Err(Status::UnknownHandle));
        assert_eq!(
            table.store(old, reference(0x30)),
            Err(Status::UnknownHandle)
        );
        assert_eq!(table.remove(old), Status::UnknownHandle);

        let new = table.register(reference(0x20)).expect("the slot");
        assert_eq!(old.index(), new.index());
        assert_eq!(new.generation(), 2);
        assert_ne!(old, new);
        assert_eq!(table.load(new), Ok(reference(0x20)));
        assert_eq!(table.load(old), Err(Status::UnknownHandle));
        assert_eq!(table.remove(old), Status::UnknownHandle);
        assert_eq!(table.live_slots(), 1);

        // The generation cycles through 1 to 4095 and never reaches zero.
        let mut handle = new;
        for generation in 3..=GENERATIONS {
            assert_eq!(table.remove(handle), Status::Ok);
            handle = table.register(reference(0x40)).expect("the slot");
            assert_eq!(handle.generation(), generation);
        }
        assert_eq!(table.remove(handle), Status::Ok);
        let wrapped = table.register(reference(0x50)).expect("the slot");
        assert_eq!(wrapped.generation(), 1);
        assert_eq!(wrapped, old, "the generation came round to the first one");
    }

    /// A store replaces the reference of the slot and returns the one it
    /// held; the all-zero reference empties the slot without ending it.
    #[test]
    fn a_store_overwrites_the_slot_in_place() {
        let mut table = Table::default();
        let handle = table.register(reference(0x10)).expect("the slot");
        assert_eq!(table.store(handle, reference(0x20)), Ok(reference(0x10)));
        assert_eq!(table.load(handle), Ok(reference(0x20)));
        assert_eq!(table.live_slots(), 1);
        assert_eq!(
            table.store(handle, ManagedRef::from_bits(0)),
            Ok(reference(0x20))
        );
        assert_eq!(table.load(handle), Ok(ManagedRef::from_bits(0)));
        assert_eq!(table.live_slots(), 1, "an emptied slot stays a slot");
        assert_eq!(words_of(&table), [0]);
    }

    /// A handle of another shape names no slot: the zero generation, an
    /// index beyond the table, or the all-zero handle.
    #[test]
    fn a_handle_of_no_live_slot_is_refused() {
        let mut table = Table::default();
        let live = table.register(reference(0x10)).expect("the slot");
        assert_ne!(
            live,
            GlobalHandle::from_bits(0),
            "a live handle is not the all-zero one"
        );
        for stale in [
            0,
            5,
            1 << 32,
            GlobalHandle::new(0, 2).bits(),
            GlobalHandle::new(1, 1).bits(),
        ] {
            let handle = GlobalHandle::from_bits(stale);
            assert_eq!(table.load(handle), Err(Status::UnknownHandle), "{stale:#x}");
            assert_eq!(table.remove(handle), Status::UnknownHandle, "{stale:#x}");
            assert_eq!(
                table.store(handle, reference(0x20)),
                Err(Status::UnknownHandle)
            );
        }
        assert_eq!(table.live_slots(), 1);
    }

    /// A full table registers nothing and answers an internal error.
    #[test]
    fn a_full_table_refuses_a_registration() {
        let mut table = Table {
            slots: Vec::new(),
            free: Vec::new(),
            live: 0,
        };
        for index in 0..MAX_SLOTS {
            let handle = table.register(reference(index as u64)).expect("the slot");
            assert_eq!(handle.index(), index);
        }
        let full = table.register(reference(0x100));
        assert_eq!(
            full,
            Err(HeapError::Runtime(
                "the table of the global roots holds its largest number of slots (1048576)"
                    .to_owned()
            ))
        );
        assert_eq!(table.live_slots(), MAX_SLOTS);
        // A removed slot frees its index for the next registration.
        let first = GlobalHandle::new(0, 1);
        assert_eq!(table.remove(first), Status::Ok);
        let again = table.register(reference(0x200)).expect("the slot");
        assert_eq!(again.index(), 0);
        assert_eq!(again.generation(), 2);
    }
}
