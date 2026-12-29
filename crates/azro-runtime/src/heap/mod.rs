//! The managed heap of the runtime: the binding of Azro to MMTk and its LXR
//! plan, the layouts of its objects, its roots and its allocation path.
//!
//! The runtime allocates two kinds of managed object (a string and a list
//! container), roots them through handles, and the collector LXR reclaims
//! them. Generated code reaches the string through the ABI services R18 (the
//! concatenation), R19 (the release of a handle), R3 (the print) and R22 (the
//! comparison of two string boxes), which live in [`crate`] and call
//! [`concat`], [`release`], [`with_string_handle`] and
//! [`with_two_string_handles`] here: it never reads the bytes of a managed
//! string itself (M7).
//!
//! The contracts:
//!
//! - **Roots are handles** (rule M1 of the ABI): a handle names a slot of the
//!   root structure of its thread ([`crate::explicit::rooted`]), and the
//!   collector scans and rewrites the live slots of that structure at every
//!   pause, so a handle survives a moving collection without a reload. A raw
//!   reference ([`ManagedRef`]) is valid only until the next collection-capable
//!   call (M2).
//! - **Layouts** are those of [`object`]: one header word at the object start,
//!   which is the reference, carrying the forwarding pointer for the collector
//!   and the kind and its data for the runtime.
//! - **The birth rule**: a new object holds no reference count until a pause
//!   sees it rooted, so no pause may fall between its allocation and the store
//!   of its reference into a handle slot. Every allocation entry here roots
//!   the object it returns before it returns, under a debug assertion.
//! - **Field stores** go through the write barrier of LXR before the store
//!   ([`store_slot`]).
//! - **An exhausted heap is an error, never a panic**: code 15
//!   `AZ_ERR_OUT_OF_MEMORY`, through [`HeapError`].
//! - **The heap is never too small**: below [`MIN_HEAP_BYTES`] the collector at
//!   the pinned revision hangs at its first allocation, so [`initialize`]
//!   refuses such a size, and R1 refuses it before, from the value of
//!   [`HEAP_BYTES_ENV`] ([`parse_heap_bytes`]).
//! - **One heap per process**: [`initialize`] creates it once; [`shutdown`]
//!   stops its GC workers and joins them under a watchdog.
//!
//! On a target MMTk does not implement, the heap fails closed: every entry
//! refuses with [`HeapError::UnsupportedTarget`].

mod error;
#[cfg(not(all(unix, feature = "managed-heap")))]
mod fallback;
#[cfg(all(unix, feature = "managed-heap"))]
mod imp;
mod object;
mod size;
#[cfg(test)]
mod tests;

#[cfg(all(unix, feature = "managed-heap"))]
mod binding;
#[cfg(all(unix, feature = "managed-heap"))]
mod state;

pub use error::HeapError;
#[cfg(not(all(unix, feature = "managed-heap")))]
pub use fallback::{
    bind, collect, concat, initialize, is_live, load_slot, new_list, new_string, release, shutdown,
    store_slot, unbind, with_string_bytes, with_string_handle, with_two_string_handles,
};
#[cfg(all(unix, feature = "managed-heap"))]
pub use imp::{
    bind, collect, concat, initialize, is_live, load_slot, new_list, new_string, release, shutdown,
    store_slot, unbind, with_string_bytes, with_string_handle, with_two_string_handles,
};
pub use size::{HEAP_BYTES_ENV, HeapSizeError, parse_heap_bytes};

/// Whether this build carries a managed heap: the feature is on and the
/// target is one MMTk implements.
pub const HEAP_SUPPORTED: bool = heap_supported();

/// What the binding does with an allocation MMTk could not satisfy, and the
/// decision for a kind of error (the tests of condition C1).
#[cfg(all(unix, feature = "managed-heap"))]
pub use binding::{OutOfMemory, abort_critical_out_of_memory, out_of_memory_decision};
/// The environment variable of the test hook of the heap: when set, every
/// allocation is preceded by a forced collection (read once, at the first
/// initialisation; nothing is ever written).
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::COLLECT_BEFORE_ALLOC_ENV;
/// Whether the test hook of the heap is on. Off on a target without a heap.
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::collect_before_alloc;
/// The number of thread states bound to the heap as mutators (the tests of
/// condition C2).
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::number_of_mutators;

/// The mutator context of a thread bound to the heap: the allocator state and
/// the barrier of that thread, as MMTk defines them.
#[cfg(all(unix, feature = "managed-heap"))]
pub(crate) type MutatorContext = mmtk::Mutator<binding::AzroVM>;

/// Whether this target has a managed heap: MMTk implements the unix targets.
#[must_use]
pub const fn heap_supported() -> bool {
    cfg!(all(unix, feature = "managed-heap"))
}

/// The default size of the heap of a program, in bytes: the value of
/// [`HEAP_BYTES_ENV`] when the variable is not set. MMTk reserves it lazily
/// and collects when the reserved pages reach it; an allocation the heap
/// cannot hold is the error 15.
pub const DEFAULT_HEAP_BYTES: usize = 256 * 1024 * 1024;

/// The smallest heap the collector serves, in bytes. Below it the plan LXR at
/// the pinned revision of MMTk never ends a pause for some workloads: the
/// mutator is parked and the GC workers spin, so the program hangs (the
/// smallest heaps hang at the first allocation already). The limit depends
/// on the workload and is not monotonic in the size: a loop of garbage hangs
/// from 84 to 100 KiB, a large object allocated after a churn of small strings
/// hangs at sizes up to 308 KiB, while other workloads pass below. The number
/// is the smallest size at which no workload hung, in runs from it to 64 MiB
/// and at the default size; it is a multiple of the page of MMTk (4 KiB), the
/// unit the heap is counted in. At this size a string is allocated and
/// survives a collection, a loop of garbage is collected, large objects are
/// served, and live data that fills the heap is refused with the error 15
/// (the test `the_smallest_heap_allocates_and_collects`).
pub const MIN_HEAP_BYTES: usize = 312 * 1024;

/// The longest string of the language, in characters (RUNTIME_ABI.md 3.2,
/// the interpreter's LIM-1): a concatenation whose result would be longer is
/// the error 13, tested before anything is allocated.
pub const STRING_CHAR_LIMIT: usize = 10_000_000;

/// The bits of a handle that name no slot: the payload of an absent box of
/// kind `AZVK_STR`. The release of this handle does nothing.
pub const NO_HANDLE: u64 = 0;

/// One operand of the concatenation: the bytes of a static string, borrowed
/// for the call, or the bits of a handle to a managed string (M1). The
/// service reads a handle again after the allocation, since the collection
/// it may run moves the object the slot names.
#[derive(Debug, Clone, Copy)]
pub enum StringOperand<'a> {
    /// A static string: its bytes live in the executable for the whole
    /// process (ABI 3.2).
    Static(&'a [u8]),
    /// A managed string: the `payload` of its box of kind `AZVK_STR`, the
    /// bits of a `RootHandle` of the calling thread.
    Handle(u64),
}

/// The type a handle to a managed string names: `AZVK_STR` (17). A
/// `Rooted<ManagedString>` carries the handle; the type itself has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedString;

/// The type a handle to a list container names: `AZVK_LIST` (6). A
/// `Rooted<ManagedList>` carries the handle; the type itself has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedList;

/// The reference of a managed object as the collector sees it: the address of
/// its header word, or zero for no object. It rides in the slot of a handle.
pub use crate::explicit::rooted::ManagedRef;
