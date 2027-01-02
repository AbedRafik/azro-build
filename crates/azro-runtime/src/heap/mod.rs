//! The managed heap of the runtime: the binding of Azro to MMTk and its LXR
//! plan, the layouts of its objects, its roots and its allocation path.
//!
//! The runtime allocates a string, a list container and the storage object
//! of a list, a dict container and the storage object of a dict, roots them
//! through handles, and the collector LXR reclaims them. Generated code reaches
//! the string through the ABI services R18 (the concatenation), R19 (the
//! release of a handle), R3 (the print) and R22 (the comparison of two string
//! boxes), which live in [`crate`] and call [`concat`], [`release`],
//! [`with_string_handle`] and [`with_two_string_handles`] here: it never reads
//! the bytes of a managed string itself (M7). The entries of a list
//! ([`new_list`], [`list_len`], [`list_get`], [`list_set`] and [`list_append`])
//! are Rust entries of this module: the services R23 to R27 of the ABI call
//! them through [`list_of_handle`], [`element_of_box`] and [`box_of_element`]
//! (AZ-0099, slice 4b), R3 prints a list through [`with_list_reference`], and
//! no generated code reaches the heap directly. The entries of a dict
//! ([`new_dict`], [`dict_len`], [`dict_get`], [`dict_set`] and [`dict_has`])
//! follow the same pattern for the services R28 to R32 (AZ-0099, slice 4d):
//! a key is hashed by [`hash_of_key`] and compared by the same table, which
//! fixes two keys as equal when `==` says so in the language (the decision
//! (161) of the Director); [`key_text`] prints a key for the error 18.
//!
//! The contracts:
//!
//! - **Roots are handles** (rule M1 of the ABI): a handle names a slot of the
//!   root structure of its thread ([`crate::explicit::rooted`]), and the
//!   collector scans and rewrites the live slots of that structure at every
//!   pause, so a handle survives a moving collection without a reload. A raw
//!   reference ([`ManagedRef`]) is valid only until the next collection-capable
//!   call (M2).
//! - **A module-level binding roots its value in the global table**
//!   (AZ-0149, [`globals`]): a binding outlives every frame, so the handle
//!   its box carries names a slot of [`GlobalHandle`], which the collector
//!   scans once per pause and which ends only when the binding releases it.
//!   The value is rooted in a slot of its thread before
//!   [`global_register`] or [`global_store`] names it from the table, and
//!   nothing between can pause. The entries resolve either kind of handle.
//! - **Layouts** are those of [`object`]: one header word at the object start,
//!   which is the reference, carrying the forwarding pointer for the collector
//!   and the kind and its data for the runtime.
//! - **Every word the collector may load as a slot holds a reference or zero
//!   for its whole life**: the barrier of LXR reads the old target from the
//!   slot and the pause loads the slot again, both without a check. In a
//!   storage object the `ref` words alone are slots; [`Element`] is an
//!   element as the heap stores it.
//! - **The birth rule**: a new object holds no reference count until a pause
//!   sees it rooted, so no pause may fall between its allocation and the store
//!   of its reference into a handle slot. Every allocation entry here roots
//!   the object it returns before it returns, under a debug assertion.
//! - **Field stores** go through the write barrier of LXR before the store
//!   (the slot of a container, and the `ref` words of a storage object).
//! - **An exhausted heap is an error, never a panic**: code 15
//!   `AZ_ERR_OUT_OF_MEMORY`, through [`HeapError`].
//! - **The heap is never too small**: below [`MIN_HEAP_BYTES`] the collector at
//!   the pinned revision hangs at its first allocation, so [`initialize`]
//!   refuses such a size, and R1 refuses it before, from the value of
//!   [`HEAP_BYTES_ENV`] ([`parse_heap_bytes`]).
//! - **The heap of a process starts once**: [`initialize`] creates it once and
//!   a start while it lives is idempotent; [`shutdown`] stops its GC workers
//!   and joins them under a watchdog, and a start after it is refused at
//!   once, by name, before any lock, join or collection (AZ-0179).
//! - **One bound state per thread**: a thread parks one state and blocks for
//!   the pause, so [`bind`] refuses a second state on a thread that holds one
//!   by name, and [`unbind`] marks its entry, which every pause then skips
//!   (AZ-0197). The end of a thread marks the entry of its state the same
//!   way, and a bound state that is dropped unbinds itself first, so that its
//!   buffers reach the collector; a state that was unbound is refused a
//!   rebinding by its real cause (AZ-0205, AZ-0206).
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
mod globals;
#[cfg(all(unix, feature = "managed-heap"))]
mod state;

pub use error::HeapError;
#[cfg(not(all(unix, feature = "managed-heap")))]
pub use fallback::{
    bind, box_of_element, class_base, class_descriptor, class_descriptor_of, class_of_handle,
    collect, concat, dict_at, dict_get, dict_has, dict_len, dict_of_handle, dict_reference,
    dict_set, element_of_box, environment_descriptor, environment_descriptor_of, environment_get,
    environment_of_handle, global_live_slots, global_load, global_register, global_release,
    global_store, hash_of_key, initialize, instance_class, instance_field_count, instance_get,
    instance_of_handle, instance_set, is_live, key_text, list_append, list_get, list_has, list_len,
    list_map, list_of_handle, list_reference, list_set, load_slot, new_class, new_dict,
    new_environment, new_instance, new_list, new_string, new_tuple, release, same_object, shutdown,
    unbind, values_equal, with_dict_reference, with_list_reference, with_string_bytes,
    with_string_handle, with_string_reference, with_two_string_handles,
};
#[cfg(all(unix, feature = "managed-heap"))]
pub use globals::GlobalHandle;
#[cfg(all(unix, feature = "managed-heap"))]
pub use imp::{
    bind, box_of_element, class_base, class_descriptor, class_descriptor_of, class_of_handle,
    collect, concat, dict_at, dict_get, dict_has, dict_len, dict_of_handle, dict_reference,
    dict_set, element_of_box, environment_descriptor, environment_descriptor_of, environment_get,
    environment_of_handle, global_live_slots, global_load, global_register, global_release,
    global_store, hash_of_key, initialize, instance_class, instance_field_count, instance_get,
    instance_of_handle, instance_set, is_live, key_text, list_append, list_get, list_has, list_len,
    list_map, list_of_handle, list_reference, list_set, load_slot, new_class, new_dict,
    new_environment, new_instance, new_list, new_string, new_tuple, release, same_object, shutdown,
    unbind, values_equal, with_dict_reference, with_list_reference, with_string_bytes,
    with_string_handle, with_string_reference, with_two_string_handles,
};
pub use size::{HEAP_BYTES_ENV, HeapSizeError, parse_heap_bytes};

/// Whether this build carries a managed heap: the feature is on and the
/// target is one MMTk implements.
pub const HEAP_SUPPORTED: bool = heap_supported();

/// What the binding does with an allocation MMTk could not satisfy, and the
/// decision for a kind of error (the tests of condition C1).
#[cfg(all(unix, feature = "managed-heap"))]
pub use binding::{OutOfMemory, abort_critical_out_of_memory, out_of_memory_decision};
#[cfg(not(all(unix, feature = "managed-heap")))]
pub use fallback::{collection_count, report_collections};
/// The environment variable of the test hook of the heap: when set, every
/// allocation is preceded by a forced collection (read once, at the first
/// initialisation; nothing is ever written).
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::COLLECT_BEFORE_ALLOC_ENV;
/// The environment variable of the report of the collections (R66): when it
/// is set, the runtime prints the number of collections after the output of
/// the program (read once, at the first initialisation; nothing is ever
/// written). A target without a heap has no report.
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::REPORT_COLLECTIONS_ENV;
/// Whether the test hook of the heap is on. Off on a target without a heap.
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::collect_before_alloc;
/// The number of thread states bound to the heap as mutators (the tests of
/// condition C2).
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::number_of_mutators;
/// The number of collections the managed heap of the process has run, and
/// whether their report was asked (R66). Zero and false without a heap.
#[cfg(all(unix, feature = "managed-heap"))]
pub use state::{collection_count, report_collections};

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
/// smallest heaps hang at the first allocation already). The limit depends on
/// the workload and is not monotonic in the size. The number is the smallest
/// size at which no workload hung, measured on 2027-01-01 with the test
/// `the_table_of_every_size` (AZ-0211): twenty-six workloads of the heap's
/// tests at every size from 64 KiB to 312 KiB by 4 KiB, three repetitions per
/// point, and ten from 304 KiB to 312 KiB for every workload. At 64 and 68
/// KiB every workload hangs at its first allocation; a loop of large objects
/// and small strings hangs at every size from 72 to 168 KiB; a small string
/// asked beside a kept string of 128 KiB hangs at 180 to 224 KiB; two strings
/// of 100 KiB kept and a small string asked beside them hang at 272 to 300
/// KiB and from 144 to 192 KiB (at 260 to 268 KiB that small string is
/// refused with the error 15): the workload that binds the minimum is that
/// one, at 300 KiB. From 304 KiB to 312 KiB no workload of the table hung,
/// and a request the heap cannot hold is the error 15. The minimum guards
/// the measured workloads, not every program: 216 to 224 KiB of kept large
/// strings and then a small string hang from 304 to 320 KiB and are served at
/// 332 KiB. The number is a multiple of the page of MMTk (4 KiB), the unit
/// the heap is counted in. At this size a string is allocated and
/// survives a collection, a loop of garbage is collected, large objects are
/// served, and live data that fills the heap is refused with the error 15
/// (the test `the_smallest_heap_allocates_and_collects`). A large object
/// asked while the heap keeps data the collection cannot reclaim is refused by
/// the runtime before MMTk is asked (`imp::large_object_fits`, AZ-0173):
/// asked of MMTk, the request never returns at the pinned revision, whatever
/// the size of the heap.
pub const MIN_HEAP_BYTES: usize = 304 * 1024;

/// For the tests: the bytes MMTk accounts as free and as total, or `None`
/// The longest string of the language, in characters (RUNTIME_ABI.md 3.2,
/// the interpreter's LIM-1): a concatenation whose result would be longer is
/// the error 13, tested before anything is allocated.
pub const STRING_CHAR_LIMIT: usize = 10_000_000;

/// The most elements a managed collection holds, as the retired interpreter
/// limited a list to 1,000,000 elements. The heap keeps the limit as a
/// guardrail: a storage object is never asked for beyond it, so its size
/// follows from a capacity the entries have bounded. A list that would pass
/// it is the error 13, tested before anything is allocated.
pub const COLLECTION_LIMIT: usize = 1_000_000;

/// The capacity of the storage a list starts with, in elements (D-C4 of the
/// plan of the collections): the smallest power of two that spares a growth
/// to a short list, so the total cost of the growths stays proportional to
/// the number of elements stored. R23 asks for `max(count, 4)`.
pub const FIRST_LIST_CAPACITY: usize = 4;

/// The capacity of the storage a dict starts with, in entries (D-C4 of the
/// plan of the collections): a power of two, so the start of a probe is the
/// low bits of the hash, and large enough that a short dict never grows. A
/// dict grows when its live entries reach seven eighths of its capacity, by
/// doubling, at most to [`MAX_DICT_CAPACITY`]. R28 asks for
/// `max(2 × count rounded up to a power of two, 8)`, within that bound.
pub const FIRST_DICT_CAPACITY: usize = 8;

/// The largest capacity of the storage of a dict: the smallest power of two
/// that holds [`COLLECTION_LIMIT`] entries (2^20), since the start of a
/// probe is the low bits of the hash of a key, which needs a power of two
/// (D-C4). The guardrail of a list in the shape a dict takes (F6 of the
/// review VERIFY-53): a creation and a growth ask for nothing above it, so
/// a dict never holds the 2^21 entries of a storage of about 119.5 MB. The
/// limit of the count leaves more than 48,000 slots free at that capacity,
/// so a probe always meets a free slot.
pub const MAX_DICT_CAPACITY: usize = COLLECTION_LIMIT.next_power_of_two();

/// The deepest nesting of containers the comparison of two values walks
/// (R35, AZ-0099 slice 4e): a path of nested lists and dicts that meets no
/// pair of references to one object is refused with the error 9 at this
/// depth, where the walk would not end on two distinct containers that each
/// contain the other. A value nested less deeply compares as the language
/// says; the identity of two references ends a path first.
pub const MAX_COMPARISON_DEPTH: usize = 512;

/// The bits of a handle that name no slot: the payload of an absent box of
/// kind `AZVK_STR`. The release of this handle does nothing.
pub const NO_HANDLE: u64 = 0;

/// An element of a managed collection as the heap stores it: the triple
/// (`meta`, `payload`, `reference`) of one entry of a storage object.
///
/// A box of a kind that carries no handle (`int`, `float`, `bool`, `none`,
/// `str` static, `function`, native function) is stored as its two words,
/// with `reference` zero. A box of a kind that carries a handle (`str`,
/// `list`, `dict`, `class`, `instance`, a closure) is stored as its kind
/// alone in `meta`, `payload` zero, and the **reference** of its object in
/// `reference`, never its handle: the collector rewrites the reference word
/// when the object moves, which it could not do for a handle.
///
/// The entries trust the caller for the consistency of the three words, as
/// they trust a [`ManagedRef`]: the services of the ABI build an element from
/// a box, resolving its handle through the slot it names. A non-zero
/// `reference` must name a live object of the heap, for the collector follows
/// every reference word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Element {
    /// The `meta` word of the box of the element.
    pub meta: u64,
    /// The `payload` of the box when its kind carries no handle; zero
    /// otherwise.
    pub payload: u64,
    /// The reference of the object of the element when its kind carries a
    /// handle; zero otherwise. As any reference, it is valid until the next
    /// collection-capable call (M2); the entries that return an element
    /// collect nothing.
    pub reference: ManagedRef,
}

impl Element {
    /// The element of the two words of a box whose kind carries no handle.
    #[must_use]
    pub const fn immediate(meta: u64, payload: u64) -> Self {
        Self {
            meta,
            payload,
            reference: ManagedRef::from_bits(0),
        }
    }

    /// The element of a box whose kind carries a handle: the kind alone, and
    /// the reference of its object.
    #[must_use]
    pub const fn referenced(kind: u8, reference: ManagedRef) -> Self {
        Self {
            meta: kind as u64,
            payload: 0,
            reference,
        }
    }
}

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

/// The type a handle to a dict container names: `AZVK_DICT` (7). A
/// `Rooted<ManagedDict>` carries the handle; the type itself has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedDict;

/// The type a handle to the environment of a closure names
/// ([`crate::kind::ENVIRONMENT`], 26): the captured values of a lambda, read
/// by value where the lambda was written (AZ-0066, slice 2). A
/// `Rooted<ManagedEnvironment>` carries the handle; the type itself has no
/// value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedEnvironment;

/// The type a handle to a class object names ([`crate::kind::CLASS`], 11):
/// the class of AZ-0158, a managed object over a static class descriptor. A
/// `Rooted<ManagedClass>` carries the handle; the type itself has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedClass;

/// The type a handle to an instance names ([`crate::kind::INSTANCE`], 12): an
/// object of AZ-0158 laid out as the environment, over the reference of its
/// class object and one element slot per field. A `Rooted<ManagedInstance>`
/// carries the handle; the type itself has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ManagedInstance;

/// The reference of a managed object as the collector sees it: the address of
/// its header word, or zero for no object. It rides in the slot of a handle.
pub use crate::explicit::rooted::ManagedRef;
