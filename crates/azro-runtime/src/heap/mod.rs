//! The managed heap of the runtime: the binding of Azro to MMTk and its LXR
//! plan, the layouts of its objects, its roots and its allocation path.
//!
//! This is the first slice of the heap: the runtime allocates two kinds of
//! managed object (a string and a list container), roots them through handles,
//! and the collector LXR reclaims them. Generated code reaches none of it yet;
//! the ABI services of a later slice will.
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
#[cfg(test)]
mod tests;

#[cfg(all(unix, feature = "managed-heap"))]
mod binding;
#[cfg(all(unix, feature = "managed-heap"))]
mod state;

pub use error::HeapError;
#[cfg(not(all(unix, feature = "managed-heap")))]
pub use fallback::{
    bind, collect, initialize, is_live, load_slot, new_list, new_string, shutdown, store_slot,
    unbind, with_string_bytes,
};
#[cfg(all(unix, feature = "managed-heap"))]
pub use imp::{
    bind, collect, initialize, is_live, load_slot, new_list, new_string, shutdown, store_slot,
    unbind, with_string_bytes,
};

/// Whether this build carries a managed heap: the feature is on and the
/// target is one MMTk implements.
pub const HEAP_SUPPORTED: bool = heap_supported();

/// The mutator context of a thread bound to the heap: the allocator state and
/// the barrier of that thread, as MMTk defines them.
#[cfg(all(unix, feature = "managed-heap"))]
pub(crate) type MutatorContext = mmtk::Mutator<binding::AzroVM>;

/// Whether this target has a managed heap: MMTk implements the unix targets.
#[must_use]
pub const fn heap_supported() -> bool {
    cfg!(all(unix, feature = "managed-heap"))
}

/// The default size of the heap of a program, in bytes. MMTk reserves it
/// lazily and collects when the reserved pages reach it; an allocation the
/// heap cannot hold is the error 15.
pub const DEFAULT_HEAP_BYTES: usize = 256 * 1024 * 1024;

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
