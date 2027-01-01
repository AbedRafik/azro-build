//! The entries of the managed heap on a target MMTk supports.
//!
//! An entry that receives a thread state stores its code and text there when
//! it fails (6.1) and returns the error; nothing unwinds. An allocation MMTk
//! cannot satisfy is the error 15: MMTk calls `out_of_memory`, which returns,
//! and `alloc` returns a zero address that the entry reports.
//!
//! The birth rule guards every allocation: between the return of `alloc` and
//! the store of the new reference into a handle slot, the thread carries a
//! mark that `block_for_gc` asserts against, so a pause can never sweep an
//! object that is born and not yet rooted.
//!
//! The string services of the ABI (R18, R19 and R3 on a managed string) call
//! [`concat`], [`release`] and [`with_string_handle`]: a concatenation reads
//! its operands through their handles again after its allocation, because
//! the collection that allocation may run moves them.
//!
//! The entries of a list ([`new_list`], [`list_len`], [`list_get`],
//! [`list_set`] and [`list_append`]) keep its elements in a storage object,
//! one entry of three words per element. A reference word is written through
//! the barrier of LXR before its store, as the slot of a container is
//! ([`store_storage`]); the other words are never slots. The growth of
//! [`list_append`] allocates one storage object and copies the elements into
//! it, and the old storage is left to the collector. The services of a list
//! of the ABI (R23 to R27) reach them through [`list_of_handle`], which reads
//! the list a box of generated code names, [`element_of_box`], which resolves
//! the box of a value into the element the heap stores, and
//! [`box_of_element`], which roots a reference element in a new handle for
//! generated code (the rule of the handle); R3 prints a list through
//! [`with_list_reference`] and [`with_string_reference`].
//!
//! A handle of generated code names a slot of the root structure of the
//! calling thread or, for the value of a module-level binding, a slot of the
//! global root table (AZ-0149, [`super::globals`]): every entry resolves
//! either kind through [`reference_of_handle`], and [`global_register`],
//! [`global_store`], [`global_load`] and [`global_release`] are the entries
//! of the table.

use std::sync::atomic::Ordering;

use mmtk::util::{Address, ObjectReference};
use mmtk::{AllocationSemantics, Mutator, memory_manager};

use super::HeapError;
use super::StringOperand;
use super::binding::{AzroSlot, AzroVM};
use super::globals::{self, GlobalHandle};
use super::object::{self, DICT_SLOT_OFFSET, HEADER_BYTES, LIST_SLOT_OFFSET};
use super::state;
use super::{
    COLLECTION_LIMIT, Element, FIRST_LIST_CAPACITY, MAX_COMPARISON_DEPTH, MAX_DICT_CAPACITY,
    ManagedClass, ManagedDict, ManagedEnvironment, ManagedInstance, ManagedList, ManagedString,
    NO_HANDLE, STRING_CHAR_LIMIT,
};
use crate::explicit::rooted::{ManagedRef, RootHandle, Rooted};
use crate::explicit::status::Status;
use crate::{AzroThread, AzroValue, kind};

/// Creates the collector of the process with the plan LXR and a heap of
/// `heap_bytes`, and starts its GC workers. The first call creates it; a
/// call while the heap lives is idempotent and leaves `heap_bytes` alone.
/// The heap of a process starts once (AZ-0179): a start after [`shutdown`]
/// is refused at once, by name (`HeapError::Runtime`), before any lock, join
/// or collection.
pub fn initialize(heap_bytes: usize) -> Result<(), HeapError> {
    state::initialize(heap_bytes)
}

/// The cause of the refusal of a rebinding of an unbound state (AZ-0206).
const UNBOUND_STATE: &str = "a state that was unbound: the ABI invalidates it at R2";

/// Binds the thread of `ctx` as a mutator of the heap (the edge of R1). The
/// thread state must not move until [`unbind`] on the same thread: the
/// collector knows the thread by the address of its state. A thread state
/// that is bound already is refused with an internal error (condition C2 of
/// the review of VERIFY-18): a second registration of one state would make
/// the next pause wait for a parking that never comes. One bound state per
/// thread (AZ-0197): a thread that holds a bound state already is refused a
/// second one with [`HeapError::Unavailable`] naming the cause, and the
/// first state stays bound. A state that was unbound is refused a rebinding
/// by its real cause (AZ-0206): the ABI invalidates a thread state at R2.
pub fn bind(ctx: &mut AzroThread) -> Result<(), HeapError> {
    if ctx.mutator_mut().is_some() {
        return Err(fail(
            ctx,
            HeapError::Runtime("the thread is bound to the managed heap already".to_owned()),
        ));
    }
    if ctx.was_unbound() {
        return Err(fail(
            ctx,
            HeapError::Unavailable {
                cause: Some(UNBOUND_STATE),
            },
        ));
    }
    state::bind(ctx).map_err(|error| fail(ctx, error))
}

/// Ends the mutator of the thread of `ctx` (the edge of R2): its mutator
/// context is taken off the state, its buffers are flushed into the
/// collector, and from the call no pause waits for the state (AZ-0197), its
/// entries answer `HeapError::Unavailable` and a rebinding is refused by name
/// (AZ-0206). [`shutdown`] follows.
pub fn unbind(ctx: &mut AzroThread) {
    state::unbind(ctx);
}

/// Stops the GC workers and joins them under a watchdog (the edge of R2).
/// After it every entry of the heap refuses and a start is refused at once
/// by name: the heap of a process starts once (AZ-0179). The thread states
/// are freed by the caller once this has returned.
pub fn shutdown() -> Result<(), HeapError> {
    state::shutdown()
}

/// Allocates a managed string holding `bytes` and roots it in a new handle
/// slot of `ctx`: the object is reachable from the call on. An exhausted heap
/// is [`HeapError::OutOfMemory`].
pub fn new_string(ctx: &mut AzroThread, bytes: &[u8]) -> Result<Rooted<ManagedString>, HeapError> {
    let address = alloc_object(
        ctx,
        kind::STR,
        bytes.len() as u64,
        object::string_bytes(bytes.len()),
        |address| {
            let payload = address + HEADER_BYTES;
            let padding = object::round_up_to_word(bytes.len()) - bytes.len();
            // SAFETY: `address` is the start of an allocation that covers the
            // header word, the bytes and the padding.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    payload.to_mut_ptr::<u8>(),
                    bytes.len(),
                );
                std::ptr::write_bytes(payload.to_mut_ptr::<u8>().add(bytes.len()), 0, padding);
            }
        },
    )?;
    Ok(root_new_object(ctx, address))
}

/// Reads the bytes of the managed string `string` names, through its handle.
/// The slice is borrowed from the heap for the call only: it is valid until the
/// next collection-capable call (rule M2), which `read` cannot make.
pub fn with_string_bytes<R>(
    ctx: &mut AzroThread,
    string: &Rooted<ManagedString>,
    read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    let reference = string.load(ctx).map_err(unknown_handle)?;
    let bytes = match string_bytes_at(ctx, reference) {
        Ok(bytes) => bytes,
        Err(error) => return Err(fail(ctx, error)),
    };
    Ok(read(bytes))
}

/// Reads the bytes of the managed string the handle `handle` names (the
/// `payload` of a box of kind `AZVK_STR`), for the call only (M2): what R3
/// prints (M7). A handle that names no live slot, or the slot of an object of
/// another kind, is an internal error of the runtime.
pub fn with_string_handle<R>(
    ctx: &mut AzroThread,
    handle: u64,
    read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    let reference = string_reference(ctx, handle).map_err(|error| fail(ctx, error))?;
    let bytes = match string_bytes_at(ctx, reference) {
        Ok(bytes) => bytes,
        Err(error) => return Err(fail(ctx, error)),
    };
    Ok(read(bytes))
}

/// Reads the bytes of the two managed strings the handles `a` and `b` name
/// (the `payload` of two boxes of kind `AZVK_STR`) together, for the call
/// only (M2): what R22 compares. Nothing here collects, so both slices hold
/// at once, each read through its own slot (M1): a pause that moved either
/// object before the call changed the slot, never the handle. A handle that
/// names no live slot, or the slot of an object of another kind, is an
/// internal error of the runtime.
pub fn with_two_string_handles<R>(
    ctx: &mut AzroThread,
    a: u64,
    b: u64,
    read: impl FnOnce(&[u8], &[u8]) -> R,
) -> Result<R, HeapError> {
    let a = string_reference(ctx, a).map_err(|error| fail(ctx, error))?;
    let b = string_reference(ctx, b).map_err(|error| fail(ctx, error))?;
    let a_bytes = match string_bytes_at(ctx, a) {
        Ok(bytes) => bytes,
        Err(error) => return Err(fail(ctx, error)),
    };
    let b_bytes = match string_bytes_at(ctx, b) {
        Ok(bytes) => bytes,
        Err(error) => return Err(fail(ctx, error)),
    };
    Ok(read(a_bytes, b_bytes))
}

/// Ends the root the handle `handle` names (R19): its slot is removed at the
/// call, so the object is reachable no longer from it. [`NO_HANDLE`] names no
/// slot and is accepted: generated code releases a handle slot of its frame
/// that a branch left empty. A handle that names no live slot, because it
/// was removed or belongs to another thread, is refused: a root is removed
/// exactly once. The handle of a module-level binding is refused too
/// (AZ-0149): a frame releases the handles it registered alone (the rule of
/// the handle), and the binding ends its root through [`global_release`].
pub fn release(ctx: &mut AzroThread, handle: u64) -> Result<(), HeapError> {
    if handle == NO_HANDLE {
        return Ok(());
    }
    if GlobalHandle::is_global(handle) {
        return Err(fail(
            ctx,
            HeapError::Runtime(
                "the handle names a slot of a module-level binding, which a frame does not release"
                    .to_owned(),
            ),
        ));
    }
    match ctx.roots_mut().remove(RootHandle::from_bits(handle)) {
        Status::Ok => Ok(()),
        status => Err(fail(
            ctx,
            HeapError::Runtime(format!("the handle names no live slot ({status:?})")),
        )),
    }
}

/// Roots the value the handle `handle` names in a new slot of the global
/// root table (AZ-0149), and returns the bits of the [`GlobalHandle`] that
/// names the slot: the `payload` of the box of a module-level binding.
/// `handle` names a live slot of the root structure of `ctx`, or a slot of
/// the table itself (a value rooted for a second binding); its object must
/// be of a kind that carries a handle. The value is rooted before the call
/// and after it, and nothing between can pause, since the entry allocates
/// nothing (the birth rule). The handle `handle` stays: its owner releases
/// it as before. An exhausted table is an internal error. The caller is a
/// thread bound as a mutator (V-6 of the review VERIFY-66): the table grows or
/// frees a slot only from a mutator, which parks at a pause while the
/// collector holds the addresses of the live slots; a thread state that is
/// not bound is refused and registers nothing.
pub fn global_register(ctx: &mut AzroThread, handle: u64) -> Result<u64, HeapError> {
    state::mmtk().map_err(|error| fail(ctx, error))?;
    bound_mutator(ctx)?;
    let reference = handle_carrying_reference(ctx, handle).map_err(|error| fail(ctx, error))?;
    globals::register(reference)
        .map(|handle| handle.bits())
        .map_err(|error| fail(ctx, error))
}

/// Overwrites the slot the global handle `handle` names with the value the
/// handle `source` names: the assignment of a new managed value to a
/// module-level binding. `source` names a live slot of the root structure of
/// `ctx` or of the table, and the value is rooted in that slot before the
/// store and in the global slot after it; nothing between can pause, since
/// the entry allocates nothing (the birth rule). [`NO_HANDLE`] as `source`
/// empties the slot, the way a binding takes a value of a kind that carries
/// no handle. The value the slot held is rooted by it no longer: a later
/// pause reclaims it, unless another slot names it. A handle that is not a
/// global handle, or that names no live slot, is an internal error. The kind
/// of the source is checked as [`global_register`] checks it (V-2 of the
/// review VERIFY-66): a value of a kind that carries no handle is refused and
/// the slot keeps its value. The caller is a bound mutator (V-6).
pub fn global_store(ctx: &mut AzroThread, handle: u64, source: u64) -> Result<(), HeapError> {
    state::mmtk().map_err(|error| fail(ctx, error))?;
    bound_mutator(ctx)?;
    let handle = global_handle(ctx, handle)?;
    let value = if source == NO_HANDLE {
        ManagedRef::from_bits(0)
    } else {
        handle_carrying_reference(ctx, source).map_err(|error| fail(ctx, error))?
    };
    globals::store(handle, value)
        .map(|_| ())
        .map_err(|status| fail(ctx, unknown_handle(status)))
}

/// The reference the global handle `handle` names, through its slot (M1);
/// the reference is valid until the next collection-capable call (M2). A
/// handle that is not a global handle, or that names no live slot, is an
/// internal error. Allocates nothing, never collects (M3). The caller is a
/// bound mutator (V-6 of the review VERIFY-66).
pub fn global_load(ctx: &mut AzroThread, handle: u64) -> Result<ManagedRef, HeapError> {
    state::mmtk().map_err(|error| fail(ctx, error))?;
    bound_mutator(ctx)?;
    let handle = global_handle(ctx, handle)?;
    globals::load(handle).map_err(|status| fail(ctx, unknown_handle(status)))
}

/// Ends the global root the handle `handle` names: its slot is removed at
/// the call, so the value it held is reclaimed by a later pause, unless
/// another slot names it. A handle that is not a global handle, or that names
/// no live slot, is refused: a root is removed exactly once. Allocates
/// nothing, never collects (M3). The caller is a bound mutator (V-6 of the
/// review VERIFY-66).
pub fn global_release(ctx: &mut AzroThread, handle: u64) -> Result<(), HeapError> {
    state::mmtk().map_err(|error| fail(ctx, error))?;
    bound_mutator(ctx)?;
    let handle = global_handle(ctx, handle)?;
    match globals::remove(handle) {
        Status::Ok => Ok(()),
        status => Err(fail(ctx, unknown_handle(status))),
    }
}

/// The number of live slots of the global root table of the process.
pub fn global_live_slots() -> usize {
    globals::live_slots()
}

/// The global handle whose bits are `handle`, or the error of a handle that
/// is not one.
fn global_handle(ctx: &mut AzroThread, handle: u64) -> Result<GlobalHandle, HeapError> {
    if !GlobalHandle::is_global(handle) {
        return Err(fail(
            ctx,
            HeapError::Runtime(format!(
                "the handle {handle:#x} does not name a slot of a module-level binding"
            )),
        ));
    }
    Ok(GlobalHandle::from_bits(handle))
}

/// The reference the handle `handle` of a box of generated code names,
/// through the slot it names (M1): a slot of the root structure of `ctx`, or
/// a slot of the global root table when the handle is a global one
/// (AZ-0149). The reference is valid until the next collection-capable call
/// (M2). A handle that names no live slot is an internal error of the
/// runtime. Allocates nothing, never collects (M3).
fn reference_of_handle(ctx: &AzroThread, handle: u64) -> Result<ManagedRef, HeapError> {
    if GlobalHandle::is_global(handle) {
        globals::load(GlobalHandle::from_bits(handle)).map_err(unknown_handle)
    } else {
        ctx.roots()
            .load(RootHandle::from_bits(handle))
            .map_err(unknown_handle)
    }
}

/// The reference of the list container the handle of `list` names, through
/// its slot (M1): a slot of the root structure of the calling thread or a
/// slot of the global root table (AZ-0149). The identity of a list for a
/// caller that tracks the containers it is formatting. The kind is read from
/// the object, not from the wrapper. Allocates nothing, never collects (M3).
pub fn list_reference(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
) -> Result<ManagedRef, HeapError> {
    sequence_container(ctx, list)
}

/// The reference of the dict container the handle of `dict` names, through
/// its slot (M1), as [`list_reference`] reads a list. Allocates nothing,
/// never collects (M3).
pub fn dict_reference(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
) -> Result<ManagedRef, HeapError> {
    dict_container(ctx, dict)
}

/// The reference the handle `handle` names when its object is of a kind that
/// carries a handle (`AZVK_STR`, `AZVK_LIST`, `AZVK_DICT`, `AZVK_CLASS`,
/// `AZVK_INSTANCE`, the environment of a closure): what the global root
/// table accepts ([`global_register`] and [`global_store`], which check the
/// kind of their source alike; V-2 of the review VERIFY-66). A value of
/// another kind is refused and nothing is written.
fn handle_carrying_reference(ctx: &AzroThread, handle: u64) -> Result<ManagedRef, HeapError> {
    let reference = reference_of_handle(ctx, handle)?;
    let address = address_of(reference)?;
    if !matches!(
        object::header_kind(header_at(address)),
        kind::STR
            | kind::LIST
            | kind::TUPLE
            | kind::DICT
            | kind::ENVIRONMENT
            | kind::CLASS
            | kind::INSTANCE
    ) {
        return Err(HeapError::Runtime(
            "a value of a kind that carries no handle was given to the global root table"
                .to_owned(),
        ));
    }
    Ok(reference)
}

/// Builds the string `a` followed by `b` on the managed heap and roots it in
/// a new handle slot of `ctx` (R18): the object is reachable from the call on.
/// The result is the root and the byte length of the string, which R18 writes
/// into the box `AZVK_STR` it returns (the length above the kind byte, as the
/// box `AZVK_STR_STATIC` carries it). The length of the result is tested
/// against [`STRING_CHAR_LIMIT`] before anything is allocated (the error 13);
/// an exhausted heap is [`HeapError::OutOfMemory`], after every collection
/// MMTk could run.
pub fn concat(
    ctx: &mut AzroThread,
    a: StringOperand<'_>,
    b: StringOperand<'_>,
) -> Result<(Rooted<ManagedString>, usize), HeapError> {
    let lengths = {
        let ctx: &AzroThread = ctx;
        let a_bytes = operand_bytes(ctx, a);
        let b_bytes = operand_bytes(ctx, b);
        a_bytes.and_then(|a_bytes| {
            let b_bytes = b_bytes?;
            let total = a_bytes.len().checked_add(b_bytes.len());
            let characters = characters_of(a_bytes).checked_add(characters_of(b_bytes));
            match (total, characters) {
                (Some(total), Some(characters)) if characters <= STRING_CHAR_LIMIT => Ok(total),
                (_, Some(_)) => Err(HeapError::SizeLimit {
                    limit: STRING_CHAR_LIMIT,
                }),
                _ => Err(HeapError::Runtime(
                    "the length of a string overflows".to_owned(),
                )),
            }
        })
    };
    let total = lengths.map_err(|error| fail(ctx, error))?;
    let size = object::string_bytes(total);
    let address = alloc_object(ctx, kind::STR, total as u64, size, |address| {
        // SAFETY: the allocation covers `size` bytes: the header word, then
        // the bytes and the padding, which are zeroed here.
        unsafe {
            std::ptr::write_bytes(
                (address + HEADER_BYTES).to_mut_ptr::<u8>(),
                0,
                size - HEADER_BYTES,
            );
        }
    })?;
    let result = root_new_object::<ManagedString>(ctx, address);
    let target = result.load(ctx).map_err(unknown_handle)?;
    let target = address_of(target).map_err(|error| fail(ctx, error))?;
    // The allocation may have run a collection that moved the operands: their
    // handles name the new addresses, so they are read again here (M1, M2).
    let copied = {
        let ctx: &AzroThread = ctx;
        let operands =
            operand_bytes(ctx, a).and_then(|a_bytes| Ok((a_bytes, operand_bytes(ctx, b)?)));
        match operands {
            Ok((a_bytes, b_bytes)) => {
                // SAFETY: `target` is the start of the new string, live and
                // rooted, whose payload covers `total` bytes followed by zero
                // padding; the source slices are live for the call and do
                // not overlap the new object.
                unsafe {
                    let payload = (target + HEADER_BYTES).to_mut_ptr::<u8>();
                    std::ptr::copy_nonoverlapping(a_bytes.as_ptr(), payload, a_bytes.len());
                    std::ptr::copy_nonoverlapping(
                        b_bytes.as_ptr(),
                        payload.add(a_bytes.len()),
                        b_bytes.len(),
                    );
                }
                Ok(())
            }
            Err(error) => Err(error),
        }
    };
    copied.map_err(|error| fail(ctx, error))?;
    Ok((result, total))
}

/// The number of characters of a UTF-8 string: its bytes that do not
/// continue a sequence.
fn characters_of(bytes: &[u8]) -> usize {
    bytes.iter().filter(|byte| *byte & 0xC0 != 0x80).count()
}

/// The bytes of `operand`, borrowed for the call (M2): the static bytes, or
/// those of the managed string its handle names, read through the slot.
fn operand_bytes<'s>(
    ctx: &'s AzroThread,
    operand: StringOperand<'s>,
) -> Result<&'s [u8], HeapError> {
    match operand {
        StringOperand::Static(bytes) => Ok(bytes),
        StringOperand::Handle(handle) => {
            let reference = string_reference(ctx, handle)?;
            string_bytes_at(ctx, reference)
        }
    }
}

/// The reference of the managed string the handle names, through its slot
/// (M1); the reference is valid until the next collection-capable call (M2).
fn string_reference(ctx: &AzroThread, handle: u64) -> Result<ManagedRef, HeapError> {
    let reference = reference_of_handle(ctx, handle)?;
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != kind::STR {
        return Err(HeapError::Runtime(
            "a handle to a string names another kind".to_owned(),
        ));
    }
    Ok(reference)
}

/// The bytes of the live managed string `reference` names, borrowed for as
/// long as `ctx` is shared: no collection-capable call can run meanwhile
/// (M2).
fn string_bytes_at(_ctx: &AzroThread, reference: ManagedRef) -> Result<&[u8], HeapError> {
    let address = address_of(reference)?;
    let word = header_at(address);
    if object::header_kind(word) != kind::STR {
        return Err(HeapError::Runtime(
            "a handle to a string names another kind".to_owned(),
        ));
    }
    let length = object::header_data(word) as usize;
    // SAFETY: the object is live while its handle roots it, and its `length`
    // bytes follow its header word.
    Ok(unsafe { std::slice::from_raw_parts((address + HEADER_BYTES).to_ptr::<u8>(), length) })
}

/// Creates a list holding no element, with a storage object of `capacity`
/// elements, and roots its container in a new handle slot of `ctx`: the list
/// is reachable from the call on. The container's count is zero and its slot
/// names the storage; the storage is zero over its whole extent, so every
/// reference word reads zero until a store (A3 of the plan).
///
/// The birth rule is kept twice (D-C11): the container is rooted before the
/// storage is allocated, since that allocation may run a pause, and the
/// storage is rooted in a temporary handle until the slot of the container
/// names it through the barrier. A capacity over [`COLLECTION_LIMIT`] is the
/// error 13, tested before anything is allocated. An exhausted heap is
/// [`HeapError::OutOfMemory`]; when the storage cannot be allocated, the
/// handle of the container is released first, so the creation roots nothing
/// (A4) and the container, unreachable, is reclaimed by a later pause.
pub fn new_list(ctx: &mut AzroThread, capacity: usize) -> Result<Rooted<ManagedList>, HeapError> {
    if capacity > COLLECTION_LIMIT {
        return Err(fail(
            ctx,
            HeapError::SizeLimit {
                limit: COLLECTION_LIMIT,
            },
        ));
    }
    let container = alloc_object(ctx, kind::LIST, 0, object::LIST_BYTES, |address| {
        // SAFETY: the allocation covers the header word and the slot.
        unsafe { (address + LIST_SLOT_OFFSET).store(0u64) };
    })?;
    let container = root_new_object::<ManagedList>(ctx, container);
    let storage = match alloc_storage(ctx, capacity) {
        Ok(address) => address,
        Err(error) => {
            // A4: nothing stays rooted for a list that was not created. The
            // error of the allocation stays the error of the thread state.
            let _ = container.remove(ctx);
            return Err(fail(ctx, error));
        }
    };
    let rooted_storage = root_new_object::<ManagedList>(ctx, storage);
    let storage = ManagedRef::from_bits(storage.as_usize() as u64);
    let named = container
        .load(ctx)
        .map_err(unknown_handle)
        .and_then(|container| store_storage(ctx, container, storage));
    // The slot of the container names the storage from here on: the
    // temporary handle ends, and no pause can have fallen in between.
    let _ = rooted_storage.remove(ctx);
    // C4 of the review VERIFY-32: on the path where the slot was not stored,
    // the handle of the container ends before the error return, so a creation
    // that fails roots nothing (A4), whatever the failure.
    if let Err(error) = named {
        let _ = container.remove(ctx);
        return Err(fail(ctx, error));
    }
    Ok(container)
}

/// The number of elements of the list `list`: the count in the header word
/// of its container, read through its handle. Allocates nothing, never
/// collects (M3). A handle that names no live slot, or the slot of an object
/// of another kind, is an internal error of the runtime.
pub fn list_len(ctx: &mut AzroThread, list: &Rooted<ManagedList>) -> Result<usize, HeapError> {
    let container = sequence_container(ctx, list).map_err(|error| fail(ctx, error))?;
    count_of(container).map_err(|error| fail(ctx, error))
}

/// Reads the element at `index` of the list `list`: its two words, and the
/// reference of its object when its kind carries a handle. A negative index
/// is the service's to normalise (R25); out of range here is an internal
/// error of the runtime. Allocates nothing on the managed heap and never
/// collects (M3): the reference the element carries is valid until the next
/// collection-capable call.
pub fn list_get(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
    index: usize,
) -> Result<Element, HeapError> {
    let container = sequence_container(ctx, list).map_err(|error| fail(ctx, error))?;
    let (storage, capacity) = storage_of(container).map_err(|error| fail(ctx, error))?;
    let count = count_of(container).map_err(|error| fail(ctx, error))?;
    if index >= count {
        return Err(fail(ctx, out_of_range(index, count)));
    }
    let address = address_of(storage).map_err(|error| fail(ctx, error))?;
    element_at(address, capacity, index).map_err(|error| fail(ctx, error))
}

/// The element at `index` of the list storage at `address`, of `capacity`
/// elements: its three words, the reference word loaded atomically as its
/// stores are. The caller holds `index` below the count of the list.
fn element_at(address: Address, capacity: usize, index: usize) -> Result<Element, HeapError> {
    // SAFETY: the storage names a live list storage of `capacity` elements
    // and `index` is below the count, hence below the capacity: the three
    // words are within the object.
    Ok(unsafe {
        Element {
            meta: (address + object::list_meta_offset(capacity, index)).load::<u64>(),
            payload: (address + object::list_payload_offset(capacity, index)).load::<u64>(),
            reference: ManagedRef::from_bits(
                atomic_word(address + object::list_reference_offset(capacity, index))
                    .load(Ordering::Relaxed),
            ),
        }
    })
}

/// Stores `element` at `index` of the list `list` (R26 in the heap): the
/// reference word through the write barrier of LXR before its atomic store
/// when the word holds a reference or will hold one, and the two other words
/// as plain words, for the collector never loads them as slots (D-C5). Out of
/// range is an internal error of the runtime and changes nothing.
/// Allocates nothing, never collects (M3).
pub fn list_set(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
    index: usize,
    element: Element,
) -> Result<(), HeapError> {
    let container = sequence_container(ctx, list).map_err(|error| fail(ctx, error))?;
    let (storage, capacity) = storage_of(container).map_err(|error| fail(ctx, error))?;
    let count = count_of(container).map_err(|error| fail(ctx, error))?;
    if index >= count {
        return Err(fail(ctx, out_of_range(index, count)));
    }
    let address = address_of(storage).map_err(|error| fail(ctx, error))?;
    store_element_words(
        ctx,
        address,
        capacity,
        index,
        element.meta,
        element.payload,
        element.reference.bits(),
    )
    .map_err(|error| fail(ctx, error))
}

/// Appends `element` to the list `list`, whose count grows by one. When the
/// count equals the capacity, the list grows first: a storage object of
/// `max(2 × capacity, needed)` elements is allocated, which is the only
/// collection-capable call of the growth; the elements are copied into it,
/// each reference word through the barrier before its store (D-C7); the new
/// storage is stored into the slot of the container through the barrier; the
/// old storage is then named by nothing, and a later pause reclaims it. The
/// container and the old storage are read again after the allocation, since
/// the pause it may run moves either (M2). A reference the
/// element carries is rooted across that pause and read again before its
/// store, so a caller may pass a reference it read before the call.
///
/// The result is the storage object a growth replaced, `None` when the list
/// did not grow: a reference that nothing names from the return on, which the
/// tests of the reclamation read before the next collection-capable call
/// (M2). A count that would pass [`COLLECTION_LIMIT`] is the error 13, tested
/// before anything is allocated. An exhausted heap is
/// [`HeapError::OutOfMemory`], with the list unchanged: its old storage still
/// named by the container.
pub fn list_append(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
    mut element: Element,
) -> Result<Option<ManagedRef>, HeapError> {
    let mut container = sequence_container(ctx, list).map_err(|error| fail(ctx, error))?;
    let count = count_of(container).map_err(|error| fail(ctx, error))?;
    let (mut storage, mut capacity) = storage_of(container).map_err(|error| fail(ctx, error))?;
    let mut replaced = None;
    if count == capacity {
        if count == COLLECTION_LIMIT {
            return Err(fail(
                ctx,
                HeapError::SizeLimit {
                    limit: COLLECTION_LIMIT,
                },
            ));
        }
        let needed = count + 1;
        let grown = capacity.saturating_mul(2).max(needed).min(COLLECTION_LIMIT);
        // A reference the element carries does not survive the pause the
        // allocation may run (M2): it is rooted for the growth and read
        // again through its slot afterwards.
        let kept =
            (element.reference.bits() != 0).then(|| Rooted::<()>::register(ctx, element.reference));
        let address = match alloc_storage(ctx, grown) {
            Ok(address) => address,
            Err(error) => {
                if let Some(kept) = kept {
                    let _ = kept.remove(ctx);
                }
                return Err(error);
            }
        };
        let rooted = root_new_object::<ManagedList>(ctx, address);
        // The allocation may have run a pause that moved the container and
        // the old storage: both are read again, through the handle and the
        // slot (M1, M2). No pause can fall from here to the release below.
        // The two re-reads are defensive: nothing between the first read and
        // here can release the handle of `list` or empty the slot of its
        // container. Should one fail, the root of the element's reference
        // and the root of the new storage end before the return (C4 of the
        // review VERIFY-32; the twin of F4 of VERIFY-53: before, both stayed
        // registered on this path).
        let reread = sequence_container(ctx, list).and_then(|container| {
            storage_of(container).map(|(old, old_capacity)| (container, old, old_capacity))
        });
        let (reread, old, old_capacity) = match reread {
            Ok(reread) => reread,
            Err(error) => {
                if let Some(kept) = kept {
                    let _ = kept.remove(ctx);
                }
                let _ = rooted.remove(ctx);
                return Err(fail(ctx, error));
            }
        };
        container = reread;
        let copied = copy_elements(ctx, old, old_capacity, address, grown).and_then(|()| {
            store_storage(
                ctx,
                container,
                ManagedRef::from_bits(address.as_usize() as u64),
            )
        });
        // C4 of the review VERIFY-32: every temporary root ends before the
        // error return below. The element's reference is read again through
        // its root here: no pause can fall between the rooting of the new
        // storage and the end of the growth (M2), so the value is the one
        // the pause left in the slot.
        let kept_reference = kept
            .as_ref()
            .map(|kept| kept.load(ctx).map_err(unknown_handle))
            .transpose();
        if let Some(kept) = kept {
            let _ = kept.remove(ctx);
        }
        let _ = rooted.remove(ctx);
        match (copied, kept_reference) {
            (Ok(()), Ok(kept_reference)) => {
                if let Some(reference) = kept_reference {
                    element.reference = reference;
                }
            }
            (Err(error), _) | (_, Err(error)) => return Err(fail(ctx, error)),
        }
        replaced = Some(old);
        storage = ManagedRef::from_bits(address.as_usize() as u64);
        capacity = grown;
    }
    let address = address_of(storage).map_err(|error| fail(ctx, error))?;
    store_element_words(
        ctx,
        address,
        capacity,
        count,
        element.meta,
        element.payload,
        element.reference.bits(),
    )
    .map_err(|error| fail(ctx, error))?;
    // The element is in place; the count follows it, as a plain word store:
    // the header word is not a slot.
    store_count(
        address_of(container).map_err(|error| fail(ctx, error))?,
        kind::LIST,
        count + 1,
    );
    Ok(replaced)
}

/// Whether the box `value` is truthy, by the table of R15 (BOOL-1): a `bool`
/// by its value, an `int` and a `float` when not zero (so a NaN is truthy), a
/// string when not empty, the null value never, a function always, and a
/// list or a dict when not empty, their count read through the handle of the
/// box. A box of a kind the table does not name is an internal error.
/// Allocates nothing, never collects (M3).
fn truthy(ctx: &mut AzroThread, value: &AzroValue) -> Result<bool, HeapError> {
    match value.kind() {
        kind::BOOL | kind::INT => Ok(value.payload != 0),
        kind::FLOAT => Ok(f64::from_bits(value.payload) != 0.0),
        kind::STR_STATIC | kind::STR => Ok((value.meta >> 8) != 0),
        kind::NONE => Ok(false),
        kind::FUNCTION | kind::NATIVE_FUNCTION => Ok(true),
        kind::LIST => {
            let list = Rooted::<ManagedList>::from_handle(RootHandle::from_bits(value.payload));
            list_len(ctx, &list).map(|len| len != 0)
        }
        kind::DICT => {
            let dict = Rooted::<ManagedDict>::from_handle(RootHandle::from_bits(value.payload));
            dict_len(ctx, &dict).map(|len| len != 0)
        }
        other => Err(HeapError::Runtime(format!(
            "a box of kind {other} has no truthiness"
        ))),
    }
}

/// Calls `call` once per element of the list `list`, from left to right, and
/// builds the new list of R38 (AZ-0066, slice 1): the result of each call
/// when `filter` is false, or the element itself when `filter` is true and
/// the result of its call is truthy ([`truthy`]). The count is read once
/// before the first call and each element is read by its index right before
/// its call (M2), as a box rooted for the call when it carries a reference
/// ([`box_of_element`]): the call may run a collection. The root of the
/// element ends after the call; the handle of a result that carries one is
/// released once the new list stores the result, which the list then keeps
/// alive by its reference, or once a filter has read the truthiness of the
/// result — unless the handle is global: a result that is a module-level
/// binding carries the handle of its slot in the global root table
/// (AZ-0149), which the binding owns and a frame releases never (R19 refuses
/// it), so the handle stays as it is. An error of a call ends the entry: the
/// new list is uprooted (A4) and the code of the error is returned, the
/// effects of the calls that ran being kept. A list that shrank under a call
/// is visited up to its remaining elements. The new list is returned rooted:
/// its handle belongs to the frame that called the service, which releases it
/// through R19 on every exit (the rule of the handle). Allocates on the
/// managed heap and may collect (M3): the creation of the new list and the
/// growths of its storage.
pub fn list_map(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
    filter: bool,
    mut call: impl FnMut(&mut AzroThread, &AzroValue, &mut AzroValue) -> Result<(), i32>,
) -> Result<Rooted<ManagedList>, i32> {
    let len = list_len(ctx, list).map_err(|error| error.code())?;
    let capacity = if filter {
        FIRST_LIST_CAPACITY
    } else {
        len.max(FIRST_LIST_CAPACITY)
    };
    let built = new_list(ctx, capacity).map_err(|error| error.code())?;
    for index in 0..len {
        let element = match list_get(ctx, list, index) {
            Ok(element) => element,
            Err(HeapError::Index { .. }) => break,
            Err(error) => {
                let _ = built.remove(ctx);
                return Err(error.code());
            }
        };
        let rooted = element.reference.bits() != 0;
        let element_box = match box_of_element(ctx, element) {
            Ok(element_box) => element_box,
            Err(error) => {
                let _ = built.remove(ctx);
                return Err(error.code());
            }
        };
        let mut result = AzroValue {
            meta: 0,
            payload: 0,
        };
        let called = call(ctx, &element_box, &mut result);
        if let Err(code) = called {
            // A4: the list that was not built roots nothing, and the root of
            // the element ends here.
            if rooted {
                let _ = release(ctx, element_box.payload);
            }
            let _ = built.remove(ctx);
            return Err(code);
        }
        // The root of the element lives until the new list holds the element
        // or drops it (AZ-0066, F1 of VERIFY-69): its handle is read until
        // then and never after its release.
        let stored = if filter {
            let kept = match truthy(ctx, &result) {
                Ok(kept) => kept,
                Err(error) => {
                    if rooted {
                        let _ = release(ctx, element_box.payload);
                    }
                    let _ = built.remove(ctx);
                    return Err(error.code());
                }
            };
            // A filter reads its result and stores nothing of it: the handle
            // the result carries ends with the test, as it ends with the
            // store in a map, unless the result is the element box answered
            // as it was (its root lives until the store or the drop below)
            // or carries a global handle, which belongs to a module-level
            // binding (AZ-0149). Before the release, a filter whose callback
            // answered a managed value left one root slot per call.
            let own = result.meta == element_box.meta && result.payload == element_box.payload;
            if !own && carries_handle(&result) && !GlobalHandle::is_global(result.payload) {
                let _ = release(ctx, result.payload);
            }
            kept.then_some(element_box)
        } else {
            Some(result)
        };
        let Some(stored) = stored else {
            if rooted {
                let _ = release(ctx, element_box.payload);
            }
            continue;
        };
        // A kept element is the element itself: the root released after the
        // store is its own. A result of the callback carries its own handle,
        // as a closure carries the handle of its environment (AZ-0066, slice 2).
        let kept = stored.meta == element_box.meta && stored.payload == element_box.payload;
        let carries_handle = !kept && carries_handle(&stored);
        let appended =
            element_of_box(ctx, &stored).and_then(|element| list_append(ctx, &built, element));
        if rooted {
            let _ = release(ctx, element_box.payload);
        }
        // The handle of a module-level binding is global (AZ-0149, F-3 of the
        // review of BACKEND-77): the binding owns that root and R19 refuses
        // it, so a result that carries one is left to its binding. Any other
        // handle of a result is a root nothing needs again from the store on:
        // the new list holds the object by its reference.
        if carries_handle && !GlobalHandle::is_global(stored.payload) {
            let _ = release(ctx, stored.payload);
        }
        if let Err(error) = appended {
            let _ = built.remove(ctx);
            return Err(error.code());
        }
    }
    Ok(built)
}

/// The list the handle `handle` names, the `payload` of a box of kind
/// `AZVK_LIST` (R24 to R27): a view on the slot of the caller, which keeps
/// owning it. The handle must name a live slot holding a list container; a
/// handle that names no live slot, or the slot of an object of another kind,
/// is an internal error of the runtime. Allocates nothing, never collects
/// (M3).
pub fn list_of_handle(ctx: &mut AzroThread, handle: u64) -> Result<Rooted<ManagedList>, HeapError> {
    let list = Rooted::<ManagedList>::from_handle(RootHandle::from_bits(handle));
    sequence_container(ctx, &list).map_err(|error| fail(ctx, error))?;
    Ok(list)
}

/// The element the box `value` builds, for the stores of R23, R26 and R27
/// (A9 of the plan): a box of a kind that carries a handle (`AZVK_STR`,
/// `AZVK_LIST`, `AZVK_DICT`) is resolved to the reference its handle names,
/// through its slot (M1), and the object must be of the kind of the box; a
/// box of any other kind keeps its two words. The all-zero box, a reserved
/// kind, a handle that names no live slot and the slot of an object of
/// another kind are internal errors. The reference is valid until the next
/// collection-capable call (M2): a service that allocates resolves the box
/// again right before its store. Allocates nothing, never collects (M3).
pub fn element_of_box(ctx: &mut AzroThread, value: &AzroValue) -> Result<Element, HeapError> {
    element_of_box_unrecorded(ctx, value).map_err(|error| fail(ctx, error))
}

/// Whether the box `value` carries a handle in its payload: a managed
/// string, a list, a dict, a class, an instance (AZ-0158), or a function box
/// flagged as a closure, whose handle names the environment (AZ-0066, slice
/// 2).
fn carries_handle(value: &AzroValue) -> bool {
    matches!(
        value.kind(),
        kind::STR | kind::LIST | kind::TUPLE | kind::DICT | kind::CLASS | kind::INSTANCE
    ) || (value.kind() == kind::FUNCTION && value.meta & kind::FUNCTION_CLOSURE != 0)
}

/// The element of `value` (see [`element_of_box`]); its refusals carry their
/// error without recording it in the thread state. The handle of a box may
/// name a slot of the table of the global roots (AZ-0149): a value read from
/// a module-level binding is stored by the reference its global handle names.
fn element_of_box_unrecorded(ctx: &AzroThread, value: &AzroValue) -> Result<Element, HeapError> {
    match value.kind() {
        kind::INT
        | kind::FLOAT
        | kind::BOOL
        | kind::NONE
        | kind::STR_STATIC
        | kind::NATIVE_FUNCTION => Ok(Element::immediate(value.meta, value.payload)),
        // A function box that is a closure carries the handle of its
        // environment (AZ-0066, slice 2); a function box without the flag
        // names a static descriptor.
        kind::FUNCTION if value.meta & kind::FUNCTION_CLOSURE == 0 => {
            Ok(Element::immediate(value.meta, value.payload))
        }
        kind::STR
        | kind::LIST
        | kind::TUPLE
        | kind::DICT
        | kind::CLASS
        | kind::INSTANCE
        | kind::FUNCTION => {
            let reference = reference_of_handle(ctx, value.payload)?;
            let address = address_of(reference)?;
            let expected = if value.kind() == kind::FUNCTION {
                kind::ENVIRONMENT
            } else {
                value.kind()
            };
            if object::header_kind(header_at(address)) != expected {
                return Err(HeapError::Runtime(format!(
                    "a handle to a box of kind {} names an object of another kind",
                    value.kind()
                )));
            }
            // The flag of a closure stays in `meta`, so the box rebuilt from
            // the element is a closure again.
            let meta = u64::from(value.kind()) | (value.meta & kind::FUNCTION_CLOSURE);
            Ok(Element {
                meta,
                payload: 0,
                reference,
            })
        }
        other => Err(HeapError::Runtime(format!(
            "a box of kind {other} is not an element of a collection"
        ))),
    }
}

/// The box generated code reads an element as (R25). A box of a kind that
/// carries a handle gets a **new** root slot of `ctx` naming the reference of
/// the element, so that the handle outlives the read: the reference is valid
/// only until the next collection-capable call (M2), and the slot belongs to
/// the frame that called, which releases it through R19 (the rule of the
/// handle). A managed string carries its byte length above its kind byte,
/// read from its object as R18 writes it (3.3). A box of any other kind is
/// the two words of the element, with no handle. Allocates nothing on the
/// managed heap and never collects (M3); a reference element takes a root
/// slot, which is host memory.
pub fn box_of_element(ctx: &mut AzroThread, element: Element) -> Result<AzroValue, HeapError> {
    if element.reference.bits() == 0 {
        return Ok(AzroValue {
            meta: element.meta,
            payload: element.payload,
        });
    }
    let kind = element.meta as u8;
    let rooted = Rooted::<()>::register(ctx, element.reference);
    let meta = if kind == kind::STR {
        let length = match string_bytes_at(ctx, element.reference) {
            Ok(bytes) => bytes.len() as u64,
            Err(error) => {
                // C5 of the review VERIFY-53: the slot of the element ends
                // before the error return, so a read that fails roots
                // nothing (the rule of the handle).
                let _ = rooted.remove(ctx);
                return Err(fail(ctx, error));
            }
        };
        u64::from(kind) | (length << 8)
    } else {
        element.meta
    };
    Ok(AzroValue {
        meta,
        payload: rooted.handle().bits(),
    })
}

/// Reads the list container `reference` names, for the print of a list (R3):
/// `read` runs with a view on a temporary root of the container, which ends
/// before the return. R3 collects nothing, so the reference stays valid for
/// the call (M2); the temporary root lets the entries serve the read.
pub fn with_list_reference<R>(
    ctx: &mut AzroThread,
    reference: ManagedRef,
    read: impl FnOnce(&mut AzroThread, &Rooted<ManagedList>) -> R,
) -> Result<R, HeapError> {
    let list = Rooted::<ManagedList>::register(ctx, reference);
    let read = read(ctx, &list);
    let _ = list.remove(ctx);
    Ok(read)
}

/// Reads the bytes of the managed string `reference` names, for the print of
/// a list (R3): `read` runs with a view on a temporary root of the string,
/// which ends before the return. The bytes are borrowed for `read` only (M2).
pub fn with_string_reference<R>(
    ctx: &mut AzroThread,
    reference: ManagedRef,
    read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    let string = Rooted::<ManagedString>::register(ctx, reference);
    let read = with_string_bytes(ctx, &string, read);
    let _ = string.remove(ctx);
    read
}

/// Creates a dict holding no entry, with a storage object of `capacity`
/// entries, and roots its container in a new handle slot of `ctx`: the dict
/// is reachable from the call on. The container's count is zero and its slot
/// names the storage; the storage is zero over its whole extent, so every
/// reference word reads zero and every `used` byte reads empty until a store
/// (A3 of the plan). The capacity is a power of two: the start of a probe is
/// the low bits of the hash of a key (D-C4); another capacity is an internal
/// error.
///
/// The birth rule is kept twice (D-C11), as for a list: the container is
/// rooted before the storage is allocated, since that allocation may run a
/// pause, and the storage is rooted in a temporary handle until the slot of
/// the container names it through the barrier. A capacity over
/// [`COLLECTION_LIMIT`] is the error 13, tested before anything is allocated,
/// and so is a capacity over [`MAX_DICT_CAPACITY`], the largest a dict
/// storage takes. An exhausted heap is [`HeapError::OutOfMemory`]; when the
/// storage cannot be allocated, the handle of the container is released
/// first, so the creation roots nothing (A4).
pub fn new_dict(ctx: &mut AzroThread, capacity: usize) -> Result<Rooted<ManagedDict>, HeapError> {
    if capacity > MAX_DICT_CAPACITY {
        return Err(fail(
            ctx,
            HeapError::SizeLimit {
                limit: COLLECTION_LIMIT,
            },
        ));
    }
    if !capacity.is_power_of_two() {
        return Err(fail(
            ctx,
            HeapError::Runtime("a dict storage needs a power of two entries".to_owned()),
        ));
    }
    let container = alloc_object(ctx, kind::DICT, 0, object::DICT_BYTES, |address| {
        // SAFETY: the allocation covers the header word and the slot.
        unsafe { (address + DICT_SLOT_OFFSET).store(0u64) };
    })?;
    let container = root_new_object::<ManagedDict>(ctx, container);
    let storage = match alloc_dict_storage(ctx, capacity) {
        Ok(address) => address,
        Err(error) => {
            // A4: nothing stays rooted for a dict that was not created. The
            // error of the allocation stays the error of the thread state.
            let _ = container.remove(ctx);
            return Err(fail(ctx, error));
        }
    };
    let rooted_storage = root_new_object::<ManagedDict>(ctx, storage);
    let storage = ManagedRef::from_bits(storage.as_usize() as u64);
    let named = container
        .load(ctx)
        .map_err(unknown_handle)
        .and_then(|container| store_storage(ctx, container, storage));
    // The slot of the container names the storage from here on: the
    // temporary handle ends, and no pause can have fallen in between.
    let _ = rooted_storage.remove(ctx);
    // C4 of the review VERIFY-32: on the path where the slot was not stored,
    // the handle of the container ends before the error return, so a creation
    // that fails roots nothing (A4), whatever the failure.
    if let Err(error) = named {
        let _ = container.remove(ctx);
        return Err(fail(ctx, error));
    }
    Ok(container)
}

/// The dict the handle `handle` names, the `payload` of a box of kind
/// `AZVK_DICT` (R29 to R32): a view on the slot of the caller, which keeps
/// owning it. The handle must name a live slot holding a dict container; a
/// handle that names no live slot, or the slot of an object of another kind,
/// is an internal error of the runtime. Allocates nothing, never collects
/// (M3).
pub fn dict_of_handle(ctx: &mut AzroThread, handle: u64) -> Result<Rooted<ManagedDict>, HeapError> {
    let dict = Rooted::<ManagedDict>::from_handle(RootHandle::from_bits(handle));
    dict_container(ctx, &dict).map_err(|error| fail(ctx, error))?;
    Ok(dict)
}

/// The number of entries of the dict `dict`: the count in the header word of
/// its container, read through its handle. Allocates nothing, never collects
/// (M3). A handle that names no live slot, or the slot of an object of
/// another kind, is an internal error of the runtime.
pub fn dict_len(ctx: &mut AzroThread, dict: &Rooted<ManagedDict>) -> Result<usize, HeapError> {
    let container = dict_container(ctx, dict).map_err(|error| fail(ctx, error))?;
    count_of(container).map_err(|error| fail(ctx, error))
}

/// The hash of the key `key` (A11 of the plan, the decision (161)): one table
/// serves the hash and the equality of keys, so two keys `==` holds equal in
/// the language get the same hash. An `int` and a `float` compare as the
/// compiled `==` compares them, both converted to a `double` (`1` and `1.0`
/// are one key); a `bool` and the null value are their own keys (`true == 1`
/// is a type error, so `true` is no `1`); a string hashes over its bytes,
/// static or managed alike. The hash is avalanched so that the low bits,
/// which index a storage of a power of two entries, are spread. A key of any
/// other kind is [`HeapError::Unhashable`] (D-C8). Allocates nothing, never
/// collects (M3).
pub fn hash_of_key(ctx: &AzroThread, key: &Element) -> Result<u64, HeapError> {
    match key.meta as u8 {
        kind::INT => Ok(mix64((key.payload as i64 as f64).to_bits())),
        kind::FLOAT => Ok(mix64(
            canonical_float(f64::from_bits(key.payload)).to_bits(),
        )),
        kind::BOOL => Ok(mix64(HASH_OF_BOOL ^ key.payload)),
        kind::NONE => Ok(mix64(HASH_OF_NONE)),
        kind::STR_STATIC | kind::STR => Ok(mix64(fnv1a(key_bytes(
            ctx,
            key.meta,
            key.payload,
            key.reference,
        )?))),
        other => Err(HeapError::Unhashable {
            ty: crate::kind_name(other).to_owned(),
        }),
    }
}

/// The text of the key `key` as the language prints it: the bytes of a
/// string, the print form of any other key. The error 18 carries it.
pub fn key_text(ctx: &AzroThread, key: &Element) -> String {
    match key.meta as u8 {
        kind::STR_STATIC | kind::STR => {
            match key_bytes(ctx, key.meta, key.payload, key.reference) {
                Ok(bytes) => String::from_utf8_lossy(bytes).into_owned(),
                Err(error) => error.text(),
            }
        }
        _ => {
            let box_ = crate::AzroValue {
                meta: key.meta,
                payload: key.payload,
            };
            crate::format_box(&box_).map_or_else(
                |detail| detail,
                |text| String::from_utf8_lossy(&text).into_owned(),
            )
        }
    }
}

/// Whether an entry of the dict `dict` has the key `key` (R32, the `in` of
/// the language on a dict): the probe of [`dict_get`] without its error. A
/// key of an unhashable kind is [`HeapError::Unhashable`]. Allocates nothing,
/// never collects (M3).
pub fn dict_has(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
    key: Element,
) -> Result<bool, HeapError> {
    lookup(ctx, dict, &key).map(|found| found.is_some())
}

/// Whether an element of the list `list` equals `element` (R33, the `in` of
/// the language on a list): the first element [`values_equal`] says equal
/// ends the walk, in the order of the slots. Allocates nothing, never
/// collects (M3); no store, no barrier.
pub fn list_has(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
    element: Element,
) -> Result<bool, HeapError> {
    let container = sequence_container(ctx, list).map_err(|error| fail(ctx, error))?;
    let (storage, capacity) = storage_of(container).map_err(|error| fail(ctx, error))?;
    let count = count_of(container).map_err(|error| fail(ctx, error))?;
    let address = address_of(storage).map_err(|error| fail(ctx, error))?;
    for index in 0..count {
        let candidate = element_at(address, capacity, index).map_err(|error| fail(ctx, error))?;
        let equal = equal_within(ctx, &candidate, &element, MAX_COMPARISON_DEPTH)
            .map_err(|error| fail(ctx, error))?;
        if equal {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the boxes `a` and `b` name the same object (R34, the `is` of the
/// language on two boxes; M4 of the ABI): two boxes that carry a handle name
/// the same object when the references their slots hold at the call are
/// equal and their kinds are; two boxes that carry no handle are the same
/// value when their kinds and their words are equal (`null is null`); a box
/// that carries a handle and a box that carries none are never the same. The
/// elements are those [`element_of_box`] resolved, so an invalid box was
/// refused before. The references are compared as the slots hold them at the
/// call: a pause that moved an object before the call changed its slot,
/// never its handle. Nothing is allocated and nothing is collected (M3).
pub fn same_object(a: &Element, b: &Element) -> Result<bool, HeapError> {
    Ok(match (a.reference.bits() != 0, b.reference.bits() != 0) {
        (true, true) => a.meta == b.meta && a.reference.bits() == b.reference.bits(),
        (false, false) => a.meta == b.meta && a.payload == b.payload,
        _ => false,
    })
}

/// Whether the values `a` and `b` are equal, the `==` of the language on two
/// values (R35) and the equality of the elements of a list (R33): two
/// numbers compare as `double`s, as the table of the keys of a dict does (A11,
/// the decision (161)); two strings compare by their bytes, static or managed
/// alike; two lists are equal when their elements are equal in order; two
/// dicts when every key of one is a key of the other with an equal value; two
/// tuples met inside the walk (elements of a list or of a tuple) when their
/// elements are equal in order, as the retired interpreter answers for
/// `[(1, 2)] == [(1, 2)]` and `(1, 2) in [(1, 2)]` (AZ-0159, the decision
/// (472)); a list and a tuple are never equal, whatever their elements; a
/// function is equal to itself alone; a class, which is a reference to one
/// object, is equal to itself alone (AZ-0158); values of different families
/// are never equal. Two tuples as OPERANDS of R35 are refused by the service
/// before this walk, with the type error the interpreter raised; an instance
/// operand is refused before the walk, and an instance met inside it, with
/// the type error of the retired interpreter (the decision (454)): never a
/// silent `false`. A null operand is refused before the walk as well
/// (AZ-0212): two nulls, and a null beside a value of another kind, with
/// the two names of the kinds; a null met inside the walk keeps the answer
/// of its arm. Two references to one object are equal without a walk,
/// which ends the comparison of a container that contains itself; a path of
/// distinct containers nested deeper than [`MAX_COMPARISON_DEPTH`] is
/// [`HeapError::ComparisonTooDeep`]. Reads the heap through the references
/// the elements carry, valid for the call (M2): allocates nothing, never
/// collects (M3), no store, no barrier.
pub fn values_equal(ctx: &AzroThread, a: &Element, b: &Element) -> Result<bool, HeapError> {
    // An instance operand, a class operand (the decision (480)) or the null
    // value (AZ-0212) is refused before any walk: the retired interpreter
    // raised the type error of an operator it does not define, where the
    // fallback of the walk would answer `false` silently.
    refused_operands(a, b)?;
    equal_within(ctx, a, b, MAX_COMPARISON_DEPTH)
}

/// The refusal of two elements one of which is an instance (the decision
/// (454)), a class (the decision (480)) or the null value (AZ-0212) under
/// `==`: the kinds of the two, left first, as the retired interpreter named
/// them.
fn refused_operands(a: &Element, b: &Element) -> Result<(), HeapError> {
    let (left, right) = (a.meta as u8, b.meta as u8);
    if matches!(left, kind::INSTANCE | kind::CLASS | kind::NONE)
        || matches!(right, kind::INSTANCE | kind::CLASS | kind::NONE)
    {
        // Built out of line: the walk of R35 recurses to its depth limit,
        // and the strings of the error must not widen its frames.
        return Err(unsupported_operands(a, b));
    }
    Ok(())
}

/// The refusal of two elements one of which is an instance, a class or the
/// null value, with the kinds of the two as the retired interpreter named
/// them.
#[inline(never)]
fn unsupported_operands(a: &Element, b: &Element) -> HeapError {
    HeapError::instance_operands(operand_name(a.meta as u8), operand_name(b.meta as u8))
}

/// The name of a kind in the text of a refusal of `==`: `NoneType` for the
/// null value, the spelling of the retired interpreter (`type` names it so
/// too); the name of the annotation check otherwise, which spells every
/// other kind as the interpreter did.
fn operand_name(kind: u8) -> &'static str {
    if kind == kind::NONE {
        "NoneType"
    } else {
        crate::kind_name(kind)
    }
}

/// [`values_equal`] at the depth `depth` left to walk.
fn equal_within(
    ctx: &AzroThread,
    a: &Element,
    b: &Element,
    depth: usize,
) -> Result<bool, HeapError> {
    if depth == 0 {
        return Err(HeapError::ComparisonTooDeep {
            max: MAX_COMPARISON_DEPTH,
        });
    }
    // A function box that is a closure is an element holding the reference
    // of its environment (AZ-0066, slice 2): two closures are equal when
    // they name one environment, and a closure equals no function box.
    if a.meta as u8 == kind::FUNCTION || b.meta as u8 == kind::FUNCTION {
        return Ok(a.meta == b.meta
            && a.payload == b.payload
            && a.reference.bits() == b.reference.bits());
    }
    Ok(match (a.meta as u8, b.meta as u8) {
        (kind::INT | kind::FLOAT, kind::INT | kind::FLOAT) => {
            numeric_value(a.meta, a.payload) == numeric_value(b.meta, b.payload)
        }
        (kind::BOOL, kind::BOOL) => a.payload == b.payload,
        (kind::NONE, kind::NONE) => true,
        (kind::STR_STATIC | kind::STR, kind::STR_STATIC | kind::STR) => {
            let a_bytes = key_bytes(ctx, a.meta, a.payload, a.reference)?;
            let b_bytes = key_bytes(ctx, b.meta, b.payload, b.reference)?;
            a_bytes == b_bytes
        }
        // Two lists, or two tuples met inside the walk (AZ-0159, the decision
        // (472)): the walk of the elements decides. A list beside a tuple
        // falls to the last arm and is never equal.
        (kind::LIST, kind::LIST) | (kind::TUPLE, kind::TUPLE) => {
            if a.reference.bits() == b.reference.bits() {
                true
            } else {
                lists_equal(ctx, a.reference, b.reference, depth - 1)?
            }
        }
        (kind::DICT, kind::DICT) => {
            if a.reference.bits() == b.reference.bits() {
                true
            } else {
                dicts_equal(ctx, a.reference, b.reference, depth - 1)?
            }
        }
        (kind::FUNCTION, kind::FUNCTION) | (kind::NATIVE_FUNCTION, kind::NATIVE_FUNCTION) => {
            a.meta == b.meta && a.payload == b.payload
        }
        // A class met inside the walk is a reference to one object, equal to
        // itself without a walk and to no other class (AZ-0158), as a list
        // box is. A class OPERAND never reaches this arm: refused above.
        (kind::CLASS, kind::CLASS) => a.reference.bits() == b.reference.bits(),
        // An instance met inside the walk is refused as an operand is: two
        // containers holding instances never compare equal by a silent
        // fallback (the decision (454)). The check is an arm of the match,
        // not a call, so the recursion of the walk grows no deeper.
        (kind::INSTANCE, _) | (_, kind::INSTANCE) => {
            return Err(unsupported_operands(a, b));
        }
        _ => false,
    })
}

/// Whether the lists, or the tuples, whose containers are the references `a`
/// and `b` hold equal elements in the same order: the counts first, then each
/// pair through [`equal_within`]. The two containers are of one kind, a list
/// or a tuple, since a list beside a tuple was answered `false` before the
/// walk; the kind of each is read from its header, admitting 6 and 8 alike
/// (the layouts are the same, AZ-0159).
fn lists_equal(
    ctx: &AzroThread,
    a: ManagedRef,
    b: ManagedRef,
    depth: usize,
) -> Result<bool, HeapError> {
    let a = sequence_of_kind(a, "an element of kind list or tuple")?;
    let b = sequence_of_kind(b, "an element of kind list or tuple")?;
    let count = count_of(a)?;
    if count != count_of(b)? {
        return Ok(false);
    }
    let (a_storage, a_capacity) = storage_of(a)?;
    let (b_storage, b_capacity) = storage_of(b)?;
    let a_address = address_of(a_storage)?;
    let b_address = address_of(b_storage)?;
    for index in 0..count {
        let x = element_at(a_address, a_capacity, index)?;
        let y = element_at(b_address, b_capacity, index)?;
        if !equal_within(ctx, &x, &y, depth)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the dicts whose containers are the references `a` and `b` hold
/// the same entries: the counts first, then every entry of `a` is looked up
/// in `b` by the hash and the equality of the keys of the dict services, and
/// its value compared through [`equal_within`]. Equal counts and a found
/// entry for every key of `a` make the two dicts equal.
fn dicts_equal(
    ctx: &AzroThread,
    a: ManagedRef,
    b: ManagedRef,
    depth: usize,
) -> Result<bool, HeapError> {
    let a = container_of_kind(a, kind::DICT, "an element of kind dict")?;
    let b = container_of_kind(b, kind::DICT, "an element of kind dict")?;
    let count = count_of(a)?;
    if count != count_of(b)? {
        return Ok(false);
    }
    let (a_storage, a_capacity) = dict_storage_of(a)?;
    let (b_storage, b_capacity) = dict_storage_of(b)?;
    let a_address = address_of(a_storage)?;
    let b_address = address_of(b_storage)?;
    for index in 0..a_capacity {
        if !used_at(a_address, a_capacity, index) {
            continue;
        }
        let offsets = object::dict_entry_offsets(a_capacity, index);
        // SAFETY: the entry `index` is within a live dict storage of
        // `a_capacity` entries; its reference word is loaded atomically, as
        // its stores are.
        let key = unsafe {
            Element {
                meta: (a_address + offsets[0]).load::<u64>(),
                payload: (a_address + offsets[1]).load::<u64>(),
                reference: ManagedRef::from_bits(
                    atomic_word(a_address + offsets[2]).load(Ordering::Relaxed),
                ),
            }
        };
        let value = value_at(a_address, a_capacity, index);
        // A key of a dict is hashable: the stores refuse the others.
        let hash = hash_of_key(ctx, &key)?;
        let (slot, found) = probe(ctx, b_address, b_capacity, hash, Some(&key))?;
        if !found {
            return Ok(false);
        }
        let other = value_at(b_address, b_capacity, slot);
        if !equal_within(ctx, &value, &other, depth)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The container `reference` names when its header carries the kind
/// `expected`; otherwise an internal error of the runtime naming `what`.
fn container_of_kind(
    reference: ManagedRef,
    expected: u8,
    what: &str,
) -> Result<ManagedRef, HeapError> {
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != expected {
        return Err(HeapError::Runtime(format!("{what} names another kind")));
    }
    Ok(reference)
}

/// The container `reference` names when its header carries the kind of a list
/// (6) or of a tuple (8), the two kinds the walk of [`lists_equal`] reads
/// alike; otherwise an internal error of the runtime naming `what`.
fn sequence_of_kind(reference: ManagedRef, what: &str) -> Result<ManagedRef, HeapError> {
    let address = address_of(reference)?;
    if !matches!(
        object::header_kind(header_at(address)),
        kind::LIST | kind::TUPLE
    ) {
        return Err(HeapError::Runtime(format!("{what} names another kind")));
    }
    Ok(reference)
}

/// Reads the value of the entry of the dict `dict` whose key equals `key`
/// (R30): its two words, and the reference of its object when its kind
/// carries a handle. The key is hashed by [`hash_of_key`] and compared by the
/// same table; an absent key is [`HeapError::Key`] (the error 18), with the
/// key as the language prints it. Allocates nothing on the managed heap and
/// never collects (M3): a reference the value carries is valid until the
/// next collection-capable call.
pub fn dict_get(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
    key: Element,
) -> Result<Element, HeapError> {
    let Some(slot) = lookup(ctx, dict, &key)? else {
        // Recorded in the thread state, as every refusal of the heap is.
        return Err(fail(
            ctx,
            HeapError::Key {
                key: key_text(ctx, &key),
            },
        ));
    };
    let container = dict_container(ctx, dict)?;
    let (storage, capacity) = dict_storage_of(container)?;
    let address = address_of(storage)?;
    let value = value_at(address, capacity, slot);
    Ok(value)
}

/// The entry of rank `rank` of the dict `dict`, in the order of the slots of
/// its storage: its key and its value. The ranks run from zero to the count
/// minus one; they identify the same entries for as long as the dict takes no
/// key, since a growth rehashes the entries into other slots (what the print
/// of R3 needs: it collects nothing, M3). Any other rank is an internal
/// error of the runtime.
pub fn dict_at(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
    rank: usize,
) -> Result<(Element, Element), HeapError> {
    let container = dict_container(ctx, dict)?;
    let (storage, capacity) = dict_storage_of(container)?;
    let address = address_of(storage)?;
    let mut seen = 0;
    for index in 0..capacity {
        if !used_at(address, capacity, index) {
            continue;
        }
        if seen == rank {
            let offsets = object::dict_entry_offsets(capacity, index);
            // SAFETY: the entry `index` is within a live dict storage of
            // `capacity` entries; its reference words are loaded atomically,
            // as their stores are.
            let (key, value) = unsafe {
                (
                    Element {
                        meta: (address + offsets[0]).load::<u64>(),
                        payload: (address + offsets[1]).load::<u64>(),
                        reference: ManagedRef::from_bits(
                            atomic_word(address + offsets[2]).load(Ordering::Relaxed),
                        ),
                    },
                    value_at(address, capacity, index),
                )
            };
            return Ok((key, value));
        }
        seen += 1;
    }
    Err(fail(
        ctx,
        HeapError::Runtime(format!("the rank {rank} names no entry of the dict")),
    ))
}

/// Stores `value` in the dict `dict` under the key `key` (R31): the value of
/// an equal key present is replaced in its slot; otherwise the pair is
/// inserted at the first free slot of the probe sequence of its hash, and the
/// count of the container grows by one. Before an insertion, when the live
/// entries reach seven eighths of the capacity, the dict grows: a storage of
/// twice the capacity (a power of two) is allocated, which is the only
/// collection-capable call of the growth; every pair is hashed again from its
/// cached hash into the new storage, each reference word through the barrier
/// before its store (D-C7); the new storage is stored into the slot of the
/// container through the barrier; the old storage is then named by nothing,
/// and a later pause reclaims it. The container, the old storage and the
/// references the new pair carries are read again after the allocation, since
/// the pause it may run moves any of them (M2): the pair's references are
/// rooted across that pause. The key is hashed by [`hash_of_key`]; a key of
/// an unhashable kind is [`HeapError::Unhashable`], tested before anything is
/// allocated.
///
/// The result is the storage object a growth replaced, `None` when the dict
/// did not grow (A6 reads it before the next collection-capable call, M2). A
/// count that would pass [`COLLECTION_LIMIT`] is the error 13, tested before
/// anything is allocated; a growth stops at [`MAX_DICT_CAPACITY`], where the
/// entries past seven eighths of the capacity are stored without growing. An
/// exhausted heap is [`HeapError::OutOfMemory`], with the dict unchanged: its
/// old storage still named by the container.
pub fn dict_set(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
    mut key: Element,
    mut value: Element,
) -> Result<Option<ManagedRef>, HeapError> {
    let hash = hash_of_key(ctx, &key)?;
    let mut container = dict_container(ctx, dict)?;
    let (mut storage, mut capacity) = dict_storage_of(container)?;
    let count = count_of(container)?;
    let address = address_of(storage)?;
    let (slot, found) = probe(ctx, address, capacity, hash, Some(&key))?;
    if found {
        return store_value(ctx, address, capacity, slot, &value).map(|()| None);
    }
    // A new key. The limit of the language, before anything is allocated.
    if count == COLLECTION_LIMIT {
        return Err(HeapError::SizeLimit {
            limit: COLLECTION_LIMIT,
        });
    }
    let mut replaced = None;
    // The growth comes first when the live entries reach seven eighths of the
    // capacity, so a probe always meets a free slot. At the largest capacity
    // the dict does not grow (`grown_capacity` returns the capacity): the
    // limit of the count keeps more than 48,000 slots free, so a probe still
    // meets one (F6 of the review VERIFY-53).
    let grown = grown_capacity(capacity, count);
    if count >= full_at(capacity) && grown > capacity {
        // A reference the pair carries does not survive the pause the
        // allocation may run (M2): each is rooted for the growth and read
        // again through its slot afterwards.
        let kept_key = root_reference(ctx, &key);
        let kept_value = root_reference(ctx, &value);
        let new_address = match alloc_dict_storage(ctx, grown) {
            Ok(address) => address,
            Err(error) => {
                unroot(ctx, kept_key);
                unroot(ctx, kept_value);
                return Err(error);
            }
        };
        let rooted = root_new_object::<ManagedDict>(ctx, new_address);
        // The allocation may have run a pause that moved the container and
        // the old storage: both are read again, through the handle and the
        // slot (M1, M2). No pause can fall from here to the releases below.
        let again = dict_container(ctx, dict).and_then(|fresh| {
            dict_storage_of(fresh).map(|(old, old_capacity)| (fresh, old, old_capacity))
        });
        let (fresh, old, old_capacity) = match again {
            Ok(again) => again,
            Err(error) => {
                // C4 of the review VERIFY-53: the three temporary roots end
                // before this error return too.
                unroot(ctx, kept_key);
                unroot(ctx, kept_value);
                let _ = rooted.remove(ctx);
                return Err(error);
            }
        };
        container = fresh;
        let rehashed = rehash(ctx, old, old_capacity, new_address, grown).and_then(|()| {
            store_storage(
                ctx,
                container,
                ManagedRef::from_bits(new_address.as_usize() as u64),
            )
        });
        // C4 of the review VERIFY-32: every temporary root ends before the
        // error return below. The references of the pair are read again
        // through their roots: no pause can fall between the rooting of the
        // new storage and the end of the growth (M2), so they are the ones
        // the pause left in the slots.
        let key_reference = reread(ctx, kept_key.as_ref(), key.reference);
        let value_reference = reread(ctx, kept_value.as_ref(), value.reference);
        unroot(ctx, kept_key);
        unroot(ctx, kept_value);
        let _ = rooted.remove(ctx);
        rehashed?;
        key.reference = key_reference?;
        value.reference = value_reference?;
        replaced = Some(old);
        storage = ManagedRef::from_bits(new_address.as_usize() as u64);
        capacity = grown;
    }
    // The key is absent: the probe ends at the first free slot of its
    // sequence, where the pair goes.
    let address = address_of(storage)?;
    let (slot, _) = probe(ctx, address, capacity, hash, Some(&key))?;
    store_pair(ctx, address, capacity, slot, &key, &value, hash)?;
    // The pair is in place; the count follows it, as a plain word store: the
    // header word is not a slot.
    store_count(address_of(container)?, kind::DICT, count + 1);
    Ok(replaced)
}

/// Reads the dict container `reference` names, for the print of a dict (R3):
/// `read` runs with a view on a temporary root of the container, which ends
/// before the return. R3 collects nothing, so the reference stays valid for
/// the call (M2).
pub fn with_dict_reference<R>(
    ctx: &mut AzroThread,
    reference: ManagedRef,
    read: impl FnOnce(&mut AzroThread, &Rooted<ManagedDict>) -> R,
) -> Result<R, HeapError> {
    let dict = Rooted::<ManagedDict>::register(ctx, reference);
    let read = read(ctx, &dict);
    let _ = dict.remove(ctx);
    Ok(read)
}

/// The slot of the entry of the dict `dict` whose key equals `key`, `None`
/// when the key is absent: the probe of the reads and of the store. The key
/// is hashed here, so an unhashable key is refused before the dict is read.
/// Allocates nothing, never collects (M3).
fn lookup(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
    key: &Element,
) -> Result<Option<usize>, HeapError> {
    let hash = hash_of_key(ctx, key)?;
    let container = dict_container(ctx, dict)?;
    let (storage, capacity) = dict_storage_of(container)?;
    let address = address_of(storage)?;
    let (slot, found) = probe(ctx, address, capacity, hash, Some(key))?;
    Ok(found.then_some(slot))
}

/// The reference of the dict container the handle of `dict` names, through
/// its slot (M1). The kind is read from the object, not from the wrapper.
fn dict_container(
    ctx: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
) -> Result<ManagedRef, HeapError> {
    // The handle may name a slot of the global root table (AZ-0149): a dict
    // read from a module-level binding.
    let reference = reference_of_handle(ctx, dict.handle().bits())?;
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != kind::DICT {
        return Err(HeapError::Runtime(
            "a handle to a dict names another kind".to_owned(),
        ));
    }
    Ok(reference)
}

/// The storage object the slot of the dict container `container` names, and
/// its capacity. The reference is valid until the next collection-capable
/// call (M2).
fn dict_storage_of(container: ManagedRef) -> Result<(ManagedRef, usize), HeapError> {
    let storage = load_slot(container)?
        .ok_or_else(|| HeapError::Runtime("a dict container names no storage object".to_owned()))?;
    let word = header_at(address_of(storage)?);
    if object::header_kind(word) != kind::DICT_STORAGE {
        return Err(HeapError::Runtime(
            "a dict container names an object of another kind".to_owned(),
        ));
    }
    Ok((storage, object::header_data(word) as usize))
}

/// The number of live entries of a dict storage of `capacity` entries at
/// which the next insertion grows it: seven eighths of the capacity, rounded
/// down (the plan, section 3). A power of two of at least 8 gives 7, 14, 28,
/// and a probe of a table at that load always meets a free slot.
fn full_at(capacity: usize) -> usize {
    capacity / 8 * 7
}

/// The capacity a dict of `capacity` entries takes for the `count` entries
/// it holds and the one more coming: the next power of two of the double,
/// at most [`MAX_DICT_CAPACITY`]. The cap is the guardrail of a list
/// ([`COLLECTION_LIMIT`]) in the only shape a dict storage takes, a power
/// of two (D-C4): the largest one that holds the limit. At the cap the
/// result equals the capacity, and the caller does not grow then.
fn grown_capacity(capacity: usize, count: usize) -> usize {
    capacity
        .saturating_mul(2)
        .max(count + 1)
        .next_power_of_two()
        .min(MAX_DICT_CAPACITY)
}

/// Allocates the storage object of a dict of `capacity` entries: the complete
/// zero fill of its payload runs inside `init`, before `post_alloc` (A3), so
/// no pause and no scan can meet a word of it that holds anything but zero:
/// the unused reference words and the `used` bytes included.
fn alloc_dict_storage(ctx: &mut AzroThread, capacity: usize) -> Result<Address, HeapError> {
    let size = object::dict_storage_bytes(capacity);
    alloc_object(ctx, kind::DICT_STORAGE, capacity as u64, size, |address| {
        // SAFETY: the allocation covers `size` bytes: the header word, which
        // is written already, then the arrays and the bytes, which are zeroed
        // here over their whole extent, the padding included.
        unsafe {
            std::ptr::write_bytes(
                (address + HEADER_BYTES).to_mut_ptr::<u8>(),
                0,
                size - HEADER_BYTES,
            );
        }
    })
}

/// Whether the entry `index` of the dict storage at `address`, of `capacity`
/// entries, is occupied.
fn used_at(address: Address, capacity: usize, index: usize) -> bool {
    // SAFETY: `index` is below the capacity of a live dict storage; its
    // `used` byte is within the object.
    unsafe { (address + object::dict_entry_offsets(capacity, index)[7]).load::<u8>() != 0 }
}

/// The value of the entry `index` of the dict storage at `address`, of
/// `capacity` entries, as an element. The reference word is loaded atomically,
/// as its stores are.
fn value_at(address: Address, capacity: usize, index: usize) -> Element {
    let offsets = object::dict_entry_offsets(capacity, index);
    // SAFETY: the entry `index` is within a live dict storage of `capacity`
    // entries: its words are within the object.
    unsafe {
        Element {
            meta: (address + offsets[3]).load::<u64>(),
            payload: (address + offsets[4]).load::<u64>(),
            reference: ManagedRef::from_bits(
                atomic_word(address + offsets[5]).load(Ordering::Relaxed),
            ),
        }
    }
}

/// Walks the probe sequence of `hash` in the dict storage at `address`, of
/// `capacity` entries (a power of two): the start slot is the low bits of the
/// hash and the next slot is the one after it, the last wrapping to the first
/// (linear probing). With `key`, the result is the slot whose key equals it
/// (`true`), or the first unused slot of the sequence (`false`: the key is
/// absent, and that slot is where a store puts it). Without a key, the
/// rehash of a growth asks for the first unused slot. The table is never
/// full ([`full_at`]), so the walk ends.
fn probe(
    ctx: &AzroThread,
    address: Address,
    capacity: usize,
    hash: u64,
    key: Option<&Element>,
) -> Result<(usize, bool), HeapError> {
    debug_assert!(capacity.is_power_of_two() && capacity > 0);
    let mask = capacity - 1;
    let mut index = (hash as usize) & mask;
    loop {
        if !used_at(address, capacity, index) {
            return Ok((index, false));
        }
        if let Some(key) = key {
            let offsets = object::dict_entry_offsets(capacity, index);
            // SAFETY: the entry `index` is within the storage; `hash` is a
            // plain word.
            let stored_hash = unsafe { (address + offsets[6]).load::<u64>() };
            if stored_hash == hash && keys_equal(ctx, address, offsets, key)? {
                return Ok((index, true));
            }
        }
        index = (index + 1) & mask;
    }
}

/// Whether the key stored at the entry of `offsets` (the offsets of its
/// words) equals `key`: the equality of the table of [`hash_of_key`], so two
/// keys with one hash are told apart as `==` tells them apart in the
/// language (A11, the decision (161)). Keys of different families (a number,
/// a bool, the null value, a string) are never equal; two numbers compare as
/// `double`s; two strings compare by their bytes.
fn keys_equal(
    ctx: &AzroThread,
    address: Address,
    offsets: [usize; 8],
    key: &Element,
) -> Result<bool, HeapError> {
    // SAFETY: the offsets are those of an entry within a live dict storage;
    // the reference word is loaded atomically, as its stores are.
    let (meta, payload, reference) = unsafe {
        (
            (address + offsets[0]).load::<u64>(),
            (address + offsets[1]).load::<u64>(),
            atomic_word(address + offsets[2]).load(Ordering::Relaxed),
        )
    };
    Ok(match (meta as u8, key.meta as u8) {
        (kind::INT | kind::FLOAT, kind::INT | kind::FLOAT) => {
            numeric_value(meta, payload) == numeric_value(key.meta, key.payload)
        }
        (kind::BOOL, kind::BOOL) => payload == key.payload,
        (kind::NONE, kind::NONE) => true,
        (kind::STR_STATIC | kind::STR, kind::STR_STATIC | kind::STR) => {
            let stored = key_bytes(ctx, meta, payload, ManagedRef::from_bits(reference))?;
            let probe = key_bytes(ctx, key.meta, key.payload, key.reference)?;
            stored == probe
        }
        _ => false,
    })
}

/// The value of a number key as the table compares and hashes it: the
/// `double` the compiled `==` converts an `int` to, or the `float` itself.
fn numeric_value(meta: u64, payload: u64) -> f64 {
    if meta as u8 == kind::INT {
        (payload as i64) as f64
    } else {
        f64::from_bits(payload)
    }
}

/// The bytes of a string key: those of a static string, from its borrowed
/// pair (3.3), or those of the managed string its reference names, borrowed
/// while `ctx` is shared (M2). Any other key is an internal error.
fn key_bytes(
    ctx: &AzroThread,
    meta: u64,
    payload: u64,
    reference: ManagedRef,
) -> Result<&[u8], HeapError> {
    if meta as u8 == kind::STR_STATIC {
        let len = (meta >> 8) as usize;
        // SAFETY: the bytes of a static string live in the executable's
        // static storage for the whole process (3.2) and are borrowed here.
        return Ok(unsafe { std::slice::from_raw_parts(payload as *const u8, len) });
    }
    string_bytes_at(ctx, reference)
}

/// Stores the pair `key`, `value` with the hash `hash` into the entry `index`
/// of the dict storage at `address`, of `capacity` entries: the key's two
/// words, its reference word through the barrier, the value's words the same
/// way, then the hash and the `used` byte as plain words, the byte last, so
/// the entry reads occupied once its words are in place (D-C5: the barrier
/// runs when a reference word holds a reference or will hold one).
fn store_pair(
    ctx: &mut AzroThread,
    address: Address,
    capacity: usize,
    index: usize,
    key: &Element,
    value: &Element,
    hash: u64,
) -> Result<(), HeapError> {
    let offsets = object::dict_entry_offsets(capacity, index);
    store_reference_word(ctx, address, offsets[2], key.reference.bits())?;
    // SAFETY: the entry `index` is within the storage; its words are plain
    // words, which the collector never loads as slots.
    unsafe {
        (address + offsets[0]).store(key.meta);
        (address + offsets[1]).store(key.payload);
        (address + offsets[6]).store(hash);
        (address + offsets[7]).store(1u8);
    }
    store_value(ctx, address, capacity, index, value)
}

/// Stores `value` into the value words of the entry `index` of the dict
/// storage at `address`, of `capacity` entries: the two plain words, and the
/// reference word through the barrier of LXR before its atomic store, when
/// the word holds a reference or will hold one (D-C5). The key of the entry
/// stays.
fn store_value(
    ctx: &mut AzroThread,
    address: Address,
    capacity: usize,
    index: usize,
    value: &Element,
) -> Result<(), HeapError> {
    let offsets = object::dict_entry_offsets(capacity, index);
    store_reference_word(ctx, address, offsets[5], value.reference.bits())?;
    // SAFETY: the entry `index` is within the storage; the two words are
    // plain words.
    unsafe {
        (address + offsets[3]).store(value.meta);
        (address + offsets[4]).store(value.payload);
    }
    Ok(())
}

/// Stores `reference` into the reference word at `offset` of the object at
/// `address`, through the barrier of LXR before the atomic store: the barrier
/// runs when the word holds a reference or will hold one (D-C5), and records
/// the old target and the slot.
fn store_reference_word(
    ctx: &mut AzroThread,
    address: Address,
    offset: usize,
    reference: u64,
) -> Result<(), HeapError> {
    // SAFETY: `offset` is that of a reference word of a live storage object;
    // it is loaded atomically, as its stores are.
    let old = unsafe { atomic_word(address + offset).load(Ordering::Relaxed) };
    if old != 0 || reference != 0 {
        let mutator = bound_mutator(ctx)?;
        let target = (reference != 0).then(|| {
            // SAFETY: any integer is a valid address value; `reference` is
            // not zero here.
            let target = unsafe { Address::from_usize(reference as usize) };
            AzroVM::reference_at(target)
        });
        memory_manager::object_reference_write_pre(
            mutator,
            AzroVM::reference_at(address),
            AzroSlot::from_address(address + offset),
            target,
        );
    }
    // SAFETY: the word is within the object; it is stored atomically, after
    // the barrier.
    unsafe { atomic_word(address + offset).store(reference, Ordering::Relaxed) };
    Ok(())
}

/// Rehashes the `capacity` entries of the dict storage `from` into the dict
/// storage `to`, which holds more: every occupied entry goes through
/// [`store_pair`] at the first free slot of the probe of its cached hash, so
/// every reference word of the new storage goes through the barrier (D-C7).
/// The keys are not read: their hashes travelled with them.
fn rehash(
    ctx: &mut AzroThread,
    from: ManagedRef,
    capacity: usize,
    to: Address,
    to_capacity: usize,
) -> Result<(), HeapError> {
    let source = address_of(from)?;
    for index in 0..capacity {
        if !used_at(source, capacity, index) {
            continue;
        }
        let offsets = object::dict_entry_offsets(capacity, index);
        // SAFETY: both objects are live dict storages, of `capacity` and
        // `to_capacity` entries, and `index` is below `capacity`: the words
        // of the entry are within the source. The reference words are loaded
        // atomically, as their stores are.
        let (key, value, hash) = unsafe {
            (
                Element {
                    meta: (source + offsets[0]).load::<u64>(),
                    payload: (source + offsets[1]).load::<u64>(),
                    reference: ManagedRef::from_bits(
                        atomic_word(source + offsets[2]).load(Ordering::Relaxed),
                    ),
                },
                Element {
                    meta: (source + offsets[3]).load::<u64>(),
                    payload: (source + offsets[4]).load::<u64>(),
                    reference: ManagedRef::from_bits(
                        atomic_word(source + offsets[5]).load(Ordering::Relaxed),
                    ),
                },
                (source + offsets[6]).load::<u64>(),
            )
        };
        let (slot, _) = probe(ctx, to, to_capacity, hash, None)?;
        store_pair(ctx, to, to_capacity, slot, &key, &value, hash)?;
    }
    Ok(())
}

/// Roots the reference of `element` in a temporary handle when it carries
/// one, for a growth that may run a pause (M2).
fn root_reference(ctx: &mut AzroThread, element: &Element) -> Option<Rooted<()>> {
    (element.reference.bits() != 0).then(|| Rooted::<()>::register(ctx, element.reference))
}

/// Reads the reference `reference` again through its temporary root `kept`,
/// when there is one: the value the pause left in the slot.
fn reread(
    ctx: &mut AzroThread,
    kept: Option<&Rooted<()>>,
    reference: ManagedRef,
) -> Result<ManagedRef, HeapError> {
    match kept {
        Some(kept) => kept.load(ctx).map_err(unknown_handle),
        None => Ok(reference),
    }
}

fn unroot(ctx: &mut AzroThread, kept: Option<Rooted<()>>) {
    if let Some(kept) = kept {
        let _ = kept.remove(ctx);
    }
}

/// The finalizer of splitmix64: avalanches a word so that the low bits, which
/// index a storage of a power of two entries, depend on every bit of the
/// input.
fn mix64(mut word: u64) -> u64 {
    word = (word ^ (word >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    word = (word ^ (word >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    word ^ (word >> 31)
}

/// FNV-1a over `bytes` (D-C9): the hash of a string key before the
/// avalanche.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01B3)
    })
}

/// A `float` key as the table hashes it: `-0.0` and `0.0` are equal, so they
/// hash alike; any other value hashes its bits.
fn canonical_float(value: f64) -> f64 {
    if value == 0.0 { 0.0 } else { value }
}

/// The tags that keep the hash of a `bool` and that of the null value apart
/// from the hashes of the numbers they could be mistaken for: `true == 1` is
/// a type error in the language, so `true` is no key `1` (the decision
/// (161)), and their hashes differ.
const HASH_OF_BOOL: u64 = 0x9E37_79B9_7F4A_7C15;
const HASH_OF_NONE: u64 = 0xC2B2_AE3D_27D4_EB4F;

/// The reference of the list container the handle of `list` names, through
/// its slot (M1). The kind is read from the object, not from the wrapper.
fn sequence_container(
    ctx: &mut AzroThread,
    list: &Rooted<ManagedList>,
) -> Result<ManagedRef, HeapError> {
    // The handle may name a slot of the global root table (AZ-0149): a list
    // read from a module-level binding.
    let reference = reference_of_handle(ctx, list.handle().bits())?;
    let address = address_of(reference)?;
    // A tuple container (AZ-0159, decision (440)) has the layout of a list
    // container: the same walk reads both, under the kind of the header.
    if !matches!(
        object::header_kind(header_at(address)),
        kind::LIST | kind::TUPLE
    ) {
        return Err(HeapError::Runtime(
            "a handle to a list names another kind".to_owned(),
        ));
    }
    Ok(reference)
}

/// Builds a tuple of the element boxes `boxes` on the managed heap (AZ-0159,
/// decision (440)): a container of kind `AZVK_TUPLE` whose header carries the
/// count and whose slot names a storage of exactly the count (decision (445)),
/// rooted in a new handle slot of `ctx`. Every element is validated before the
/// first allocation (A9); each is resolved again right before its store, since
/// the allocations may run a pause (M1, M2). A tuple is never stored into
/// after its creation. An exhausted heap is [`HeapError::OutOfMemory`] with
/// nothing rooted (A4); a count over [`COLLECTION_LIMIT`] is the error 13.
pub fn new_tuple(
    ctx: &mut AzroThread,
    boxes: &[AzroValue],
) -> Result<Rooted<ManagedList>, HeapError> {
    let count = boxes.len();
    if count > COLLECTION_LIMIT {
        return Err(fail(
            ctx,
            HeapError::SizeLimit {
                limit: COLLECTION_LIMIT,
            },
        ));
    }
    for value in boxes {
        element_of_box_unrecorded(ctx, value).map_err(|error| fail(ctx, error))?;
    }
    let container = alloc_object(
        ctx,
        kind::TUPLE,
        count as u64,
        object::LIST_BYTES,
        |address| {
            // SAFETY: the allocation covers the header word and the slot.
            unsafe { (address + LIST_SLOT_OFFSET).store(0u64) };
        },
    )?;
    let container = root_new_object::<ManagedList>(ctx, container);
    let storage = match alloc_storage(ctx, count) {
        Ok(address) => address,
        Err(error) => {
            // A4: nothing stays rooted for a tuple that was not built.
            let _ = container.remove(ctx);
            return Err(fail(ctx, error));
        }
    };
    let rooted_storage = root_new_object::<ManagedList>(ctx, storage);
    let storage = ManagedRef::from_bits(storage.as_usize() as u64);
    let named = container
        .load(ctx)
        .map_err(unknown_handle)
        .and_then(|container| store_storage(ctx, container, storage));
    // The slot of the container names the storage from here on: the
    // temporary handle ends, and no pause can have fallen in between.
    let _ = rooted_storage.remove(ctx);
    if let Err(error) = named {
        let _ = container.remove(ctx);
        return Err(fail(ctx, error));
    }
    let address = address_of(storage)?;
    for (index, value) in boxes.iter().enumerate() {
        // The allocations above may have run a pause that moved the objects
        // the handles name: each element is resolved again right before its
        // store (M1, M2).
        let stored = element_of_box(ctx, value).and_then(|element| {
            store_element_words(
                ctx,
                address,
                count,
                index,
                element.meta,
                element.payload,
                element.reference.bits(),
            )
        });
        if let Err(error) = stored {
            let _ = container.remove(ctx);
            return Err(error);
        }
    }
    Ok(container)
}

/// The count of the list container `container`: the data bits of its header
/// word.
fn count_of(container: ManagedRef) -> Result<usize, HeapError> {
    Ok(object::header_data(header_at(address_of(container)?)) as usize)
}

/// The storage object the slot of the list container `container` names, and
/// its capacity. The reference is valid until the next collection-capable
/// call (M2).
fn storage_of(container: ManagedRef) -> Result<(ManagedRef, usize), HeapError> {
    let storage = load_slot(container)?
        .ok_or_else(|| HeapError::Runtime("a list container names no storage object".to_owned()))?;
    let word = header_at(address_of(storage)?);
    if object::header_kind(word) != kind::LIST_STORAGE {
        return Err(HeapError::Runtime(
            "a list container names an object of another kind".to_owned(),
        ));
    }
    Ok((storage, object::header_data(word) as usize))
}

fn out_of_range(index: usize, count: usize) -> HeapError {
    HeapError::Runtime(format!("index out of range: {index}, length {count}"))
}

/// Allocates the storage object of a list of `capacity` elements: the
/// complete zero fill of its payload runs inside `init`, before
/// `post_alloc` (A3), so no pause and no scan can meet a word of it that
/// holds anything but zero: the unused reference words included.
fn alloc_storage(ctx: &mut AzroThread, capacity: usize) -> Result<Address, HeapError> {
    let size = object::list_storage_bytes(capacity);
    alloc_object(ctx, kind::LIST_STORAGE, capacity as u64, size, |address| {
        // SAFETY: the allocation covers `size` bytes: the header word, which
        // is written already, then the arrays, which are zeroed here over
        // their whole extent.
        unsafe {
            std::ptr::write_bytes(
                (address + HEADER_BYTES).to_mut_ptr::<u8>(),
                0,
                size - HEADER_BYTES,
            );
        }
    })
}

/// The object the reference slot of the list container `container` names:
/// its storage object, or `None` when the slot is clear. The reference is
/// valid until the next collection-capable call (M2). A null reference is an
/// internal error.
pub fn load_slot(container: ManagedRef) -> Result<Option<ManagedRef>, HeapError> {
    let address = address_of(container)?;
    // SAFETY: `container` names a live list container, whose slot is its
    // second word; the read is atomic because the store into the slot is.
    let word = unsafe { slot_pointer(address).load(Ordering::Relaxed) };
    Ok((word != 0).then(|| ManagedRef::from_bits(word)))
}

/// The reference slot of the list container at `address` as an atomic word:
/// the concurrent workers of a pause load it atomically (MMTk
/// `vm/slot.rs`), so the runtime stores and loads it atomically too
/// (condition C3 of the review of VERIFY-18).
///
/// # Safety
///
/// `address` must be the start of a live list container.
unsafe fn slot_pointer(address: Address) -> &'static std::sync::atomic::AtomicU64 {
    unsafe { &*((address + LIST_SLOT_OFFSET).to_mut_ptr::<std::sync::atomic::AtomicU64>()) }
}

/// The word at `address` as an atomic word: a reference word of a storage
/// object or the header word of a container, which the workers of a pause
/// read while the mutator may store.
///
/// # Safety
///
/// `address` must be the address of a word of a live managed object.
unsafe fn atomic_word(address: Address) -> &'static std::sync::atomic::AtomicU64 {
    unsafe { &*(address.to_mut_ptr::<std::sync::atomic::AtomicU64>()) }
}

/// Stores `storage` into the reference slot of the container `container` (a
/// list or a dict: both name their storage at offset 8), through the write
/// barrier of the collector: the barrier runs before the store, as the plan
/// LXR requires, and records the old target and the slot.
fn store_storage(
    ctx: &mut AzroThread,
    container: ManagedRef,
    storage: ManagedRef,
) -> Result<(), HeapError> {
    let mutator = bound_mutator(ctx)?;
    let address = address_of(container)?;
    let source = AzroVM::reference_at(address);
    let slot = AzroSlot::from_address(address + LIST_SLOT_OFFSET);
    let target = AzroVM::reference_at(address_of(storage)?);
    memory_manager::object_reference_write_pre(mutator, source, slot, Some(target));
    // SAFETY: the slot is the second word of a live list container; the
    // store is atomic, as the workers of a pause read it atomically.
    unsafe { slot_pointer(address).store(storage.bits(), Ordering::Relaxed) };
    Ok(())
}

/// Stores the count of a container into the data bits of its header word: a
/// word store with no barrier, for the header word is not a slot. The kind
/// bits do not change, and the two low bits stay clear.
fn store_count(address: Address, kind: u8, count: usize) {
    let word = object::header_word(kind, count as u64);
    // SAFETY: `address` is the start of a live list container; the store is
    // a whole aligned word, which the workers of a pause read as such.
    unsafe { atomic_word(address).store(word, Ordering::Relaxed) };
}

/// Stores the three words of one element into the entry `index` of the list
/// storage at `address`, of `capacity` elements: `meta` and `payload` as
/// plain words, and the reference word through the barrier of LXR before its
/// atomic store. The barrier runs when the word holds a reference or will
/// hold one (D-C5): a word that stays zero was never a slot the collector
/// counts, and nothing is recorded for it.
fn store_element_words(
    ctx: &mut AzroThread,
    address: Address,
    capacity: usize,
    index: usize,
    meta: u64,
    payload: u64,
    reference: u64,
) -> Result<(), HeapError> {
    let [meta_word, payload_word, reference_word] = [
        object::list_meta_offset(capacity, index),
        object::list_payload_offset(capacity, index),
        object::list_reference_offset(capacity, index),
    ];
    store_words_at(
        ctx,
        address,
        [meta_word, payload_word, reference_word],
        meta,
        payload,
        reference,
    )
}

/// Stores the three words of one element at `words` (the offsets of `meta`,
/// `payload` and the reference word) into the object at `address`: the two
/// words as plain words, and the reference word through the barrier of LXR
/// before its atomic store ([`store_element_words`] gives the rule).
fn store_words_at(
    ctx: &mut AzroThread,
    address: Address,
    words: [usize; 3],
    meta: u64,
    payload: u64,
    reference: u64,
) -> Result<(), HeapError> {
    let [meta_word, payload_word, reference_word] = words;
    // SAFETY: the entry is within a live object; its reference word is
    // loaded atomically, as its stores are.
    let old = unsafe { atomic_word(address + reference_word).load(Ordering::Relaxed) };
    if old != 0 || reference != 0 {
        let mutator = bound_mutator(ctx)?;
        let target = (reference != 0).then(|| {
            // SAFETY: any integer is a valid address value; `reference` is
            // not zero here.
            let target = unsafe { Address::from_usize(reference as usize) };
            AzroVM::reference_at(target)
        });
        memory_manager::object_reference_write_pre(
            mutator,
            AzroVM::reference_at(address),
            AzroSlot::from_address(address + reference_word),
            target,
        );
    }
    // SAFETY: the three words of the entry are within the object; the
    // reference word is stored atomically, after the barrier.
    unsafe {
        (address + meta_word).store(meta);
        (address + payload_word).store(payload);
        atomic_word(address + reference_word).store(reference, Ordering::Relaxed);
    }
    Ok(())
}

/// Creates the environment of a closure (AZ-0066, slice 2) holding the
/// `values` the lambda captured, in order, and roots it in a new handle slot
/// of `ctx`. `descriptor` is the address of the static descriptor of the
/// lifted function, which R13 reads for the name and the parameters of the
/// closure. The object is rooted before any captured reference is stored
/// into it, since the allocation may run a pause (the birth rule), and each
/// reference word goes through the barrier of LXR. An exhausted heap is
/// [`HeapError::OutOfMemory`]; a count over [`COLLECTION_LIMIT`] is the
/// error 13, tested before anything is allocated.
pub fn new_environment(
    ctx: &mut AzroThread,
    descriptor: u64,
    values: &[AzroValue],
) -> Result<Rooted<ManagedEnvironment>, HeapError> {
    let count = values.len();
    if count > COLLECTION_LIMIT {
        return Err(fail(
            ctx,
            HeapError::SizeLimit {
                limit: COLLECTION_LIMIT,
            },
        ));
    }
    let address = alloc_object(
        ctx,
        kind::ENVIRONMENT,
        count as u64,
        object::environment_bytes(count),
        |address| {
            // SAFETY: the allocation covers the header word, the descriptor
            // word and the three arrays, which are zeroed over their extent.
            unsafe {
                (address + object::ENVIRONMENT_DESCRIPTOR_OFFSET).store(descriptor);
                let first = address + HEADER_BYTES + object::OBJECT_ALIGN;
                std::ptr::write_bytes(
                    first.to_mut_ptr::<u64>(),
                    0,
                    object::LIST_ENTRY_WORDS * count,
                );
            }
        },
    )?;
    let rooted = root_new_object::<ManagedEnvironment>(ctx, address);
    for (index, value) in values.iter().enumerate() {
        // The allocation above may have run a pause that moved the objects
        // the handles name: each box is resolved again right before its
        // store (M1, M2), as R23 does for the elements of a list.
        let element = element_of_box(ctx, value)?;
        store_words_at(
            ctx,
            address,
            object::environment_offsets(count, index),
            element.meta,
            element.payload,
            element.reference.bits(),
        )?;
    }
    Ok(rooted)
}

/// The address of the static descriptor of the lifted function whose
/// environment is the object `reference` names; for the print of a closure
/// an element holds (AZ-0066, slice 2). Allocates nothing, never collects.
pub fn environment_descriptor_of(
    ctx: &mut AzroThread,
    reference: ManagedRef,
) -> Result<u64, HeapError> {
    let address = address_of(reference).map_err(|error| fail(ctx, error))?;
    if object::header_kind(header_at(address)) != kind::ENVIRONMENT {
        return Err(fail(
            ctx,
            HeapError::Runtime(
                "a reference to the environment of a closure names an object of another kind"
                    .to_owned(),
            ),
        ));
    }
    // SAFETY: the object is a live environment; its second word names the
    // static descriptor.
    Ok(unsafe { (address + object::ENVIRONMENT_DESCRIPTOR_OFFSET).load::<u64>() })
}

/// The environment the handle `handle` names (the payload of a function box
/// flagged as a closure), checked to name a live object of the kind.
pub fn environment_of_handle(
    ctx: &mut AzroThread,
    handle: u64,
) -> Result<Rooted<ManagedEnvironment>, HeapError> {
    let environment = Rooted::<ManagedEnvironment>::from_handle(RootHandle::from_bits(handle));
    environment_address(ctx, &environment).map_err(|error| fail(ctx, error))?;
    Ok(environment)
}

/// The address of the static descriptor of the lifted function whose
/// environment `handle` names, read through the handle. Allocates nothing,
/// never collects (M3).
pub fn environment_descriptor(ctx: &mut AzroThread, handle: u64) -> Result<u64, HeapError> {
    let environment = Rooted::<ManagedEnvironment>::from_handle(RootHandle::from_bits(handle));
    let address = environment_address(ctx, &environment).map_err(|error| fail(ctx, error))?;
    // SAFETY: the object is a live environment; its second word names the
    // static descriptor.
    Ok(unsafe { (address + object::ENVIRONMENT_DESCRIPTOR_OFFSET).load::<u64>() })
}

/// The captured value at `index` of the environment `environment`: its two
/// words and the reference of its object, as [`list_get`] reads an element.
/// An index out of range is an internal error of the runtime. Allocates
/// nothing on the managed heap and never collects (M3).
pub fn environment_get(
    ctx: &mut AzroThread,
    environment: &Rooted<ManagedEnvironment>,
    index: usize,
) -> Result<Element, HeapError> {
    let address = environment_address(ctx, environment).map_err(|error| fail(ctx, error))?;
    let count = object::header_data(header_at(address)) as usize;
    if index >= count {
        return Err(fail(ctx, out_of_range(index, count)));
    }
    let [meta, payload, reference] = object::environment_offsets(count, index);
    // SAFETY: the index is below the count, so the three words are within the
    // object; the reference word is loaded atomically, as its stores are.
    Ok(unsafe {
        Element {
            meta: (address + meta).load::<u64>(),
            payload: (address + payload).load::<u64>(),
            reference: ManagedRef::from_bits(
                atomic_word(address + reference).load(Ordering::Relaxed),
            ),
        }
    })
}

/// The address of the environment `environment` names through its handle,
/// which must name a live object of the kind. The handle names a slot of the
/// root structure of the calling thread or, for the environment of a closure
/// held by a module-level binding, a slot of the global root table
/// (AZ-0149): the resolution of R13 and R40 goes through
/// [`reference_of_handle`], as the services of a list and a dict do, so a
/// closure registered by a binding is called and read after the frame that
/// built its environment has released its own handle.
fn environment_address(
    ctx: &mut AzroThread,
    environment: &Rooted<ManagedEnvironment>,
) -> Result<Address, HeapError> {
    let reference = reference_of_handle(ctx, environment.handle().bits())?;
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != kind::ENVIRONMENT {
        return Err(HeapError::Runtime(
            "a handle to the environment of a closure names an object of another kind".to_owned(),
        ));
    }
    Ok(address)
}

/// Creates a class object (AZ-0158, R46; the decision (448)) over the static
/// class descriptor at `descriptor`, with the reference of its base class
/// object in its base slot (`base` names a class box, or is `None` for a class
/// without a base), and roots it in a new handle slot of `ctx`. The word that
/// names the descriptor is an immediate, written before the object is rooted;
/// the base slot is a reference word, stored through the barrier of LXR once
/// the object is rooted, from the reference the base box names **after** the
/// allocation, which may run a pause that moved the base (M1, M2). A base box
/// that is no class box is an internal error of the runtime, and the creation
/// then roots nothing (A4). An exhausted heap is [`HeapError::OutOfMemory`].
pub fn new_class(
    ctx: &mut AzroThread,
    descriptor: u64,
    base: Option<&AzroValue>,
) -> Result<Rooted<ManagedClass>, HeapError> {
    let address = alloc_object(ctx, kind::CLASS, 0, object::CLASS_BYTES, |address| {
        // SAFETY: the allocation covers the header word, the descriptor word
        // and the base slot.
        unsafe {
            (address + object::CLASS_DESCRIPTOR_OFFSET).store(descriptor);
            (address + object::CLASS_BASE_OFFSET).store(0u64);
        }
    })?;
    let rooted = root_new_object::<ManagedClass>(ctx, address);
    if let Some(base) = base {
        // Resolved again right before the store: the allocation above may
        // have run a pause that moved the base class object (M1, M2).
        let named = element_of_box_unrecorded(ctx, base).and_then(|element| {
            if element.reference.bits() == 0 || element.meta as u8 != kind::CLASS {
                return Err(HeapError::Runtime(
                    "the base of a class is not a class box".to_owned(),
                ));
            }
            store_reference_word(
                ctx,
                address,
                object::CLASS_BASE_OFFSET,
                element.reference.bits(),
            )
        });
        if let Err(error) = named {
            // A4: a class that was not created roots nothing.
            let _ = rooted.remove(ctx);
            return Err(error);
        }
    }
    Ok(rooted)
}

/// The class the handle `handle` names (the `payload` of a box of kind
/// `AZVK_CLASS`): a view on the slot of the caller, which keeps owning it.
/// The handle names a slot of the root structure of the calling thread or, for
/// a class held by a module-level binding, a slot of the global root table
/// (AZ-0149), through [`reference_of_handle`]. The handle must name a live
/// slot holding a class object; any other is an internal error of the
/// runtime. Allocates nothing, never collects (M3).
pub fn class_of_handle(
    ctx: &mut AzroThread,
    handle: u64,
) -> Result<Rooted<ManagedClass>, HeapError> {
    let class = Rooted::<ManagedClass>::from_handle(RootHandle::from_bits(handle));
    class_address(ctx, &class).map_err(|error| fail(ctx, error))?;
    Ok(class)
}

/// The instance the handle `handle` names (the `payload` of a box of kind
/// `AZVK_INSTANCE`), checked as [`class_of_handle`] checks a class. The
/// handle may name a slot of the global root table (AZ-0149). Allocates
/// nothing, never collects (M3).
pub fn instance_of_handle(
    ctx: &mut AzroThread,
    handle: u64,
) -> Result<Rooted<ManagedInstance>, HeapError> {
    let instance = Rooted::<ManagedInstance>::from_handle(RootHandle::from_bits(handle));
    instance_address(ctx, &instance).map_err(|error| fail(ctx, error))?;
    Ok(instance)
}

/// The address of the static class descriptor the class object `class` names,
/// read through its handle: an immediate that never moves. Allocates nothing,
/// never collects (M3).
pub fn class_descriptor(
    ctx: &mut AzroThread,
    class: &Rooted<ManagedClass>,
) -> Result<u64, HeapError> {
    let address = class_address(ctx, class).map_err(|error| fail(ctx, error))?;
    // SAFETY: the object is a live class object; its second word names the
    // static descriptor.
    Ok(unsafe { (address + object::CLASS_DESCRIPTOR_OFFSET).load::<u64>() })
}

/// The address of the static class descriptor of the class object `reference`
/// names; for the print of an instance an element holds. Allocates nothing,
/// never collects.
pub fn class_descriptor_of(ctx: &mut AzroThread, reference: ManagedRef) -> Result<u64, HeapError> {
    let address = address_of(reference).map_err(|error| fail(ctx, error))?;
    if object::header_kind(header_at(address)) != kind::CLASS {
        return Err(fail(
            ctx,
            HeapError::Runtime("a reference to a class names an object of another kind".to_owned()),
        ));
    }
    // SAFETY: the object is a live class object; its second word names the
    // static descriptor.
    Ok(unsafe { (address + object::CLASS_DESCRIPTOR_OFFSET).load::<u64>() })
}

/// The reference of the base class object of the class `class`, or `None`
/// when the class has no base: its one reference slot, read through the
/// handle. The reference is valid until the next collection-capable call
/// (M2). Allocates nothing, never collects (M3).
pub fn class_base(
    ctx: &mut AzroThread,
    class: &Rooted<ManagedClass>,
) -> Result<Option<ManagedRef>, HeapError> {
    let address = class_address(ctx, class).map_err(|error| fail(ctx, error))?;
    // SAFETY: the base slot is the third word of a live class object; it is
    // loaded atomically, as its store is.
    let word = unsafe { atomic_word(address + object::CLASS_BASE_OFFSET).load(Ordering::Relaxed) };
    Ok((word != 0).then(|| ManagedRef::from_bits(word)))
}

/// Creates an instance (AZ-0158, R47) of the class the box `class` names,
/// holding `fields` fields that all read unassigned, and roots it in a new
/// handle slot of `ctx`. The object is the environment layout over the class
/// reference: the word at offset 8 holds the reference of the class object, a
/// slot stored through the barrier of LXR once the object is rooted, from the
/// reference the class box names **after** the allocation, which may run a
/// pause that moved the class object (M1, M2); the field words are zero over
/// their whole extent, so a field reads `AZVK_INVALID` until its first store.
/// A count over [`COLLECTION_LIMIT`] is the error 13, tested before anything
/// is allocated. A class box that names no class object is an internal error
/// of the runtime, and the creation then roots nothing (A4). An exhausted
/// heap is [`HeapError::OutOfMemory`].
pub fn new_instance(
    ctx: &mut AzroThread,
    class: &AzroValue,
    fields: usize,
) -> Result<Rooted<ManagedInstance>, HeapError> {
    if fields > COLLECTION_LIMIT {
        return Err(fail(
            ctx,
            HeapError::SizeLimit {
                limit: COLLECTION_LIMIT,
            },
        ));
    }
    let address = alloc_object(
        ctx,
        kind::INSTANCE,
        fields as u64,
        object::instance_bytes(fields),
        |address| {
            // SAFETY: the allocation covers the header word, the class word
            // and the three arrays, which are zeroed over their extent.
            unsafe {
                (address + object::INSTANCE_CLASS_OFFSET).store(0u64);
                let first = address + HEADER_BYTES + object::OBJECT_ALIGN;
                std::ptr::write_bytes(
                    first.to_mut_ptr::<u64>(),
                    0,
                    object::LIST_ENTRY_WORDS * fields,
                );
            }
        },
    )?;
    let rooted = root_new_object::<ManagedInstance>(ctx, address);
    // Resolved again right before the store: the allocation above may have
    // run a pause that moved the class object (M1, M2).
    let named = element_of_box_unrecorded(ctx, class).and_then(|element| {
        if element.reference.bits() == 0 || element.meta as u8 != kind::CLASS {
            return Err(HeapError::Runtime(
                "the class of an instance is not a class box".to_owned(),
            ));
        }
        store_reference_word(
            ctx,
            address,
            object::INSTANCE_CLASS_OFFSET,
            element.reference.bits(),
        )
    });
    if let Err(error) = named {
        // A4: an instance that was not created roots nothing.
        let _ = rooted.remove(ctx);
        return Err(fail(ctx, error));
    }
    Ok(rooted)
}

/// The reference of the class object of the instance `instance`: the word at
/// offset 8, read through the handle of the instance. The reference is valid
/// until the next collection-capable call (M2): the class object lives as
/// long as the instance, which names it from a slot the collector rewrites.
/// Allocates nothing, never collects (M3).
pub fn instance_class(
    ctx: &mut AzroThread,
    instance: &Rooted<ManagedInstance>,
) -> Result<ManagedRef, HeapError> {
    let address = instance_address(ctx, instance).map_err(|error| fail(ctx, error))?;
    // SAFETY: the class word is the second word of a live instance; it is
    // loaded atomically, as its store is.
    let word =
        unsafe { atomic_word(address + object::INSTANCE_CLASS_OFFSET).load(Ordering::Relaxed) };
    if word == 0 {
        return Err(fail(
            ctx,
            HeapError::Runtime("an instance names no class object".to_owned()),
        ));
    }
    Ok(ManagedRef::from_bits(word))
}

/// The number of fields of the instance `instance`: the data bits of its
/// header word, through its handle. Allocates nothing, never collects (M3).
pub fn instance_field_count(
    ctx: &mut AzroThread,
    instance: &Rooted<ManagedInstance>,
) -> Result<usize, HeapError> {
    let address = instance_address(ctx, instance).map_err(|error| fail(ctx, error))?;
    Ok(object::header_data(header_at(address)) as usize)
}

/// Reads the field at `index` of the instance `instance`: its two words and
/// the reference of its object, as [`environment_get`] reads a captured value;
/// a field not yet assigned reads `AZVK_INVALID` in `meta`. An index out of
/// range is an internal error of the runtime. Allocates nothing on the
/// managed heap and never collects (M3): a reference the field carries is
/// valid until the next collection-capable call.
pub fn instance_get(
    ctx: &mut AzroThread,
    instance: &Rooted<ManagedInstance>,
    index: usize,
) -> Result<Element, HeapError> {
    let address = instance_address(ctx, instance).map_err(|error| fail(ctx, error))?;
    let count = object::header_data(header_at(address)) as usize;
    if index >= count {
        return Err(fail(ctx, out_of_range(index, count)));
    }
    let [meta, payload, reference] = object::instance_field_offsets(count, index);
    // SAFETY: the index is below the count, so the three words are within the
    // object; the reference word is loaded atomically, as its stores are.
    Ok(unsafe {
        Element {
            meta: (address + meta).load::<u64>(),
            payload: (address + payload).load::<u64>(),
            reference: ManagedRef::from_bits(
                atomic_word(address + reference).load(Ordering::Relaxed),
            ),
        }
    })
}

/// Stores `element` into the field at `index` of the instance `instance`
/// (R49 in the heap): the two words of the box as plain words, and the
/// reference word through the barrier of LXR before its atomic store
/// ([`store_words_at`] gives the rule). An index out of range is an internal
/// error of the runtime and changes nothing. Allocates nothing, never
/// collects (M3).
pub fn instance_set(
    ctx: &mut AzroThread,
    instance: &Rooted<ManagedInstance>,
    index: usize,
    element: Element,
) -> Result<(), HeapError> {
    let address = instance_address(ctx, instance).map_err(|error| fail(ctx, error))?;
    let count = object::header_data(header_at(address)) as usize;
    if index >= count {
        return Err(fail(ctx, out_of_range(index, count)));
    }
    store_words_at(
        ctx,
        address,
        object::instance_field_offsets(count, index),
        element.meta,
        element.payload,
        element.reference.bits(),
    )
    .map_err(|error| fail(ctx, error))
}

/// The address of the class object `class` names through its handle, which
/// must name a live object of the kind. The handle names a slot of the root
/// structure of the calling thread or a slot of the global root table, for a
/// class held by a module-level binding (AZ-0149): the services of a class
/// resolve it through [`reference_of_handle`], as those of a closure do.
fn class_address(ctx: &mut AzroThread, class: &Rooted<ManagedClass>) -> Result<Address, HeapError> {
    let reference = reference_of_handle(ctx, class.handle().bits())?;
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != kind::CLASS {
        return Err(HeapError::Runtime(
            "a handle to a class names an object of another kind".to_owned(),
        ));
    }
    Ok(address)
}

/// The address of the instance `instance` names through its handle, which
/// must name a live object of the kind; the handle may be a global one
/// (AZ-0149), as for [`class_address`].
fn instance_address(
    ctx: &mut AzroThread,
    instance: &Rooted<ManagedInstance>,
) -> Result<Address, HeapError> {
    let reference = reference_of_handle(ctx, instance.handle().bits())?;
    let address = address_of(reference)?;
    if object::header_kind(header_at(address)) != kind::INSTANCE {
        return Err(HeapError::Runtime(
            "a handle to an instance names an object of another kind".to_owned(),
        ));
    }
    Ok(address)
}

/// Copies the `capacity` elements of the list storage `from` into the list
/// storage `to`, which holds more: the two words of each element as plain
/// words, and each reference word through [`store_element_words`], so every
/// edge of the new storage goes through the barrier (D-C7). The bulk copy of
/// MMTk is not used: it would enqueue the `meta` and `payload` words as slots.
fn copy_elements(
    ctx: &mut AzroThread,
    from: ManagedRef,
    capacity: usize,
    to: Address,
    to_capacity: usize,
) -> Result<(), HeapError> {
    let source = address_of(from)?;
    for index in 0..capacity {
        // SAFETY: both objects are live list storages, of `capacity` and
        // `to_capacity` elements, and `index` is below both capacities: the
        // three words of the entry are within each of them.
        let (meta, payload, reference) = unsafe {
            (
                (source + object::list_meta_offset(capacity, index)).load::<u64>(),
                (source + object::list_payload_offset(capacity, index)).load::<u64>(),
                atomic_word(source + object::list_reference_offset(capacity, index))
                    .load(Ordering::Relaxed),
            )
        };
        store_element_words(ctx, to, to_capacity, index, meta, payload, reference)?;
    }
    Ok(())
}

/// Runs a collection of the whole heap and returns when it is over. The
/// calling thread must be bound as a mutator: it parks for the pause. Before
/// the first allocation of the process the Immix space holds no chunk, and
/// MMTk cannot schedule a pause over an empty chunk map (see
/// [`prime_immix_chunk_map`]): the request is answered `false` without one.
pub fn collect(ctx: &mut AzroThread) -> Result<bool, HeapError> {
    let mmtk = state::mmtk().map_err(|error| fail(ctx, error))?;
    let _ = bound_mutator(ctx)?;
    if !state::ever_allocated_immix() {
        return Ok(false);
    }
    Ok(memory_manager::handle_user_collection_request(
        mmtk,
        state::tls_of(ctx),
        true,
    ))
}

/// Whether the object `reference` names is live under LXR: it holds a
/// reference count, or it is the old copy of an object a pause moved, which
/// the collector reports as live until it is reclaimed. A new object holds no
/// count until the first pause sees it rooted (the birth rule): it is not
/// live for this test before that pause, and it is after it.
pub fn is_live(reference: ManagedRef) -> bool {
    let address = address_from_bits(reference);
    !address.is_zero()
        && ObjectReference::from_raw_address(address).is_some_and(memory_manager::is_live_object)
}

/// Allocates an object of `kind` whose kind's data is `data`, `size` bytes in
/// all, with its header written and `init` run over its payload, and hands it
/// to MMTk's post-allocation. The birth rule mark is set on return. An object
/// above the Immix limit of 16 KiB is allocated in the large-object space:
/// the Immix allocator refuses that size (a debug build panics, a release
/// build would write past the block), and the plan routes the semantics `Los`
/// there.
fn alloc_object(
    ctx: &mut AzroThread,
    kind: u8,
    data: u64,
    size: usize,
    init: impl FnOnce(Address),
) -> Result<Address, HeapError> {
    prime_immix_chunk_map(ctx)?;
    // The test hook of the heap: a collection forced before every
    // allocation proves that the handles a caller holds survive a moving
    // pause (the birth rule forbids calling here with an unrooted birth).
    if state::collect_before_alloc() {
        collect(ctx)?;
    }
    let semantics = if size > state::max_immix_object_bytes() {
        AllocationSemantics::Los
    } else {
        AllocationSemantics::Default
    };
    let address = allocate(ctx, size, semantics)?;
    state::birth_unrooted();
    // SAFETY: the allocation covers `size` bytes from `address`, and its
    // first word is the header.
    unsafe { address.store(object::header_word(kind, data)) };
    init(address);
    memory_manager::post_alloc(
        bound_mutator(ctx)?,
        AzroVM::reference_at(address),
        size,
        semantics,
    );
    Ok(address)
}

/// Makes one allocation in the Immix space before the first allocation of
/// the process, whatever its space. MMTk schedules a pause by iterating the
/// chunk map of the Immix space (`ChunkMap::generate_tasks_batched`,
/// `util/heap/chunk_map.rs`, at the pinned revision) with a step it derives
/// from the number of chunks; while no chunk was ever allocated the step is
/// zero, and the GC worker panics on `step != 0`, which ends the process.
/// A collection the runtime requests meets the same guard in [`collect`];
/// a collection the collector requests by itself, after large objects alone
/// fill the heap, has none. The range of the map only grows, so one
/// allocation is enough for the life of the process. The object is an empty
/// string that nothing names: the next pause reclaims it.
fn prime_immix_chunk_map(ctx: &mut AzroThread) -> Result<(), HeapError> {
    if state::ever_allocated_immix() {
        return Ok(());
    }
    let size = object::HEADER_BYTES;
    let address = allocate(ctx, size, AllocationSemantics::Default)?;
    // SAFETY: the allocation covers the header word.
    unsafe { address.store(object::header_word(kind::STR, 0)) };
    memory_manager::post_alloc(
        bound_mutator(ctx)?,
        AzroVM::reference_at(address),
        size,
        AllocationSemantics::Default,
    );
    Ok(())
}

/// The slack a large object needs over and above its size: MMTk serves it in
/// whole blocks of its large-object space, so the accounting in pages may be
/// short by a block (AZ-0173).
const LARGE_OBJECT_MARGIN: usize = 32 * 1024;

/// Whether the heap can hold a large object of `size` bytes. When the free
/// bytes cannot, one collection of the runtime runs first; `false` when even
/// then they cannot (AZ-0173): a large object asked of MMTk while the heap
/// is full never gets its answer there, for the collector at the pinned
/// revision collects again and again instead of refusing (the mutator
/// parked, the pause never ending), so the runtime refuses the request
/// itself. A collection of the runtime ends in that state, which is what
/// the hook of the heap showed. Small objects are left to MMTk, which
/// refuses them at once.
fn large_object_fits(ctx: &mut AzroThread, size: usize) -> Result<bool, HeapError> {
    // Before the collector started the regular path answers its own error.
    let Some(mmtk) = state::mmtk().ok() else {
        return Ok(true);
    };
    let fits = || {
        let needed = size.saturating_add(LARGE_OBJECT_MARGIN);
        memory_manager::free_bytes(mmtk) >= needed
    };
    if fits() {
        return Ok(true);
    }
    collect(ctx)?;
    Ok(fits())
}

/// Asks the collector for `size` bytes with `semantics`. An allocation MMTk
/// cannot satisfy is the error 15, after every collection MMTk ran for it.
fn allocate(
    ctx: &mut AzroThread,
    size: usize,
    semantics: AllocationSemantics,
) -> Result<Address, HeapError> {
    if semantics == AllocationSemantics::Los && !large_object_fits(ctx, size)? {
        return Err(fail(ctx, HeapError::OutOfMemory));
    }
    let mutator = bound_mutator(ctx)?;
    state::take_out_of_memory();
    let address = memory_manager::alloc(mutator, size, object::OBJECT_ALIGN, 0, semantics);
    if address.is_zero() {
        let exhausted = state::take_out_of_memory();
        return Err(fail(
            ctx,
            if exhausted {
                HeapError::OutOfMemory
            } else {
                HeapError::Runtime("an allocation returned no memory without a report".to_owned())
            },
        ));
    }
    state::note_allocation(semantics == AllocationSemantics::Default);
    Ok(address)
}

/// The first rooting of an object born on this thread: a new handle slot of
/// `ctx` names it, which clears the birth rule mark.
fn root_new_object<T>(ctx: &mut AzroThread, address: Address) -> Rooted<T> {
    let rooted = Rooted::<T>::register(ctx, ManagedRef::from_bits(address.as_usize() as u64));
    state::birth_rooted();
    rooted
}

/// The mutator context of the thread of `ctx`, or the error of a thread that
/// is not bound to the heap, or whose state was unbound: no pause waits for
/// such a state any more (AZ-0197), so nothing may allocate or collect
/// through it.
fn bound_mutator(ctx: &mut AzroThread) -> Result<&mut Mutator<AzroVM>, HeapError> {
    if ctx.mutator_mut().is_none() || !state::is_bound_here(ctx) {
        return Err(fail(ctx, HeapError::Unavailable { cause: None }));
    }
    Ok(ctx
        .mutator_mut()
        .expect("checked above: the thread is bound"))
}

fn address_from_bits(reference: ManagedRef) -> Address {
    // SAFETY: any integer is a valid address value; zero means no object.
    unsafe { Address::from_usize(reference.bits() as usize) }
}

fn address_of(reference: ManagedRef) -> Result<Address, HeapError> {
    let address = address_from_bits(reference);
    if address.is_zero() {
        return Err(HeapError::Runtime(
            "a null reference was given to the managed heap".to_owned(),
        ));
    }
    Ok(address)
}

fn header_at(address: Address) -> u64 {
    // SAFETY: callers hold the address of a live object, whose first word is
    // its header.
    unsafe { address.load::<u64>() }
}

/// Stores the code and the text of `error` in the thread state and returns it.
fn fail(ctx: &mut AzroThread, error: HeapError) -> HeapError {
    crate::set_error(ctx, error.code(), error.text());
    error
}

fn unknown_handle(status: Status) -> HeapError {
    HeapError::Runtime(format!("the handle names no live slot ({status:?})"))
}

#[cfg(test)]
mod growth_tests {
    use super::{COLLECTION_LIMIT, MAX_DICT_CAPACITY, grown_capacity};

    /// F6 of the review VERIFY-53: a growth doubles up to the largest
    /// capacity of a dict and stops there. Before, the growth of a dict at
    /// the limit reached 2^21 entries, a storage of about 119.5 MB.
    #[test]
    fn the_growth_of_a_dict_stops_at_the_largest_capacity() {
        assert_eq!(grown_capacity(8, 7), 16);
        assert_eq!(grown_capacity(1 << 18, (1 << 18) / 8 * 7), 1 << 19);
        assert_eq!(
            grown_capacity(1 << 19, (1 << 19) / 8 * 7),
            MAX_DICT_CAPACITY
        );
        assert_eq!(MAX_DICT_CAPACITY, 1 << 20);
        // At the largest capacity the dict does not grow: the limit of the
        // count keeps more than 48,000 slots free.
        assert_eq!(
            grown_capacity(MAX_DICT_CAPACITY, (1 << 20) / 8 * 7),
            MAX_DICT_CAPACITY
        );
        assert_eq!(
            grown_capacity(MAX_DICT_CAPACITY, COLLECTION_LIMIT - 1),
            MAX_DICT_CAPACITY
        );
    }
}
