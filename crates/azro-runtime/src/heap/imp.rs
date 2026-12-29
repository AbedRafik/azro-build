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

use mmtk::util::{Address, ObjectReference};
use mmtk::vm::slot::SimpleSlot;
use mmtk::{AllocationSemantics, Mutator, memory_manager};

use super::HeapError;
use super::binding::AzroVM;
use super::object::{self, HEADER_BYTES, LIST_SLOT_OFFSET};
use super::state;
use super::{ManagedList, ManagedString};
use crate::explicit::rooted::{ManagedRef, Rooted};
use crate::explicit::status::Status;
use crate::{AzroThread, kind};

/// Creates the collector of the process with the plan LXR and a heap of
/// `heap_bytes`, and starts its GC workers. The first call creates it; a later
/// call finds it and leaves `heap_bytes` alone.
pub fn initialize(heap_bytes: usize) -> Result<(), HeapError> {
    state::initialize(heap_bytes)
}

/// Binds the thread of `ctx` as a mutator of the heap (the edge of R1). The
/// thread state must not move until [`unbind`] on the same thread: the
/// collector knows the thread by the address of its state.
pub fn bind(ctx: &mut AzroThread) -> Result<(), HeapError> {
    state::bind(ctx)
}

/// Ends the mutator of the thread of `ctx` (the edge of R2): its buffers are
/// flushed into the collector. [`shutdown`] follows.
pub fn unbind(ctx: &mut AzroThread) {
    state::unbind(ctx);
}

/// Stops the GC workers and joins them under a watchdog (the edge of R2).
/// After it every entry of the heap refuses; the thread states are freed by
/// the caller once this has returned.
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
    let address = address_of(reference)?;
    let word = header_at(address);
    if object::header_kind(word) != kind::STR {
        return Err(fail(
            ctx,
            HeapError::Runtime("a handle to a string names another kind".to_owned()),
        ));
    }
    let length = object::header_data(word) as usize;
    // SAFETY: the object is live, as the handle roots it, and its `length`
    // bytes follow its header word.
    let bytes =
        unsafe { std::slice::from_raw_parts((address + HEADER_BYTES).to_ptr::<u8>(), length) };
    Ok(read(bytes))
}

/// Allocates a list container whose one reference slot names `target`, or no
/// object, and roots it in a new handle slot of `ctx`.
pub fn new_list(
    ctx: &mut AzroThread,
    target: Option<ManagedRef>,
) -> Result<Rooted<ManagedList>, HeapError> {
    let slot = target.map_or(0, |reference| reference.bits());
    let address = alloc_object(ctx, kind::LIST, 0, object::LIST_BYTES, |address| {
        // SAFETY: the allocation covers the header word and the slot.
        unsafe { (address + LIST_SLOT_OFFSET).store(slot) };
    })?;
    Ok(root_new_object(ctx, address))
}

/// The object the reference slot of the list container `container` names, or
/// `None` when the slot is clear. The reference is valid until the next
/// collection-capable call (M2).
pub fn load_slot(container: ManagedRef) -> Result<Option<ManagedRef>, HeapError> {
    let address = address_of(container)?;
    // SAFETY: `container` names a live list container, whose slot is its
    // second word.
    let word = unsafe { (address + LIST_SLOT_OFFSET).load::<u64>() };
    Ok((word != 0).then(|| ManagedRef::from_bits(word)))
}

/// Stores `target` into the reference slot of the list container `container`,
/// through the write barrier of the collector: the barrier runs before the
/// store, as the plan LXR requires, and records the old target and the slot.
pub fn store_slot(
    ctx: &mut AzroThread,
    container: ManagedRef,
    target: Option<ManagedRef>,
) -> Result<(), HeapError> {
    let mutator = bound_mutator(ctx)?;
    let address = address_of(container)?;
    let source = AzroVM::reference_at(address);
    let slot = SimpleSlot::from_address(address + LIST_SLOT_OFFSET);
    let target_object = match target {
        Some(reference) => Some(AzroVM::reference_at(address_of(reference)?)),
        None => None,
    };
    memory_manager::object_reference_write_pre(mutator, source, slot, target_object);
    // SAFETY: the slot is the second word of a live list container.
    unsafe { (address + LIST_SLOT_OFFSET).store(target.map_or(0, ManagedRef::bits)) };
    Ok(())
}

/// Runs a collection of the whole heap and returns when it is over. The
/// calling thread must be bound as a mutator: it parks for the pause.
pub fn collect(ctx: &mut AzroThread) -> Result<bool, HeapError> {
    let mmtk = state::mmtk().map_err(|error| fail(ctx, error))?;
    let _ = bound_mutator(ctx)?;
    Ok(memory_manager::handle_user_collection_request(
        mmtk,
        state::tls_of(ctx),
        true,
    ))
}

/// Whether the object `reference` names is live: it holds a reference count,
/// or the pause in progress has marked it.
pub fn is_live(reference: ManagedRef) -> bool {
    let address = address_from_bits(reference);
    !address.is_zero()
        && ObjectReference::from_raw_address(address).is_some_and(memory_manager::is_live_object)
}

/// Allocates an object of `kind` whose kind's data is `data`, `size` bytes in
/// all, with its header written and `init` run over its payload, and hands it
/// to MMTk's post-allocation. The birth rule mark is set on return.
fn alloc_object(
    ctx: &mut AzroThread,
    kind: u8,
    data: u64,
    size: usize,
    init: impl FnOnce(Address),
) -> Result<Address, HeapError> {
    let mutator = bound_mutator(ctx)?;
    state::take_out_of_memory();
    let address = memory_manager::alloc(
        mutator,
        size,
        object::OBJECT_ALIGN,
        0,
        AllocationSemantics::Default,
    );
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
    state::birth_unrooted();
    // SAFETY: the allocation covers `size` bytes from `address`, and its
    // first word is the header.
    unsafe { address.store(object::header_word(kind, data)) };
    init(address);
    memory_manager::post_alloc(
        mutator,
        AzroVM::reference_at(address),
        size,
        AllocationSemantics::Default,
    );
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
/// is not bound to the heap.
fn bound_mutator(ctx: &mut AzroThread) -> Result<&mut Mutator<AzroVM>, HeapError> {
    if ctx.mutator_mut().is_none() {
        return Err(fail(ctx, HeapError::Unavailable));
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
