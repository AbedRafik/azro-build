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

use mmtk::util::{Address, ObjectReference};
use mmtk::{AllocationSemantics, Mutator, memory_manager};

use super::HeapError;
use super::StringOperand;
use super::binding::{AzroSlot, AzroVM};
use super::object::{self, HEADER_BYTES, LIST_SLOT_OFFSET};
use super::state;
use super::{ManagedList, ManagedString, NO_HANDLE, STRING_CHAR_LIMIT};
use crate::explicit::rooted::{ManagedRef, RootHandle, RootStructure, Rooted};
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
/// collector knows the thread by the address of its state. A thread state
/// that is bound already is refused with an internal error (condition C2 of
/// the review of VERIFY-18): a second registration of one state would make
/// the next pause wait for a parking that never comes.
pub fn bind(ctx: &mut AzroThread) -> Result<(), HeapError> {
    if ctx.mutator_mut().is_some() {
        return Err(fail(
            ctx,
            HeapError::Runtime("the thread is bound to the managed heap already".to_owned()),
        ));
    }
    state::bind(ctx).map_err(|error| fail(ctx, error))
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
    let reference = string_reference(ctx.roots(), RootHandle::from_bits(handle))
        .map_err(|error| fail(ctx, error))?;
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
    let a = string_reference(ctx.roots(), RootHandle::from_bits(a))
        .map_err(|error| fail(ctx, error))?;
    let b = string_reference(ctx.roots(), RootHandle::from_bits(b))
        .map_err(|error| fail(ctx, error))?;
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
/// exactly once.
pub fn release(ctx: &mut AzroThread, handle: u64) -> Result<(), HeapError> {
    if handle == NO_HANDLE {
        return Ok(());
    }
    match ctx.roots_mut().remove(RootHandle::from_bits(handle)) {
        Status::Ok => Ok(()),
        status => Err(fail(
            ctx,
            HeapError::Runtime(format!("the handle names no live slot ({status:?})")),
        )),
    }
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
                (_, Some(_)) => Err(HeapError::SizeLimit),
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
            let reference = string_reference(ctx.roots(), RootHandle::from_bits(handle))?;
            string_bytes_at(ctx, reference)
        }
    }
}

/// The reference of the managed string the handle names, through its slot
/// (M1); the reference is valid until the next collection-capable call (M2).
fn string_reference(roots: &RootStructure, handle: RootHandle) -> Result<ManagedRef, HeapError> {
    let reference = roots.load(handle).map_err(unknown_handle)?;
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
/// collection-capable call (M2). A null reference is an internal error.
pub fn load_slot(container: ManagedRef) -> Result<Option<ManagedRef>, HeapError> {
    let address = address_of(container)?;
    // SAFETY: `container` names a live list container, whose slot is its
    // second word; the read is atomic because the store into the slot is.
    let word = unsafe { slot_pointer(address).load(std::sync::atomic::Ordering::Relaxed) };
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
    let slot = AzroSlot::from_address(address + LIST_SLOT_OFFSET);
    let target_object = match target {
        Some(reference) => Some(AzroVM::reference_at(address_of(reference)?)),
        None => None,
    };
    memory_manager::object_reference_write_pre(mutator, source, slot, target_object);
    // SAFETY: the slot is the second word of a live list container; the
    // store is atomic, as the workers of a pause read it atomically.
    unsafe {
        slot_pointer(address).store(
            target.map_or(0, ManagedRef::bits),
            std::sync::atomic::Ordering::Relaxed,
        )
    };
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

/// Asks the collector for `size` bytes with `semantics`. An allocation MMTk
/// cannot satisfy is the error 15, after every collection MMTk ran for it.
fn allocate(
    ctx: &mut AzroThread,
    size: usize,
    semantics: AllocationSemantics,
) -> Result<Address, HeapError> {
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
