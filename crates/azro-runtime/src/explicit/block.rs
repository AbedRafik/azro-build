//! Explicit block allocation and release (service 2 of D-05).
//!
//! A block is memory of the host process: it never comes from the MMTk heap
//! and it is not a traced object. The service reaches memory only through the
//! [`Allocator`] contract, so a block is released by the allocator that
//! allocated it and with the layout of its allocation: the allocator and the
//! layout are part of the type of the owner, [`Block`], which makes a mismatch
//! a type error instead of undefined behaviour (proposal 2.3).
//!
//! An owned block has exactly one owner while it is allocated. [`Block`] is
//! that owner: it is not `Copy`, and its release is deterministic, at the end
//! of its scope or by [`Block::release`], exactly once. A failed allocation is
//! a [`Status`], never a panic or an unwinding.

use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ptr::NonNull;

use crate::AzroThread;

use super::layout::BlockLayout;
use super::status::{Status, fail};

/// The contract of an allocator of the explicit domain. The allocator of a
/// block is part of the type of the block, so a block is always released by
/// the allocator that allocated it.
///
/// The trait is unsafe because a block writes its value at the pointer
/// [`Allocator::allocate`] returns and reads it back until the release: an
/// allocator that breaks the contract makes that undefined behaviour, so
/// implementing it is an `unsafe impl`, like `std::alloc::Allocator`. An
/// allocator that returns a pointer to no memory cannot be written in safe
/// code:
///
/// ```compile_fail,E0200
/// use std::ptr::NonNull;
/// use azro_runtime::explicit::block::{Allocator, BlockLayout};
/// use azro_runtime::explicit::status::Status;
///
/// struct Anywhere;
/// impl Allocator for Anywhere {
///     fn allocate(&self, _: BlockLayout) -> Result<NonNull<u8>, Status> {
///         Ok(NonNull::dangling())
///     }
///
///     unsafe fn deallocate(&self, _: NonNull<u8>, _: BlockLayout) {}
/// }
/// ```
///
/// # Safety
///
/// [`Allocator::allocate`] returns either a pointer to `layout.size()` bytes
/// that the allocator owns and nobody else uses, placed at a multiple of
/// `layout.align()`, or a [`Status`]. [`Allocator::deallocate`] releases
/// exactly the memory of one allocation that is still live, and that memory
/// is not used after the call.
pub unsafe trait Allocator {
    /// Allocates a block of `layout`; [`Status::OutOfMemory`] when the host
    /// refuses the memory. The layout is never zero-sized.
    fn allocate(&self, layout: BlockLayout) -> Result<NonNull<u8>, Status>;

    /// Releases a block this allocator allocated.
    ///
    /// # Safety
    ///
    /// `pointer` must be the pointer [`Allocator::allocate`] returned for
    /// exactly this `layout`, and it must not have been deallocated yet.
    unsafe fn deallocate(&self, pointer: NonNull<u8>, layout: BlockLayout);
}

/// The allocator of the host process: the global allocator of Rust. It is
/// native memory, not the MMTk heap.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Global;

// SAFETY: every pointer comes from `std::alloc::alloc` with the layout of the
// block, and `std::alloc::dealloc` receives that pointer with that layout once.
unsafe impl Allocator for Global {
    fn allocate(&self, layout: BlockLayout) -> Result<NonNull<u8>, Status> {
        let Some(std) = layout.std() else {
            return Err(Status::SizeLimit);
        };
        // SAFETY: `std` is a layout the Rust allocator accepts: a non-zero
        // size, because a zero-sized block never reaches the allocator, and a
        // power-of-two alignment.
        NonNull::new(unsafe { ::std::alloc::alloc(std) }).ok_or(Status::OutOfMemory)
    }

    unsafe fn deallocate(&self, pointer: NonNull<u8>, layout: BlockLayout) {
        if let Some(std) = layout.std() {
            // SAFETY: the caller guarantees that `pointer` is the pointer
            // `allocate` returned for this `layout` and that it was not
            // deallocated yet.
            unsafe { ::std::alloc::dealloc(pointer.as_ptr(), std) };
        }
    }
}

/// An owned explicit block: `alloc T(value) align A`, optionally `with` an
/// allocator.
///
/// The block holds one initialized value and is the single owner of it. The
/// value is read through [`Block::get`] and changed through [`Block::get_mut`].
/// The release runs the release of the value, if it has one, then returns the
/// memory to the allocator: at the end of the scope ([`Drop`]) or by
/// [`Block::release`], exactly once.
pub struct Block<T: ?Sized, A: Allocator = Global> {
    pointer: NonNull<T>,
    layout: BlockLayout,
    allocator: A,
    _owned: PhantomData<T>,
}

impl<T> Block<T, Global> {
    /// `alloc T(value) align A`: a block of the host allocator that holds
    /// `value`, placed at a multiple of `A`.
    pub fn new(ctx: &mut AzroThread, value: T, align: usize) -> Result<Self, Status> {
        Self::with_allocator(ctx, value, align, Global)
    }
}

impl Block<[u8], Global> {
    /// `alloc_bytes(len) align A`: `len` zeroed bytes, so the block never
    /// hands out uninitialized memory. A length above `isize::MAX` is
    /// [`Status::SizeLimit`]; a length the host refuses is
    /// [`Status::OutOfMemory`].
    pub fn alloc_bytes(ctx: &mut AzroThread, len: u64, align: usize) -> Result<Self, Status> {
        Self::alloc_bytes_with(ctx, len, align, Global)
    }
}

impl<T, A: Allocator> Block<T, A> {
    /// `alloc T(value) align A with allocator`: the allocator becomes part of
    /// the type of the block.
    pub fn with_allocator(
        ctx: &mut AzroThread,
        value: T,
        align: usize,
        allocator: A,
    ) -> Result<Self, Status> {
        let layout = match BlockLayout::of_type::<T>(align) {
            Ok(layout) => layout,
            Err(status) => {
                drop(value);
                return Err(fail(
                    ctx,
                    status,
                    format_args!(
                        "{} bytes with alignment {align} for a type aligned to {}",
                        size_of::<T>(),
                        align_of::<T>()
                    ),
                ));
            }
        };
        let raw = raw(ctx, layout, allocator)?;
        let pointer = if size_of::<T>() == 0 {
            // A value of zero bytes owns no memory; the pointer is aligned for
            // `T`, as the reference made from it must be.
            NonNull::<T>::dangling()
        } else {
            raw.pointer.cast::<T>()
        };
        // SAFETY: the pointer is aligned for `T`, valid for `size_of::<T>()`
        // bytes, and no reference to the block exists.
        unsafe { pointer.as_ptr().write(value) };
        Ok(Self {
            pointer,
            layout,
            allocator: raw.allocator,
            _owned: PhantomData,
        })
    }

    /// Moves the value out of the block and releases the memory; the value is
    /// not released here, it belongs to the caller.
    pub fn into_inner(self) -> T {
        let mut block = ManuallyDrop::new(self);
        // SAFETY: the block is live and holds an initialized value; `block`
        // is forgotten, so its drop does not run: the value moves to the
        // caller.
        let value = unsafe { block.pointer.as_ptr().read() };
        block.release_memory();
        value
    }
}

impl<A: Allocator> Block<[u8], A> {
    /// `alloc_bytes(len)` through `allocator`.
    pub fn alloc_bytes_with(
        ctx: &mut AzroThread,
        len: u64,
        align: usize,
        allocator: A,
    ) -> Result<Self, Status> {
        let layout = match BlockLayout::bytes(len, align) {
            Ok(layout) => layout,
            Err(status) => {
                return Err(fail(
                    ctx,
                    status,
                    format_args!("{len} bytes with alignment {align}"),
                ));
            }
        };
        let raw = raw(ctx, layout, allocator)?;
        let bytes = len as usize;
        // SAFETY: the pointer is valid for `bytes` writes: the allocation is
        // `layout.size()` bytes, and that size is `bytes`.
        unsafe { std::ptr::write_bytes(raw.pointer.as_ptr(), 0, bytes) };
        // SAFETY: the pointer is valid for `bytes` bytes, which is the
        // length given here.
        let pointer = unsafe {
            NonNull::new_unchecked(std::ptr::slice_from_raw_parts_mut(
                raw.pointer.as_ptr(),
                bytes,
            ))
        };
        Ok(Self {
            pointer,
            layout,
            allocator: raw.allocator,
            _owned: PhantomData,
        })
    }
}

/// The host allocator, the only one the first slice of the explicit domain
/// admits: the allocator number `0` of the ABI services R20 and R21
/// (`RUNTIME_ABI.md`, 6.3).
pub const HOST_ALLOCATOR: i32 = 0;

/// The raw allocation of the ABI service R20 (`azro_mem_block_alloc`): `size`
/// bytes placed at a multiple of `align`, through the host allocator
/// [`Global`]. The layout is built by [`BlockLayout::new`], so an alignment that
/// is not a power of two is [`Status::Layout`] and a size that overflows
/// `isize` once rounded up is [`Status::SizeLimit`]; a size of zero allocates
/// nothing and gives a dangling address, as a block of zero bytes owns no
/// memory. The failure, if any, is stored in the thread state. The memory is
/// not initialized: generated code stores the value into the block.
pub fn raw_alloc(ctx: &mut AzroThread, size: usize, align: usize) -> Result<NonNull<u8>, Status> {
    let layout = match BlockLayout::new(size, align, 1) {
        Ok(layout) => layout,
        Err(status) => {
            return Err(fail(
                ctx,
                status,
                format_args!("{size} bytes with alignment {align}"),
            ));
        }
    };
    raw(ctx, layout, Global).map(|allocated| allocated.pointer)
}

/// The raw release of the ABI service R21 (`azro_mem_block_release`): the
/// memory of one live block returns to the host allocator. It frees memory
/// only: the release of the value and of what the block holds is done by the
/// instructions that precede the call, and for an owner of pure memory there
/// is nothing to release but the memory.
///
/// # Safety
///
/// `address` must be the pointer [`raw_alloc`] returned for exactly the
/// layout of `size` and `align`, and it must not have been released yet: the
/// [`Allocator`] contract binds the deallocation to the layout of the
/// allocation. The invariant of the explicit domain that makes this hold is
/// *one layout per owner local*: every allocation into one owner local has
/// the same element type and alignment, so the layout recomputed from the
/// type at the release is the layout of the allocation; the translation
/// refuses a local that would take two layouts (AZ-0145, A5).
pub unsafe fn raw_release(address: NonNull<u8>, size: usize, align: usize) -> Result<(), Status> {
    let layout = BlockLayout::new(size, align, 1)?;
    if layout.size() == 0 {
        // A block of zero bytes owns no memory.
        return Ok(());
    }
    // SAFETY: the caller guarantees that `address` is the pointer `raw_alloc`
    // returned for exactly this layout, and that it was not released yet.
    unsafe { Global.deallocate(address, layout) };
    Ok(())
}

/// Allocates `layout` through `allocator`, or stores the failure.
fn raw<A: Allocator>(
    ctx: &mut AzroThread,
    layout: BlockLayout,
    allocator: A,
) -> Result<Raw<A>, Status> {
    if layout.size() == 0 {
        // A block of zero bytes owns no memory; its pointer is never used
        // for a byte.
        return Ok(Raw {
            pointer: NonNull::dangling(),
            allocator,
        });
    }
    match allocator.allocate(layout) {
        Ok(pointer) => Ok(Raw { pointer, allocator }),
        Err(status) => Err(fail(
            ctx,
            status,
            format_args!("{} bytes with alignment {}", layout.size(), layout.align()),
        )),
    }
}

/// The allocation before the value is written: the pointer and the allocator
/// it belongs to.
struct Raw<A> {
    pointer: NonNull<u8>,
    allocator: A,
}

impl<T: ?Sized, A: Allocator> Block<T, A> {
    /// The value the block holds.
    pub fn get(&self) -> &T {
        // SAFETY: the block is live and holds an initialized value; a shared
        // borrow of the block is the only access to it.
        unsafe { &*self.pointer.as_ptr() }
    }

    /// The value the block holds, for change.
    pub fn get_mut(&mut self) -> &mut T {
        // SAFETY: the block is live and holds an initialized value; an
        // exclusive borrow of the block is the only access to it.
        unsafe { &mut *self.pointer.as_ptr() }
    }

    /// The layout of the allocation: the release uses it.
    pub fn layout(&self) -> BlockLayout {
        self.layout
    }

    /// The address of the first byte of the block.
    pub fn address(&self) -> usize {
        self.pointer.cast::<u8>().as_ptr() as usize
    }

    /// `release(v)`: the owner releases the block. The value is released and
    /// the memory returns to its allocator, here and only here.
    pub fn release(self) {
        drop(self);
    }

    /// Returns the memory to the allocator; the value is released before.
    fn release_memory(&mut self) {
        if self.layout.size() != 0 {
            // SAFETY: the pointer is the one `self.allocator.allocate`
            // returned for `self.layout`, and it is deallocated once, here.
            unsafe {
                self.allocator
                    .deallocate(self.pointer.cast::<u8>(), self.layout)
            };
        }
    }
}

impl<T: ?Sized, A: Allocator> Drop for Block<T, A> {
    fn drop(&mut self) {
        // SAFETY: the block is live and holds an initialized value until this
        // drop, which runs once, and the pointer is aligned for `T`.
        unsafe { self.pointer.as_ptr().drop_in_place() };
        self.release_memory();
    }
}

// SAFETY: a block is owned by exactly one `Block` value and holds an owned
// `T`; moving it to another thread is sound exactly when `T` and the allocator
// can move.
unsafe impl<T: Send + ?Sized, A: Allocator + Send> Send for Block<T, A> {}

// SAFETY: a shared block gives `&T` and `&A` only.
unsafe impl<T: Sync + ?Sized, A: Allocator + Sync> Sync for Block<T, A> {}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;
    use std::sync::PoisonError;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;
    use crate::DEFAULT_MAX_CALL_DEPTH;
    use crate::err;
    use crate::explicit::probe;

    #[test]
    fn a_block_is_aligned_as_requested_and_holds_its_value() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        for align in [8, 16, 64, 4096] {
            let block = Block::new(&mut ctx, 0x0102_0304_0506_0708_u64, align)
                .unwrap_or_else(|status| panic!("alignment {align} is refused with {status:?}"));
            assert_eq!(block.address() % align, 0, "alignment {align}");
            assert_eq!(*block.get(), 0x0102_0304_0506_0708);
            assert_eq!(block.layout().align(), align);
            assert_eq!(block.layout().size(), 8);
            assert_eq!(ctx.pending_error, err::OK);
        }
        let mut block = Block::new(&mut ctx, 7_u8, 1).unwrap();
        *block.get_mut() = 9;
        assert_eq!(*block.get(), 9);
        assert_eq!(block.into_inner(), 9);

        // A block of zero bytes owns no memory and is released like any other.
        let empty = Block::new(&mut ctx, (), 64).unwrap();
        assert_eq!(empty.layout().size(), 0);
        empty.release();
    }

    /// An allocator whose memory is exhausted: it refuses every request.
    struct Exhausted;

    // SAFETY: it allocates nothing, so nothing is ever released through it.
    unsafe impl Allocator for Exhausted {
        fn allocate(&self, _: BlockLayout) -> Result<NonNull<u8>, Status> {
            Err(Status::OutOfMemory)
        }

        unsafe fn deallocate(&self, _: NonNull<u8>, _: BlockLayout) {
            unreachable!("an exhausted allocator allocated nothing to release")
        }
    }

    #[test]
    fn an_invalid_layout_or_a_refused_allocation_is_a_status() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        assert_eq!(Block::new(&mut ctx, 1_u8, 3).err(), Some(Status::Layout));
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(
            ctx.text,
            "internal error: invalid explicit layout: 1 bytes with alignment 3 for a type aligned to 1"
        );
        assert_eq!(Block::new(&mut ctx, 1_u64, 2).err(), Some(Status::Layout));
        assert_eq!(
            Block::<[u8]>::alloc_bytes(&mut ctx, u64::MAX, 1).err(),
            Some(Status::SizeLimit)
        );
        assert_eq!(ctx.pending_error, err::SIZE_LIMIT);
        assert_eq!(
            ctx.text,
            "size limit exceeded: 18446744073709551615 bytes with alignment 1"
        );
        // An exhausted memory is the code 15 of the ABI with the text of its
        // row (AZ-0145, A5). The refusal comes from an allocator that refuses
        // every request: a request the host refuses that the test then drops
        // is not one a build in release mode keeps, since the block it would
        // hold is removed with its release (the real path of R20 is exercised
        // by `r20_stores_13_for_a_size_that_overflows_and_15_for_an_exhausted_host`).
        assert_eq!(
            Block::<[u8], Exhausted>::alloc_bytes_with(&mut ctx, 8, 1, Exhausted).err(),
            Some(Status::OutOfMemory)
        );
        assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
        assert_eq!(ctx.text, "memory error: out of memory");
        // The failures registered nothing.
        assert_eq!(ctx.roots().live_slots(), 0);
        // A success leaves the pending error unchanged.
        let pending = ctx.pending_error;
        let text = ctx.text.clone();
        let block = Block::new(&mut ctx, 1_u8, 1).unwrap();
        assert_eq!(ctx.pending_error, pending);
        assert_eq!(ctx.text, text);
        drop(block);
    }

    #[test]
    fn release_is_deterministic_and_happens_exactly_once() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();

        // The end of the scope of the owner releases the block.
        let (probe, drops) = probe::Probe::new(1, &order);
        let block = Block::new(&mut ctx, probe, 8).unwrap();
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        drop(block);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(
            order.lock().unwrap_or_else(PoisonError::into_inner).len(),
            1
        );

        // `release(v)` releases the block before the end of the scope.
        let (probe, drops) = probe::Probe::new(2, &order);
        let block = Block::new(&mut ctx, probe, 8).unwrap();
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        block.release();
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(
            order.lock().unwrap_or_else(PoisonError::into_inner).len(),
            2
        );

        // A value moved out of its block is not released with the block.
        let (probe, drops) = probe::Probe::new(3, &order);
        let value = Block::new(&mut ctx, probe, 8).unwrap().into_inner();
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        drop(value);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(
            order.lock().unwrap_or_else(PoisonError::into_inner).len(),
            3
        );

        // A value whose block is refused is released on the failure path.
        let (probe, drops) = probe::Probe::new(4, &order);
        assert_eq!(Block::new(&mut ctx, probe, 3).err(), Some(Status::Layout));
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [1, 2, 3, 4]
        );
    }

    #[test]
    fn bytes_are_zeroed_and_follow_the_size_rules() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut bytes = Block::<[u8]>::alloc_bytes(&mut ctx, 1000, 64).unwrap();
        assert_eq!(bytes.get().len(), 1000);
        assert!(bytes.get().iter().all(|byte| *byte == 0));
        assert_eq!(bytes.address() % 64, 0);
        bytes.get_mut()[7] = 7;
        assert_eq!(bytes.get()[7], 7);
        bytes.release();

        let empty = Block::<[u8]>::alloc_bytes(&mut ctx, 0, 8).unwrap();
        assert!(empty.get().is_empty());
        assert_eq!(empty.layout().size(), 0);
        empty.release();

        // A value of zero bytes owns no memory and is still aligned for its type.
        #[repr(align(64))]
        struct Marker;
        let marker = Block::new(&mut ctx, Marker, 64).unwrap();
        assert_eq!(marker.get() as *const Marker as usize % 64, 0);
        assert_eq!(marker.layout().size(), 0);
        marker.release();
        assert_eq!(ctx.pending_error, err::OK);
    }

    /// An allocator that records the layouts it allocated and released.
    #[derive(Default)]
    struct Ledger {
        allocations: AtomicUsize,
        releases: AtomicUsize,
        mismatched: AtomicUsize,
        live: Mutex<Vec<BlockLayout>>,
    }

    // SAFETY: every allocation goes to `Global` with the layout it receives,
    // and every release returns that pointer to `Global` once.
    unsafe impl Allocator for &'static Ledger {
        fn allocate(&self, layout: BlockLayout) -> Result<NonNull<u8>, Status> {
            self.allocations.fetch_add(1, Ordering::SeqCst);
            let pointer = Global.allocate(layout);
            if pointer.is_ok() {
                self.live
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .push(layout);
            }
            pointer
        }

        unsafe fn deallocate(&self, pointer: NonNull<u8>, layout: BlockLayout) {
            self.releases.fetch_add(1, Ordering::SeqCst);
            let mut live = self.live.lock().unwrap_or_else(PoisonError::into_inner);
            match live.iter().position(|allocated| *allocated == layout) {
                Some(position) => {
                    live.swap_remove(position);
                }
                None => {
                    self.mismatched.fetch_add(1, Ordering::SeqCst);
                }
            }
            // SAFETY: `pointer` is the pointer `Global.allocate` returned for
            // this `layout`, and it was not deallocated yet.
            unsafe { Global.deallocate(pointer, layout) };
        }
    }

    #[test]
    fn a_block_is_released_by_its_allocator_with_the_layout_of_its_allocation() {
        let ledger: &'static Ledger = Box::leak(Box::default());
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let block = Block::with_allocator(&mut ctx, 0_u128, 64, ledger).unwrap();
        assert_eq!(ledger.allocations.load(Ordering::SeqCst), 1);
        assert_eq!(ledger.releases.load(Ordering::SeqCst), 0);
        assert_eq!(
            ledger
                .live
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [BlockLayout::of_type::<u128>(64).unwrap()]
        );
        // A block is not a traced object: nothing of it was registered as a root.
        assert_eq!(ctx.roots().live_slots(), 0);

        drop(block);
        assert_eq!(ledger.releases.load(Ordering::SeqCst), 1);
        assert_eq!(ledger.mismatched.load(Ordering::SeqCst), 0);
        assert!(
            ledger
                .live
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );

        // A refused layout never reaches the allocator and releases nothing.
        assert_eq!(
            Block::with_allocator(&mut ctx, 1_u8, 3, ledger).err(),
            Some(Status::Layout)
        );
        assert_eq!(ledger.allocations.load(Ordering::SeqCst), 1);
        assert_eq!(ledger.releases.load(Ordering::SeqCst), 1);
    }
    // ----- the ABI services R20 and R21 (AZ-0145, slice 1) -----

    /// The address an output slot holds before R20 runs: R20 writes the slot
    /// on `AZ_OK` only.
    const SENTINEL: *mut std::ffi::c_void = 0xdead as *mut std::ffi::c_void;

    #[test]
    fn r20_allocates_through_the_host_allocator_and_r21_frees() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut out = SENTINEL;
        // SAFETY: `ctx` is live and owned by this test; `out` is a live slot.
        let status =
            unsafe { crate::azro_mem_block_alloc(&mut ctx, &mut out, 8, 8, HOST_ALLOCATOR) };
        assert_eq!(status, err::OK);
        assert_eq!(ctx.pending_error, err::OK);
        let address = out as usize;
        assert_ne!(address, SENTINEL as usize);
        assert_eq!(address % 8, 0, "placed at a multiple of the alignment");
        // A block is host memory, not a managed object: nothing was registered
        // as a root, and no value was released (the probe records nothing).
        assert_eq!(ctx.roots().live_slots(), 0);
        assert_eq!(
            probe::order()
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .len(),
            0
        );
        // SAFETY: `ctx` is live; `out` holds the pointer R20 returned for the
        // layout (8, 8), released here once.
        unsafe { crate::azro_mem_block_release(&mut ctx, out, 8, 8, HOST_ALLOCATOR) };
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn r20_refuses_a_negative_size_or_alignment_and_an_allocator_other_than_the_host_one_with_14() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        for (size, align, allocator) in [(-8i64, 8i64, 0i32), (8, -8, 0), (8, 8, 1), (8, 8, -1)] {
            let mut out = SENTINEL;
            // SAFETY: `ctx` is live and owned by this test; `out` is a live slot.
            let status =
                unsafe { crate::azro_mem_block_alloc(&mut ctx, &mut out, size, align, allocator) };
            assert_eq!(
                status,
                err::UNSUPPORTED,
                "size {size}, alignment {align}, allocator {allocator}"
            );
            assert_eq!(ctx.pending_error, err::UNSUPPORTED);
            assert_eq!(ctx.text, crate::unsupported_block(size, align, allocator));
            assert_eq!(out, SENTINEL, "the slot is written only on AZ_OK");
            assert!(
                ctx.text.starts_with("unsupported explicit block: "),
                "{}",
                ctx.text
            );
        }
        // R21 frees nothing and records the same code: the next failing step
        // or the end of the program reports it (6.5).
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut out = SENTINEL;
        // SAFETY: `ctx` is live; `out` is a live slot.
        unsafe {
            crate::azro_mem_block_alloc(&mut ctx, &mut out, 8, 8, HOST_ALLOCATOR);
            crate::azro_mem_block_release(&mut ctx, out, 8, 8, 7);
        }
        assert_eq!(ctx.pending_error, err::UNSUPPORTED);
        // The block is still live: releasing it with the host allocator is
        // the one release it receives.
        // SAFETY: `out` holds the pointer R20 returned for the layout (8, 8).
        unsafe { crate::azro_mem_block_release(&mut ctx, out, 8, 8, HOST_ALLOCATOR) };
    }

    #[test]
    fn r20_stores_13_for_a_size_that_overflows_and_15_for_an_exhausted_host() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut out = SENTINEL;
        // SAFETY: `ctx` is live and owned by this test; `out` is a live slot.
        let status =
            unsafe { crate::azro_mem_block_alloc(&mut ctx, &mut out, i64::MAX, 2, HOST_ALLOCATOR) };
        assert_eq!(status, err::SIZE_LIMIT);
        assert_eq!(ctx.pending_error, err::SIZE_LIMIT);
        assert_eq!(
            ctx.text,
            "size limit exceeded: 9223372036854775807 bytes with alignment 2"
        );
        assert_eq!(out, SENTINEL);
        // SAFETY: `ctx` is live; `out` is a live slot.
        let status =
            unsafe { crate::azro_mem_block_alloc(&mut ctx, &mut out, i64::MAX, 1, HOST_ALLOCATOR) };
        assert_eq!(status, err::OUT_OF_MEMORY);
        assert_eq!(ctx.pending_error, err::OUT_OF_MEMORY);
        assert_eq!(ctx.text, "memory error: out of memory");
        assert_eq!(out, SENTINEL);
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    #[test]
    fn r20_refuses_an_alignment_that_is_not_a_power_of_two_with_7() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        for (size, align) in [(8i64, 3i64), (8, 0), (8, 12)] {
            let mut out = SENTINEL;
            // SAFETY: `ctx` is live and owned by this test; `out` is a live slot.
            let status = unsafe {
                crate::azro_mem_block_alloc(&mut ctx, &mut out, size, align, HOST_ALLOCATOR)
            };
            assert_eq!(status, err::INTERNAL, "alignment {align}");
            assert_eq!(out, SENTINEL);
            assert!(
                ctx.text
                    .starts_with("internal error: invalid explicit layout: "),
                "{}",
                ctx.text
            );
        }
        // A null output slot is a fault of the caller: code 7, nothing written.
        // SAFETY: `ctx` is live; the slot is null on purpose.
        let status = unsafe {
            crate::azro_mem_block_alloc(&mut ctx, std::ptr::null_mut(), 8, 8, HOST_ALLOCATOR)
        };
        assert_eq!(status, err::INTERNAL);
        assert!(ctx.text.contains("azro_mem_block_alloc"), "{}", ctx.text);
    }

    #[test]
    fn a_size_of_zero_allocates_nothing_and_releases_nothing() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let mut out = SENTINEL;
        // SAFETY: `ctx` is live and owned by this test; `out` is a live slot.
        let status =
            unsafe { crate::azro_mem_block_alloc(&mut ctx, &mut out, 0, 8, HOST_ALLOCATOR) };
        assert_eq!(status, err::OK);
        assert_eq!(
            out as usize, 1,
            "the dangling address of a block of zero bytes"
        );
        // SAFETY: `out` is the dangling address R20 gave for (0, 8).
        unsafe { crate::azro_mem_block_release(&mut ctx, out, 0, 8, HOST_ALLOCATOR) };
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn r21_records_7_for_a_null_address_and_refuses_a_layout_that_matches_no_allocation() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        // SAFETY: `ctx` is live; the address is null on purpose.
        unsafe {
            crate::azro_mem_block_release(&mut ctx, std::ptr::null_mut(), 8, 8, HOST_ALLOCATOR)
        };
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert!(ctx.text.contains("azro_mem_block_release"), "{}", ctx.text);
        // A layout no allocation can have (an alignment that is not a power
        // of two) frees nothing: it names no block the host allocator holds.
        let dangling = NonNull::<u8>::dangling();
        // SAFETY: the layout is refused before any memory is touched.
        let refused = unsafe { raw_release(dangling, 8, 3) };
        assert_eq!(refused, Err(Status::Layout));
        // SAFETY: the layout (0, 8) owns no memory.
        let empty = unsafe { raw_release(dangling, 0, 8) };
        assert_eq!(empty, Ok(()));
    }

    /// The invariant of one layout per owner local: the layout of the
    /// release is the layout of the allocation. The ledger allocator counts
    /// a release whose layout matches no live allocation; two allocations of
    /// different layouts into one local would make the release after their
    /// join a mismatch, which the translation refuses before any code runs.
    #[test]
    fn two_blocks_of_different_layouts_are_released_with_their_own_layouts() {
        let ledger: &'static Ledger = Box::leak(Box::default());
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let first = Block::with_allocator(&mut ctx, 0_u64, 8, ledger).unwrap();
        let second = Block::with_allocator(&mut ctx, 0_u128, 16, ledger).unwrap();
        assert_eq!(ledger.allocations.load(Ordering::SeqCst), 2);
        drop(first);
        drop(second);
        assert_eq!(ledger.releases.load(Ordering::SeqCst), 2);
        assert_eq!(ledger.mismatched.load(Ordering::SeqCst), 0);
    }
}
