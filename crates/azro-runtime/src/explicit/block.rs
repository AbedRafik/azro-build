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
        assert_eq!(
            Block::<[u8]>::alloc_bytes(&mut ctx, i64::MAX as u64, 1).err(),
            Some(Status::OutOfMemory)
        );
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert!(
            ctx.text.starts_with(
                "internal error: explicit allocation failed: 9223372036854775807 bytes"
            ),
            "{}",
            ctx.text
        );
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
}
