//!
//! An arena is a region of host memory whose allocations are released
//! together, at the teardown. Every allocation is a borrow of the arena: the
//! reference [`Arena::alloc`] returns is tied to the arena, and the values
//! are released in reverse order of allocation, each exactly once, when the
//! arena is released.
//!
//! The rule of the arena (proposal 5.1, case 7): the teardown with a live
//! borrow is refused. The runtime applies it by construction and keeps no
//! count of borrows, because a runtime borrow checker is excluded (proposal
//! 5.2): [`Arena::teardown`] takes the arena by value, so it cannot be called
//! while a reference the arena handed out is alive, and such a reference
//! cannot outlive the arena. The lowering of Azro code enforces the same rule
//! through the ownership checker (`E-MEM-ARENA`).
//!
//! An arena never uses the MMTk heap and is not a collector: it is a bump
//! allocator over chunks of host memory.
//!
//! # The rule, as the Rust compiler states it
//!
//! A teardown while a borrow is live does not compile:
//!
//! ```compile_fail,E0505
//! use azro_runtime::AzroThread;
//! use azro_runtime::explicit::arena::Arena;
//!
//! struct Point {
//!     x: i64,
//!     y: i64,
//! }
//!
//! let mut ctx = AzroThread::new(1000);
//! let arena = Arena::new();
//! let point = arena.alloc(&mut ctx, Point { x: 1, y: 2 }).unwrap();
//! let x = &point.x;
//! arena.teardown();
//! println!("{x}");
//! ```
//!
//! A borrow of an arena does not outlive it:
//!
//! ```compile_fail,E0515
//! use azro_runtime::AzroThread;
//! use azro_runtime::explicit::arena::Arena;
//!
//! struct Point {
//!     x: i64,
//!     y: i64,
//! }
//!
//! fn borrowed(ctx: &mut AzroThread) -> &Point {
//!     let arena = Arena::new();
//!     arena.alloc(ctx, Point { x: 1, y: 2 }).unwrap()
//! }
//! ```

use std::alloc::Layout;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ptr::NonNull;

use crate::AzroThread;

use super::status::{Status, fail};

/// The number of bytes of a chunk of a new arena.
const DEFAULT_CHUNK_BYTES: usize = 8192;

/// A chunk of host memory. It is never moved or freed before the teardown.
struct Chunk {
    pointer: NonNull<u8>,
    layout: Layout,
    used: usize,
}

impl Chunk {
    /// Allocates a chunk of `bytes` bytes, rounded up to 16.
    fn new(bytes: usize) -> Result<Self, Status> {
        let layout = Layout::from_size_align(bytes.max(16), 16).map_err(|_| Status::SizeLimit)?;
        // SAFETY: the layout has a non-zero size and a power-of-two alignment.
        let pointer =
            NonNull::new(unsafe { std::alloc::alloc(layout) }).ok_or(Status::OutOfMemory)?;
        Ok(Self {
            pointer,
            layout,
            used: 0,
        })
    }

    /// The offset at which `size` bytes aligned to `align` fit after the bytes
    /// already used, or `None` when they do not fit in this chunk.
    fn fit(&self, size: usize, align: usize) -> Option<usize> {
        let address = self.pointer.as_ptr() as usize;
        let misaligned = address.wrapping_add(self.used) & (align - 1);
        let padding = (align - misaligned) & (align - 1);
        let start = self.used.checked_add(padding)?;
        let end = start.checked_add(size)?;
        (end <= self.layout.size()).then_some(start)
    }

    /// The pointer at `start`, an offset [`Chunk::fit`] accepted.
    fn at(&self, start: usize) -> NonNull<u8> {
        // SAFETY: `start` is below the size of the chunk, so the pointer is
        // inside the allocation.
        unsafe { NonNull::new_unchecked(self.pointer.as_ptr().add(start)) }
    }
}

impl Drop for Chunk {
    fn drop(&mut self) {
        // SAFETY: the memory was allocated by `std::alloc::alloc` with this
        // layout and is freed here, once.
        unsafe { std::alloc::dealloc(self.pointer.as_ptr(), self.layout) };
    }
}

/// The release of one allocation: the function that releases the value at the
/// pointer, with the type it was allocated with.
struct Allocation {
    pointer: NonNull<u8>,
    release: unsafe fn(NonNull<u8>),
}

/// # Safety
///
/// `pointer` must be a pointer [`Arena::alloc`] produced for a value of type
/// `T`, initialized and not released yet.
unsafe fn release_of<T>(pointer: NonNull<u8>) {
    // SAFETY: the caller guarantees that a value of type `T` is initialized
    // at `pointer` and is released once.
    unsafe { pointer.cast::<T>().as_ptr().drop_in_place() };
}

/// # Safety
///
/// `pointer` must be a pointer [`Arena::alloc_bytes`] produced; bytes have no
/// release.
unsafe fn release_bytes(_: NonNull<u8>) {}

struct State {
    chunks: Vec<Chunk>,
    allocations: Vec<Allocation>,
}

/// Places `size` bytes aligned to `align` in the current chunk, or in a new
/// one, and reserves them. `size` is not zero and `align` is a power of two.
fn place(
    state: &mut State,
    size: usize,
    align: usize,
    chunk_bytes: usize,
) -> Result<NonNull<u8>, Status> {
    if let Some(chunk) = state.chunks.last_mut()
        && let Some(start) = chunk.fit(size, align)
    {
        chunk.used = start + size;
        return Ok(chunk.at(start));
    }
    let wanted = chunk_bytes.max(size.checked_add(align - 1).ok_or(Status::SizeLimit)?);
    let mut chunk = Chunk::new(wanted)?;
    let start = chunk.fit(size, align).ok_or(Status::SizeLimit)?;
    chunk.used = start + size;
    let pointer = chunk.at(start);
    state.chunks.push(chunk);
    Ok(pointer)
}

/// An arena: every allocation is a borrow of it, and all of them are released
/// at its teardown.
///
/// The arena may be moved to another thread when no allocation borrows it and
/// every value it holds can move too ([`Arena::alloc`] requires it); it is not
/// shareable, because an allocation changes its state.
pub struct Arena {
    state: UnsafeCell<State>,
    chunk_bytes: usize,
    _not_sync: PhantomData<*const ()>,
}

impl Arena {
    /// An empty arena whose chunks hold [`DEFAULT_CHUNK_BYTES`] bytes.
    pub fn new() -> Self {
        Self::with_chunk_bytes(DEFAULT_CHUNK_BYTES)
    }

    /// An empty arena whose chunks hold at least `chunk_bytes` bytes.
    pub fn with_chunk_bytes(chunk_bytes: usize) -> Self {
        Self {
            state: UnsafeCell::new(State {
                chunks: Vec::new(),
                allocations: Vec::new(),
            }),
            chunk_bytes,
            _not_sync: PhantomData,
        }
    }

    /// The number of allocations the arena holds.
    pub fn allocations(&self) -> usize {
        // SAFETY: the state is read for the duration of this call only; it
        // is reached only through the methods of the arena.
        let state = unsafe { &*self.state.get() };
        state.allocations.len()
    }

    /// `a.new T(value)`: places `value` in the arena and returns a borrow of
    /// it. The borrow is tied to the arena; the value is released at the
    /// teardown. A failure is a [`Status`], and `value` is released on it.
    ///
    /// `value` must be able to move to another thread, because the arena that
    /// holds it may move too; a value that must stay on its thread is refused
    /// here, at compile time:
    ///
    /// ```compile_fail,E0277
    /// use std::rc::Rc;
    /// use azro_runtime::AzroThread;
    /// use azro_runtime::explicit::arena::Arena;
    ///
    /// let mut ctx = AzroThread::new(1000);
    /// let arena = Arena::new();
    /// let shared = arena.alloc(&mut ctx, Rc::new(1)).unwrap();
    /// ```
    // Each allocation is a distinct region the arena never hands out twice,
    // so a shared borrow of the arena lends an exclusive borrow of it.
    #[allow(clippy::mut_from_ref)]
    pub fn alloc<T: Send>(&self, ctx: &mut AzroThread, value: T) -> Result<&mut T, Status> {
        let size = size_of::<T>();
        let align = align_of::<T>();
        // SAFETY: the state is changed for the duration of this call only. It
        // is reached only through the methods of the arena and by `Drop`,
        // which needs `&mut self`, which no live borrow allows.
        let state = unsafe { &mut *self.state.get() };
        let pointer = if size == 0 {
            // A value of zero bytes takes no room; its release still runs. The
            // pointer is aligned for `T`, as the reference made from it must be.
            NonNull::<T>::dangling().cast::<u8>()
        } else {
            match place(state, size, align, self.chunk_bytes) {
                Ok(pointer) => pointer,
                Err(status) => {
                    drop(value);
                    return Err(fail(
                        ctx,
                        status,
                        format_args!("arena allocation of {size} bytes with alignment {align}"),
                    ));
                }
            }
        };
        let typed = pointer.cast::<T>();
        // SAFETY: `typed` is aligned for `T`, lies in a chunk the arena owns,
        // overlaps no place handed out before, and no reference to it exists.
        unsafe { typed.as_ptr().write(value) };
        state.allocations.push(Allocation {
            pointer,
            release: release_of::<T>,
        });
        // SAFETY: the value is initialized at `typed`, the place is unique,
        // and it lives until the teardown, which cannot run while the returned
        // reference is alive: the reference borrows the arena.
        Ok(unsafe { &mut *typed.as_ptr() })
    }

    /// Places `len` zeroed bytes in the arena and returns them as a borrow.
    /// A length above `isize::MAX` is [`Status::SizeLimit`]; a length the host
    /// refuses is [`Status::OutOfMemory`].
    #[allow(clippy::mut_from_ref)]
    pub fn alloc_bytes(&self, ctx: &mut AzroThread, len: u64) -> Result<&mut [u8], Status> {
        if len > isize::MAX as u64 {
            return Err(fail(
                ctx,
                Status::SizeLimit,
                format_args!("arena allocation of {len} bytes"),
            ));
        }
        let bytes = len as usize;
        // SAFETY: as in `alloc`.
        let state = unsafe { &mut *self.state.get() };
        let pointer = if bytes == 0 {
            NonNull::dangling()
        } else {
            match place(state, bytes, 1, self.chunk_bytes) {
                Ok(pointer) => pointer,
                Err(status) => {
                    return Err(fail(
                        ctx,
                        status,
                        format_args!("arena allocation of {bytes} bytes"),
                    ));
                }
            }
        };
        // SAFETY: the pointer is valid for `bytes` writes: the reservation is
        // `bytes` bytes.
        unsafe { std::ptr::write_bytes(pointer.as_ptr(), 0, bytes) };
        if bytes != 0 {
            state.allocations.push(Allocation {
                pointer,
                release: release_bytes,
            });
        }
        // SAFETY: the pointer is valid for `bytes` initialized bytes, the
        // place is unique, and it lives until the teardown, which cannot run
        // while the returned reference is alive.
        Ok(unsafe { std::slice::from_raw_parts_mut(pointer.as_ptr(), bytes) })
    }

    /// Tears the arena down: every allocation is released, in reverse order
    /// of allocation, and the chunks return to the host. The number of
    /// allocations released is returned.
    ///
    /// A live borrow of the arena makes this call impossible, by construction.
    pub fn teardown(self) -> usize {
        let mut arena = ManuallyDrop::new(self);
        arena.release_all()
    }

    /// Releases every allocation and every chunk; returns the number of
    /// allocations released.
    fn release_all(&mut self) -> usize {
        // SAFETY: `&mut self` is exclusive, so no allocation borrow is alive.
        let state = unsafe { &mut *self.state.get() };
        let mut released = 0;
        for allocation in state.allocations.drain(..).rev() {
            // SAFETY: each pointer was initialized by `alloc` or
            // `alloc_bytes` with the function recorded for it, and it is
            // released once, here, before its chunk is freed.
            unsafe { (allocation.release)(allocation.pointer) };
            released += 1;
        }
        state.chunks.clear();
        released
    }
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        self.release_all();
    }
}

// SAFETY: an arena owns its chunks exclusively and keeps no thread-affine
// state. Every value it holds is `Send`, by the bound of [`Arena::alloc`], so
// releasing it on another thread is sound. A move requires that no allocation
// borrows the arena, so nothing refers to the chunks from the thread it leaves.
unsafe impl Send for Arena {}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::PoisonError;
    use std::sync::atomic::Ordering;

    use super::*;
    use crate::DEFAULT_MAX_CALL_DEPTH;
    use crate::err;
    use crate::explicit::probe;

    #[derive(Debug, PartialEq, Eq)]
    struct Point {
        x: i64,
        y: i64,
    }

    #[test]
    fn values_live_until_the_teardown_and_are_released_once_in_reverse_order() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();
        let arena = Arena::with_chunk_bytes(64);
        assert_eq!(arena.allocations(), 0);

        let first = arena
            .alloc(&mut ctx, probe::Probe::new(1, &order).0)
            .unwrap();
        assert_eq!(arena.allocations(), 1);
        // Several borrows of the arena are alive together.
        let second = arena.alloc(&mut ctx, 2_u64).unwrap();
        let third = arena
            .alloc(&mut ctx, probe::Probe::new(3, &order).0)
            .unwrap();
        assert_eq!(first.id, 1);
        assert_eq!(*second, 2);
        assert_eq!(third.id, 3);
        assert!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );

        *second = 20;
        third.id = 30;
        assert_eq!(arena.allocations(), 3);
        assert!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );

        assert_eq!(arena.teardown(), 3);
        assert_eq!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [30, 1]
        );
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn the_end_of_the_scope_tears_the_arena_down_after_the_last_use() {
        // Case 7, `arena_ok`: the borrow has no use at the end of the block.
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();
        {
            let arena = Arena::new();
            let point = arena.alloc(&mut ctx, Point { x: 1, y: 2 }).unwrap();
            let reference = &point.x;
            assert_eq!(*reference, 1);
        }
        assert!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );

        let arena = Arena::new();
        let value = arena
            .alloc(&mut ctx, probe::Probe::new(7, &order).0)
            .unwrap();
        assert_eq!(value.id, 7);
        let _ = value;
        drop(arena);
        assert_eq!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [7]
        );
    }

    #[test]
    fn allocations_are_aligned_and_keep_their_values_across_chunks() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let arena = Arena::with_chunk_bytes(1);
        let mut seen = Vec::new();
        for index in 0..300_u64 {
            if index % 3 == 0 {
                let value = arena.alloc(&mut ctx, (index as u128) + 1).unwrap();
                assert_eq!(value as *const u128 as usize % 16, 0);
                seen.push(*value as u64);
            } else {
                let value = arena.alloc(&mut ctx, (index % 250) as u8 + 1).unwrap();
                seen.push(u64::from(*value));
            }
        }
        assert_eq!(arena.allocations(), 300);
        let expected: u64 = (0..300_u64)
            .map(|index| {
                if index % 3 == 0 {
                    index + 1
                } else {
                    index % 250 + 1
                }
            })
            .sum();
        assert_eq!(seen.iter().sum::<u64>(), expected);
        assert_eq!(arena.teardown(), 300);

        let arena = Arena::new();
        let bytes = arena.alloc_bytes(&mut ctx, 7000).unwrap();
        assert_eq!(bytes.len(), 7000);
        assert!(bytes.iter().all(|byte| *byte == 0));
        assert!(arena.alloc_bytes(&mut ctx, 0).unwrap().is_empty());
        assert_eq!(arena.allocations(), 1);
        assert_eq!(arena.teardown(), 1);
    }

    #[test]
    fn a_failed_arena_allocation_is_a_status_and_releases_the_value() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();
        let arena = Arena::new();
        assert_eq!(
            arena.alloc_bytes(&mut ctx, u64::MAX).err(),
            Some(Status::SizeLimit)
        );
        assert_eq!(ctx.pending_error, err::SIZE_LIMIT);
        assert_eq!(
            arena.alloc_bytes(&mut ctx, 1_u64 << 62).err(),
            Some(Status::OutOfMemory)
        );
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(arena.allocations(), 0);
        assert!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );

        // An arena whose chunk cannot be laid out refuses every allocation.
        let refusing = Arena::with_chunk_bytes(usize::MAX);
        let (probe, drops) = probe::Probe::new(9, &order);
        assert_eq!(
            refusing.alloc(&mut ctx, probe).err(),
            Some(Status::SizeLimit)
        );
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(refusing.allocations(), 0);
        assert_eq!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [9]
        );
        assert_eq!(refusing.teardown(), 0);
    }

    #[test]
    fn a_value_of_zero_bytes_is_aligned_for_its_type() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        #[repr(align(64))]
        struct Marker;
        let arena = Arena::new();
        let marker = arena.alloc(&mut ctx, Marker).unwrap();
        assert_eq!(marker as *mut Marker as usize % 64, 0);
        assert_eq!(arena.allocations(), 1);
        assert_eq!(arena.teardown(), 1);
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn an_arena_moves_to_another_thread_with_the_values_it_holds() {
        fn assert_send<T: Send>() {}
        assert_send::<Arena>();

        let order = probe::order();
        let arena = Arena::new();
        let thread_order = Arc::clone(&order);
        let released = std::thread::spawn(move || {
            let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
            let value = arena
                .alloc(&mut ctx, probe::Probe::new(5, &thread_order).0)
                .unwrap();
            value.id = 50;
            arena.teardown()
        })
        .join()
        .expect("the thread that received the arena panicked");
        assert_eq!(released, 1);
        assert_eq!(
            order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            [50]
        );
    }
}
