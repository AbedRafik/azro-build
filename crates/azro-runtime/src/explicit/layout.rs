//! The layout of an explicit allocation: the rule of `alloc T(value) align A`
//! and of `alloc_bytes(n)` (proposal 2.3, case 8).
//!
//! `A` must be a power of two and at least the natural alignment of `T`, and
//! the size rounded up to `A` must not overflow `isize`. The first two rules
//! give `Status::Layout`, the third `Status::SizeLimit`. When the values are
//! constants the compiler reports them (`E-MEM-LAYOUT`, `E-MEM-SIZE`); at run
//! time the service returns the status.

use super::status::Status;

/// The layout of an explicit allocation: `size` bytes placed at an address
/// that is a multiple of `align`.
///
/// It is created only by [`BlockLayout::new`], which checks the rules, so a
/// layout that exists is a layout the host allocator accepts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockLayout {
    size: usize,
    align: usize,
}

impl BlockLayout {
    /// The layout of `size` bytes aligned to `align`, where `natural_align`
    /// is the natural alignment of the type stored in the block.
    pub fn new(size: usize, align: usize, natural_align: usize) -> Result<Self, Status> {
        if !align.is_power_of_two() || align < natural_align {
            return Err(Status::Layout);
        }
        match round_up(size, align) {
            Some(_) => Ok(Self { size, align }),
            None => Err(Status::SizeLimit),
        }
    }

    /// The layout of a value of type `T` aligned to `align`.
    pub fn of_type<T>(align: usize) -> Result<Self, Status> {
        Self::new(size_of::<T>(), align, align_of::<T>())
    }

    /// The layout of `len` bytes aligned to `align`: `alloc_bytes(len)`. A
    /// length above `isize::MAX` is `Status::SizeLimit`.
    pub fn bytes(len: u64, align: usize) -> Result<Self, Status> {
        if len > isize::MAX as u64 {
            return Err(Status::SizeLimit);
        }
        Self::new(len as usize, align, 1)
    }

    /// The number of bytes of the block.
    pub const fn size(self) -> usize {
        self.size
    }

    /// The alignment of the block: a power of two.
    pub const fn align(self) -> usize {
        self.align
    }

    /// The layout of the Rust allocator for the same block; `None` only for a
    /// layout that breaks a rule of [`BlockLayout::new`].
    pub(crate) fn std(self) -> Option<std::alloc::Layout> {
        std::alloc::Layout::from_size_align(self.size, self.align).ok()
    }
}

/// `size` rounded up to the next multiple of `align`, a power of two; `None`
/// when the result exceeds `isize::MAX`.
pub(crate) fn round_up(size: usize, align: usize) -> Option<usize> {
    let mask = align - 1;
    size.checked_add(mask)
        .map(|padded| padded & !mask)
        .filter(|rounded| *rounded <= isize::MAX as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alignment_is_a_power_of_two_at_least_the_natural_alignment() {
        assert_eq!(BlockLayout::new(1, 3, 1), Err(Status::Layout));
        assert_eq!(BlockLayout::new(1, 0, 1), Err(Status::Layout));
        assert_eq!(BlockLayout::new(1, 6, 1), Err(Status::Layout));
        assert_eq!(BlockLayout::new(1, 12, 1), Err(Status::Layout));
        assert_eq!(BlockLayout::new(8, 2, 8), Err(Status::Layout));
        assert_eq!(BlockLayout::of_type::<u64>(4), Err(Status::Layout));
        assert_eq!(BlockLayout::of_type::<u64>(1), Err(Status::Layout));

        assert_eq!(
            BlockLayout::new(1, 4, 1),
            Ok(BlockLayout { size: 1, align: 4 })
        );
        assert_eq!(
            BlockLayout::of_type::<u64>(8).map(BlockLayout::align),
            Ok(8)
        );
        for align in [8usize, 16, 32, 64, 4096, 1 << 20] {
            let layout = BlockLayout::of_type::<u64>(align)
                .unwrap_or_else(|status| panic!("alignment {align} is refused with {status:?}"));
            assert_eq!(layout.align(), align);
            assert_eq!(layout.size(), 8);
            assert_eq!(layout.std().map(|layout| layout.align()), Some(align));
            assert_eq!(layout.std().map(|layout| layout.size()), Some(8));
        }
    }

    #[test]
    fn a_size_that_overflows_isize_when_rounded_up_is_a_size_limit() {
        assert_eq!(
            BlockLayout::new(usize::try_from(i64::MAX).unwrap(), 2, 1),
            Err(Status::SizeLimit)
        );
        assert_eq!(BlockLayout::new(usize::MAX, 8, 1), Err(Status::SizeLimit));
        assert_eq!(BlockLayout::bytes(u64::MAX, 1), Err(Status::SizeLimit));
        assert_eq!(
            BlockLayout::bytes(u64::try_from(i64::MAX).unwrap() + 1, 1),
            Err(Status::SizeLimit)
        );
        assert_eq!(BlockLayout::bytes(0, 1).map(BlockLayout::size), Ok(0));
        assert_eq!(BlockLayout::bytes(9, 1).map(BlockLayout::size), Ok(9));
        assert_eq!(BlockLayout::new(0, 16, 1).map(BlockLayout::align), Ok(16));
    }

    #[test]
    fn round_up_rounds_to_the_alignment_and_refuses_overflow() {
        assert_eq!(round_up(0, 8), Some(0));
        assert_eq!(round_up(1, 8), Some(8));
        assert_eq!(round_up(8, 8), Some(8));
        assert_eq!(round_up(9, 8), Some(16));
        assert_eq!(
            round_up(usize::try_from(isize::MAX).unwrap(), 1),
            Some(usize::try_from(isize::MAX).unwrap())
        );
        assert_eq!(round_up(usize::try_from(isize::MAX).unwrap(), 2), None);
        assert_eq!(round_up(usize::MAX, 1), None);
    }
}
