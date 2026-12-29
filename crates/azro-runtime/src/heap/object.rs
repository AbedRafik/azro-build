//! The layouts of the managed objects of the runtime.
//!
//! Every managed object starts with one header word, and a reference is the
//! address of that word (the object start). The word holds the kind and the
//! kind's data; the collector may overwrite the whole word of a dead object
//! with a forwarding pointer, so nothing else depends on it after a pause.
//!
//! | Bits | Content |
//! |---|---|
//! | 0-1 | the forwarding status, reserved for the collector: zero in every live object |
//! | 2-9 | the kind, an `AZVK_*` number |
//! | 10-63 | the kind's data: the byte length of a string, zero for a list container |
//!
//! The kinds of this slice:
//!
//! | Kind | Layout | Reference slots |
//! |---|---|---|
//!| `AZVK_STR` (17) | the header word, then the bytes, then zero padding to a word | none |
//! | `AZVK_LIST` (6) | the header word, then one word naming the element storage | one, at offset 8 |

use crate::kind;

/// The alignment of every managed object, and of every allocation request:
/// one word.
pub const OBJECT_ALIGN: usize = 8;
/// The size of the header word.
pub const HEADER_BYTES: usize = 8;
/// The size of a list container: the header word and its one reference slot.
pub const LIST_BYTES: usize = 16;
/// The offset of the reference slot of a list container.
pub const LIST_SLOT_OFFSET: usize = 8;

const KIND_SHIFT: u32 = 2;
const DATA_SHIFT: u32 = 10;
const DATA_MASK: u64 = u64::MAX >> DATA_SHIFT;
const KIND_MASK: u64 = 0xff << KIND_SHIFT;

/// The header word of an object of `kind` whose kind's data is `data`.
#[must_use]
pub const fn header_word(kind: u8, data: u64) -> u64 {
    ((kind as u64) << KIND_SHIFT) | ((data & DATA_MASK) << DATA_SHIFT)
}

/// The kind byte of a header word.
#[must_use]
pub const fn header_kind(word: u64) -> u8 {
    ((word & KIND_MASK) >> KIND_SHIFT) as u8
}

/// The kind's data of a header word.
#[must_use]
pub const fn header_data(word: u64) -> u64 {
    (word & !KIND_MASK) >> DATA_SHIFT
}

/// `len` rounded up to a multiple of the word size.
#[must_use]
pub const fn round_up_to_word(len: usize) -> usize {
    (len + OBJECT_ALIGN - 1) & !(OBJECT_ALIGN - 1)
}

/// The byte size of a managed string of `len` bytes: the header word, the
/// bytes and the padding.
#[must_use]
pub const fn string_bytes(len: usize) -> usize {
    HEADER_BYTES + round_up_to_word(len)
}

/// The byte size of the object whose header word is `word`; `None` for a kind
/// this runtime does not lay out.
#[must_use]
pub const fn object_bytes(word: u64) -> Option<usize> {
    match header_kind(word) {
        kind::STR => Some(string_bytes(header_data(word) as usize)),
        kind::LIST => Some(LIST_BYTES),
        _ => None,
    }
}

/// The byte offsets of the reference slots of a kind, and only those: the
/// slots [`super`] hands to the collector when it scans an object.
#[must_use]
pub const fn reference_slot_offsets(kind: u8) -> &'static [usize] {
    match kind {
        kind::LIST => &[LIST_SLOT_OFFSET],
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The contract of the header word: the two low bits stay clear (the
    /// collector writes the forwarding status there, and clears them on every
    /// copy it makes), and the kind and the data come back unchanged.
    #[test]
    fn the_header_word_keeps_the_low_bits_clear_and_round_trips() {
        for kind in [kind::LIST, kind::STR, 1, 200] {
            for data in [0, 1, 7, 255, 1 << 40, u64::MAX >> DATA_SHIFT] {
                let word = header_word(kind, data);
                assert_eq!(word & 0b11, 0, "kind {kind}, data {data}");
                assert_eq!(header_kind(word), kind);
                assert_eq!(header_data(word), data);
            }
        }
        // A data wider than the field is cut, never spilled into the kind.
        let word = header_word(kind::STR, u64::MAX);
        assert_eq!(header_kind(word), kind::STR);
        assert_eq!(header_data(word), u64::MAX >> DATA_SHIFT);
    }

    /// The layout of a managed string: the header word, then the bytes; the
    /// length is in the header; the size is a whole number of words, and at
    /// least one word, so an allocation request reserves exactly the object.
    #[test]
    fn a_string_is_a_header_word_then_its_bytes_aligned_to_a_word() {
        for (len, size) in [
            (0, 8),
            (1, 16),
            (7, 16),
            (8, 16),
            (9, 24),
            (4095, 4104),
            (4096, 4104),
        ] {
            assert_eq!(string_bytes(len), size);
            assert_eq!(size % OBJECT_ALIGN, 0);
            assert!(size >= HEADER_BYTES);
            assert_eq!(object_bytes(header_word(kind::STR, len as u64)), Some(size));
            assert_eq!(reference_slot_offsets(kind::STR), &[] as &[usize]);
        }
    }

    /// The layout of a list container: the header word and one reference slot
    /// at offset 8, which is the only slot the scan reports.
    #[test]
    fn a_list_container_is_a_header_word_and_one_reference_slot() {
        assert_eq!(object_bytes(header_word(kind::LIST, 0)), Some(LIST_BYTES));
        assert_eq!(LIST_BYTES, HEADER_BYTES + 8);
        assert_eq!(reference_slot_offsets(kind::LIST), &[LIST_SLOT_OFFSET]);
        assert_eq!(reference_slot_offsets(1), &[] as &[usize]);
        assert_eq!(reference_slot_offsets(17), &[] as &[usize]);
        assert_eq!(object_bytes(header_word(1, 0)), None);
        assert_eq!(round_up_to_word(usize::MAX - 8), usize::MAX - 7);
    }
}
