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
//! | 2-9 | the kind, an `AZVK_*` number or an internal kind of the heap |
//! | 10-63 | the kind's data: the byte length of a string, the count of a list container, the capacity of a storage object |
//!
//! The kinds of this slice:
//!
//! | Kind | Layout | Reference slots |
//! |---|---|---|
//! | `AZVK_STR` (17) | the header word, then the bytes, then zero padding to a word | none |
//! | `AZVK_LIST` (6) | the header word (the count in its data bits), then one word naming the storage object | one, at offset 8 |
//! | `AZVK_TUPLE` (8) | the layout of `AZVK_LIST`: the header word carries the count, then one word naming the storage object (AZ-0159) | one, at offset 8 |
//! | `AZVK_DICT` (7) | the header word, then one word naming the storage object | one, at offset 8 |
//! | 24, the storage of a list | the header word (the capacity in its data bits), then the arrays `meta`, `pay` and `ref` of `capacity` words each | `capacity`: `ref[0 .. capacity]`, the unused ones included (zero) |
//! | 26, the environment of a closure (AZ-0066, slice 2) | the header word (the count of captured values in its data bits), one word naming the static descriptor, then the arrays `meta`, `pay` and `ref` of `count` words each | `count`: `ref[0 .. count]` |
//! | 11, a class (AZ-0158, the decision (448)) | the header word, one word naming the static class descriptor (an immediate), one word holding the reference of the base class object or zero | one, at offset 16 |
//! | 12, an instance (AZ-0158) | the layout of the environment: the header word (the field count in its data bits), one word at offset 8 holding the reference of the class object, then one element slot (`meta`, `pay`, `ref`) per field | the class word, then `count`: `ref[0 .. count]` |
//! | 25, the storage of a dict | the header word, then the arrays `kmeta`, `kpay`, `kref`, `vmeta`, `vpay`, `vref` and `hash` of `capacity` words each, then `capacity` bytes `used`, then zero padding to a word | `2 × capacity`: `kref[0 .. capacity]` and `vref[0 .. capacity]` |
//!
//! A storage object holds an element as the triple (`meta[i]`, `pay[i]`,
//! `ref[i]`): the two words of its box, and the reference of its object when
//! its kind carries a handle. A word the collector may load as a slot holds a
//! reference or zero for its whole life: the `ref` words are slots, and
//! `meta`, `pay`, `hash` and `used` never are. A storage object is created
//! zero over its whole extent, so an unused `ref` word is zero before the
//! first store and between two stores.

use crate::kind;

/// The alignment of every managed object, and of every allocation request:
/// one word.
pub const OBJECT_ALIGN: usize = 8;
/// The size of the header word.
pub const HEADER_BYTES: usize = 8;
/// The size of a list container: the header word and its one reference slot.
pub const LIST_BYTES: usize = 16;
/// The offset of the reference slot of a list container, and of a dict
/// container: the word that names the storage object, or zero.
pub const LIST_SLOT_OFFSET: usize = 8;
/// The size of a dict container: the header word and its one reference slot.
pub const DICT_BYTES: usize = 16;
/// The offset of the reference slot of a dict container.
pub const DICT_SLOT_OFFSET: usize = 8;

/// The words of one element of a list storage: `meta`, `pay` and `ref`.
pub const LIST_ENTRY_WORDS: usize = 3;
/// The bytes of `used` per entry of a dict storage: one byte.
pub const DICT_ENTRY_USED_BYTES: usize = 1;
/// The bytes of one entry of a dict storage: seven words (the six arrays
/// and `hash`) and one byte of `used`: 57 bytes (amendment A1).
pub const DICT_ENTRY_BYTES: usize = 7 * 8 + DICT_ENTRY_USED_BYTES;
/// The byte offset of the word of an environment that names the static
/// descriptor of its lifted function (AZ-0066, slice 2).
pub const ENVIRONMENT_DESCRIPTOR_OFFSET: usize = 8;

/// The size of a class object: the header word, the word naming the static
/// class descriptor and the slot holding the base class (AZ-0158).
pub const CLASS_BYTES: usize = 24;
/// The byte offset of the word of a class object that names its static class
/// descriptor: an immediate, never a slot.
pub const CLASS_DESCRIPTOR_OFFSET: usize = 8;
/// The byte offset of the slot of a class object that holds the reference of
/// the base class object, or zero.
pub const CLASS_BASE_OFFSET: usize = 16;
/// The byte offset of the word of an instance that holds the reference of its
/// class object: a slot, where the environment holds a descriptor.
pub const INSTANCE_CLASS_OFFSET: usize = 8;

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

/// The byte size of the storage object of a list of `capacity` elements: the
/// header word and the three arrays. A capacity of zero is a header word
/// alone.
#[must_use]
pub const fn list_storage_bytes(capacity: usize) -> usize {
    HEADER_BYTES + LIST_ENTRY_WORDS * OBJECT_ALIGN * capacity
}

/// The byte size of the storage object of a dict of `capacity` entries: the
/// header word, the six arrays, the bytes `used`, and zero padding to a
/// word. A capacity of zero is a header word alone.
#[must_use]
pub const fn dict_storage_bytes(capacity: usize) -> usize {
    HEADER_BYTES + round_up_to_word(DICT_ENTRY_BYTES * capacity)
}

/// The byte size of the environment of a closure holding `count` captured
/// values: the header word (the count in its data bits), one word naming the
/// static descriptor of the lifted function, then the arrays `meta`, `pay`
/// and `ref` of `count` words each, as a list storage holds its elements.
#[must_use]
pub const fn environment_bytes(count: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN + LIST_ENTRY_WORDS * OBJECT_ALIGN * count
}

/// The byte offsets of the three words of the captured value `index` of an
/// environment of `count` values: `meta`, `pay` and `ref`.
#[must_use]
pub const fn environment_offsets(count: usize, index: usize) -> [usize; 3] {
    [
        HEADER_BYTES + OBJECT_ALIGN * (1 + index),
        HEADER_BYTES + OBJECT_ALIGN * (1 + count + index),
        HEADER_BYTES + OBJECT_ALIGN * (1 + 2 * count + index),
    ]
}

/// The byte offsets of the reference words of an environment of `count`
/// captured values: `ref[0 .. count]`, half open.
#[must_use]
pub const fn environment_reference_offsets(count: usize) -> (usize, usize) {
    (
        environment_offsets(count, 0)[2],
        environment_offsets(count, 0)[2] + OBJECT_ALIGN * count,
    )
}

/// The byte size of an instance holding `count` fields: the layout of the
/// environment, whose second word names the class object instead of a static
/// descriptor, then one element (`meta`, `pay`, `ref`) per field. A field not
/// yet assigned reads `AZVK_INVALID` in `meta`, the zero fill of the creation.
#[must_use]
pub const fn instance_bytes(count: usize) -> usize {
    environment_bytes(count)
}

/// The byte offsets of the reference words of an instance of `count` fields:
/// the class word alone, then `ref[0 .. count]`, each half open.
#[must_use]
pub const fn instance_reference_offsets(count: usize) -> [(usize, usize); 2] {
    [
        (INSTANCE_CLASS_OFFSET, INSTANCE_CLASS_OFFSET + OBJECT_ALIGN),
        environment_reference_offsets(count),
    ]
}

/// The byte offsets of the three words of the field `index` of an instance of
/// `count` fields: `meta`, `pay` and `ref`, as the elements of an environment.
#[must_use]
pub const fn instance_field_offsets(count: usize, index: usize) -> [usize; 3] {
    environment_offsets(count, index)
}

/// The byte offset of `meta[i]` in a list storage of `capacity`.
#[must_use]
pub const fn list_meta_offset(_capacity: usize, index: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN * index
}

/// The byte offset of `pay[i]` in a list storage of `capacity`.
#[must_use]
pub const fn list_payload_offset(capacity: usize, index: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN * (capacity + index)
}

/// The byte offset of the reference word `ref[i]` in a list storage of
/// `capacity`.
#[must_use]
pub const fn list_reference_offset(capacity: usize, index: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN * (2 * capacity + index)
}

/// The byte offsets of the words of entry `i` of a dict storage of
/// `capacity`, in the order of the layout: `kmeta`, `kpay`, `kref`, `vmeta`,
/// `vpay`, `vref`, `hash`, then the byte `used`.
#[must_use]
pub const fn dict_entry_offsets(capacity: usize, index: usize) -> [usize; 8] {
    [
        HEADER_BYTES + OBJECT_ALIGN * index,
        HEADER_BYTES + OBJECT_ALIGN * (capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * (2 * capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * (3 * capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * (4 * capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * (5 * capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * (6 * capacity + index),
        HEADER_BYTES + OBJECT_ALIGN * 7 * capacity + index,
    ]
}

/// The byte offset of the key reference word `kref[i]` in a dict storage of
/// `capacity`.
#[must_use]
pub const fn dict_key_reference_offset(capacity: usize, index: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN * (2 * capacity + index)
}

/// The byte offset of the value reference word `vref[i]` in a dict storage
/// of `capacity`.
#[must_use]
pub const fn dict_value_reference_offset(capacity: usize, index: usize) -> usize {
    HEADER_BYTES + OBJECT_ALIGN * (5 * capacity + index)
}

/// The byte size of the object whose header word is `word`; `None` for a kind
/// this runtime does not lay out. The size follows the header word for the
/// whole life of an object, so the collector decodes it there, for a
/// capacity of zero as well.
#[must_use]
pub const fn object_bytes(word: u64) -> Option<usize> {
    match header_kind(word) {
        kind::STR => Some(string_bytes(header_data(word) as usize)),
        kind::LIST => Some(LIST_BYTES),
        // A tuple container (AZ-0159, decision (440)) has the layout of a list
        // container: the header word carries its count, its slot its storage.
        kind::TUPLE => Some(LIST_BYTES),
        kind::DICT => Some(DICT_BYTES),
        kind::LIST_STORAGE => Some(list_storage_bytes(header_data(word) as usize)),
        kind::DICT_STORAGE => Some(dict_storage_bytes(header_data(word) as usize)),
        kind::ENVIRONMENT => Some(environment_bytes(header_data(word) as usize)),
        kind::CLASS => Some(CLASS_BYTES),
        kind::INSTANCE => Some(instance_bytes(header_data(word) as usize)),
        _ => None,
    }
}

/// The byte offsets of the reference slots of a kind with a fixed layout,
/// and only those: the slots [`super`] hands to the collector when it scans
/// an object. The storage objects, the environment of a closure and an
/// instance have a layout that follows their count; their reference words are
/// enumerated by [`list_reference_offsets`], [`dict_reference_offsets`],
/// [`environment_reference_offsets`] and [`instance_reference_offsets`].
#[must_use]
pub const fn reference_slot_offsets(kind: u8) -> &'static [usize] {
    match kind {
        kind::LIST | kind::TUPLE => &[LIST_SLOT_OFFSET],
        kind::DICT => &[DICT_SLOT_OFFSET],
        // The word of a class object that names the base class alone: the
        // one that names the static descriptor is an immediate.
        kind::CLASS => &[CLASS_BASE_OFFSET],
        _ => &[],
    }
}

/// The byte offsets of the reference words of a list storage of `capacity`:
/// `ref[0 .. capacity]`, half open.
#[must_use]
pub const fn list_reference_offsets(capacity: usize) -> (usize, usize) {
    (
        list_reference_offset(capacity, 0),
        list_reference_offset(capacity, 0) + OBJECT_ALIGN * capacity,
    )
}

/// The byte offsets of the reference words of a dict storage of `capacity`:
/// `kref[0 .. capacity]` then `vref[0 .. capacity]`, each half open.
#[must_use]
pub const fn dict_reference_offsets(capacity: usize) -> [(usize, usize); 2] {
    [
        (
            dict_key_reference_offset(capacity, 0),
            dict_key_reference_offset(capacity, 0) + OBJECT_ALIGN * capacity,
        ),
        (
            dict_value_reference_offset(capacity, 0),
            dict_value_reference_offset(capacity, 0) + OBJECT_ALIGN * capacity,
        ),
    ]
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

    /// The layout of the two containers: the header word and one reference
    /// slot at offset 8, which is the only slot the scan reports.
    #[test]
    fn a_list_container_is_a_header_word_and_one_reference_slot() {
        assert_eq!(object_bytes(header_word(kind::LIST, 0)), Some(LIST_BYTES));
        assert_eq!(LIST_BYTES, HEADER_BYTES + 8);
        assert_eq!(reference_slot_offsets(kind::LIST), &[LIST_SLOT_OFFSET]);
        assert_eq!(object_bytes(header_word(kind::DICT, 7)), Some(DICT_BYTES));
        assert_eq!(DICT_BYTES, LIST_BYTES);
        assert_eq!(reference_slot_offsets(kind::DICT), &[DICT_SLOT_OFFSET]);
        assert_eq!(reference_slot_offsets(1), &[] as &[usize]);
        assert_eq!(reference_slot_offsets(17), &[] as &[usize]);
        assert_eq!(reference_slot_offsets(24), &[] as &[usize]);
        assert_eq!(reference_slot_offsets(25), &[] as &[usize]);
        assert_eq!(object_bytes(header_word(1, 0)), None);
        // A tuple container is laid out as a list container (AZ-0159).
        assert_eq!(object_bytes(header_word(kind::TUPLE, 3)), Some(LIST_BYTES));
        assert_eq!(reference_slot_offsets(kind::TUPLE), &[LIST_SLOT_OFFSET]);
        assert_eq!(object_bytes(header_word(27, 0)), None);
        assert_eq!(round_up_to_word(usize::MAX - 8), usize::MAX - 7);
    }

    /// The layout of a class object (AZ-0158, the decision (448)): the header
    /// word, the word naming the static descriptor and the base slot, 24
    /// bytes; the base slot alone is scanned, the descriptor word is an
    /// immediate.
    #[test]
    fn a_class_object_is_a_header_word_a_descriptor_word_and_one_reference_slot() {
        assert_eq!(CLASS_BYTES, 24);
        assert_eq!(CLASS_DESCRIPTOR_OFFSET, 8);
        assert_eq!(CLASS_BASE_OFFSET, 16);
        assert_eq!(object_bytes(header_word(kind::CLASS, 0)), Some(CLASS_BYTES));
        assert_eq!(reference_slot_offsets(kind::CLASS), &[CLASS_BASE_OFFSET]);
        assert_eq!(kind::CLASS, 11);
    }

    /// The layout of an instance: that of the environment, whose second word
    /// is the class reference (a slot) instead of a descriptor; one element
    /// slot per field. The scan visits the class word and the `ref` words of
    /// the fields alone, and the size is the size of an environment of as
    /// many values, a whole number of words for every count.
    #[test]
    fn an_instance_is_laid_out_as_the_environment_over_its_class_reference() {
        assert_eq!(kind::INSTANCE, 12);
        for count in [0usize, 1, 2, 7] {
            let size = 16 + 24 * count;
            assert_eq!(instance_bytes(count), size, "count {count}");
            assert_eq!(instance_bytes(count), environment_bytes(count));
            assert_eq!(size % OBJECT_ALIGN, 0);
            assert_eq!(
                object_bytes(header_word(kind::INSTANCE, count as u64)),
                Some(size)
            );
            let [class, fields] = instance_reference_offsets(count);
            assert_eq!(class, (INSTANCE_CLASS_OFFSET, INSTANCE_CLASS_OFFSET + 8));
            assert_eq!(fields, environment_reference_offsets(count));
            // The class word precedes the fields, and the `ref` array ends at
            // the size of the object.
            assert!(class.1 <= fields.0);
            assert_eq!(fields.1, size);
            assert_eq!(reference_slot_offsets(kind::INSTANCE), &[] as &[usize]);
            if count > 0 {
                assert_eq!(
                    instance_field_offsets(count, count - 1),
                    environment_offsets(count, count - 1)
                );
                assert_eq!(instance_field_offsets(count, count - 1)[2], size - 8);
            }
        }
    }

    /// The layout of a list storage: the header word carries the capacity,
    /// then `meta`, `pay` and `ref`, a word per element each. The size is a
    /// whole number of words, for a capacity of zero too (the debug
    /// assertion of the scan asks for that size). The reference words are the
    /// last array alone, every one of them up to the capacity.
    #[test]
    fn a_list_storage_is_a_header_word_and_three_arrays_of_capacity_words() {
        for capacity in [0usize, 1, 4, 7, 512, 683, 1024] {
            let size = 8 + 24 * capacity;
            assert_eq!(list_storage_bytes(capacity), size, "capacity {capacity}");
            assert_eq!(size % OBJECT_ALIGN, 0);
            assert_eq!(
                object_bytes(header_word(kind::LIST_STORAGE, capacity as u64)),
                Some(size)
            );
            assert_eq!(list_meta_offset(capacity, 0), 8);
            assert_eq!(list_payload_offset(capacity, 0), 8 + 8 * capacity);
            assert_eq!(list_reference_offset(capacity, 0), 8 + 16 * capacity);
            // The arrays do not overlap and end at the size of the object.
            let last = |offset: usize| offset + 8 * capacity;
            assert_eq!(
                last(list_meta_offset(capacity, 0)),
                list_payload_offset(capacity, 0)
            );
            assert_eq!(
                last(list_payload_offset(capacity, 0)),
                list_reference_offset(capacity, 0)
            );
            assert_eq!(last(list_reference_offset(capacity, 0)), size);
            assert_eq!(
                list_reference_offsets(capacity),
                (8 + 16 * capacity, size),
                "capacity {capacity}"
            );
            // The words of one element.
            if capacity > 0 {
                assert_eq!(
                    list_meta_offset(capacity, capacity - 1),
                    8 + 8 * (capacity - 1)
                );
                assert_eq!(list_reference_offset(capacity, capacity - 1), size - 8);
            }
            assert_eq!(list_reference_offset(capacity, 3), 8 + 16 * capacity + 24);
        }
        // The first capacity over the limit of Immix: 1024 elements take
        // 24,584 bytes, a large object; 512 take 12,296 bytes.
        assert_eq!(list_storage_bytes(1024), 24_584);
        assert_eq!(list_storage_bytes(512), 12_296);
        assert_eq!(list_storage_bytes(683), 16_400);
        assert_eq!(list_storage_bytes(682), 16_376);
    }

    /// The layout of a dict storage (amendment A1): per entry six words
    /// (`kmeta`, `kpay`, `kref`, `vmeta`, `vpay`, `vref`), one word of `hash`
    /// and one byte of `used`, as seven arrays then the bytes; 57 bytes per
    /// entry, and zero padding to a word. The reference words are the `kref`
    /// and `vref` arrays alone.
    #[test]
    fn a_dict_storage_is_seven_arrays_and_a_byte_per_entry_padded_to_a_word() {
        assert_eq!(DICT_ENTRY_BYTES, 57);
        for capacity in [1usize, 3, 8, 64] {
            let size = 8 + round_up_to_word(57 * capacity);
            assert_eq!(dict_storage_bytes(capacity), size, "capacity {capacity}");
            assert_eq!(size % OBJECT_ALIGN, 0);
            assert_eq!(size, 8 + 57 * capacity + (8 - (57 * capacity) % 8) % 8);
            assert_eq!(
                object_bytes(header_word(kind::DICT_STORAGE, capacity as u64)),
                Some(size)
            );
            let first = dict_entry_offsets(capacity, 0);
            assert_eq!(
                first,
                [
                    8,
                    8 + 8 * capacity,
                    8 + 16 * capacity,
                    8 + 24 * capacity,
                    8 + 32 * capacity,
                    8 + 40 * capacity,
                    8 + 48 * capacity,
                    8 + 56 * capacity
                ]
            );
            let last = dict_entry_offsets(capacity, capacity.max(1) - 1);
            for (array, offset) in last.iter().enumerate().take(7) {
                assert_eq!(*offset, 8 + 8 * (array * capacity + capacity - 1));
            }
            // The byte `used` of the last entry, then the padding.
            assert_eq!(last[7], 8 + 56 * capacity + capacity - 1);
            if capacity > 0 {
                assert!(last[7] < size);
                assert!(last[7] < size);
                assert!(size - (last[7] + 1) < 8, "at most one word of padding");
            }
            assert_eq!(
                dict_reference_offsets(capacity),
                [
                    (8 + 16 * capacity, 8 + 24 * capacity),
                    (8 + 40 * capacity, 8 + 48 * capacity),
                ],
                "capacity {capacity}"
            );
            assert_eq!(
                dict_key_reference_offset(capacity, 1),
                8 + 16 * capacity + 8
            );
            assert_eq!(
                dict_value_reference_offset(capacity, 1),
                8 + 40 * capacity + 8
            );
        }
        // The padding: 57 × 8 = 456 is a whole number of words; 57 × 3 is not.
        assert_eq!(dict_storage_bytes(8), 464);
        assert_eq!(dict_storage_bytes(3), 8 + round_up_to_word(171));
        assert_eq!(dict_storage_bytes(3), 184);
        assert_eq!(dict_storage_bytes(0), 8);
    }
}
