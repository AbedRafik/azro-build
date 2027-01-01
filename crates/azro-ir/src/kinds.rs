//! The managed kind of a box (AZ-0099, TYPES-19): which values of a function
//! are a list box, a dict box, a class box or an instance box, as the Typed
//! IR alone states it.
//!
//! A managed box is a `dynamic` value whose kind is `AZVK_LIST`, `AZVK_DICT`,
//! `AZVK_CLASS` or `AZVK_INSTANCE`. The type model has one type for every
//! box, so the kind is read from the instruction that produces the value:
//! [`produced_kind`] names the kind a `list.new`, a `dict.new`, a `class.new`
//! or an `instance.new` result carries; nothing else in a function states it
//! (a parameter, a call result, a read of a slot or of an element, the box of
//! a scalar). An annotation of the source (`dict`, `list`) is no fact of the
//! IR: the retired interpreter ignored every annotation, so a box of the
//! claimed kind is reached with a box of another kind at run time, and a
//! subscript on a box of unknown kind is lowered by the kind the box carries
//! (`TYPE_MODEL.md`, T24).
//!
//! Two callers share it: the verifier, whose rule V14 refuses a collection
//! form whose object is a box of another managed kind
//! (`verify::managed_kinds`), and the lowering, which needs no kind test for
//! a box whose kind the IR states.

use crate::{Kind, Op};

/// The managed kind of the box an instruction produces, when it states one:
/// `AZVK_LIST` for `list.new` and for the new list of `list.map` and
/// `list.filter` (AZ-0066), `AZVK_DICT` for `dict.new`, `AZVK_CLASS` for
/// `class.new`, `AZVK_INSTANCE` for `instance.new` (AZ-0158) and `AZVK_STR`
/// for `str.upper` (AZ-0171).
#[must_use]
pub fn produced_kind(op: &Op) -> Option<Kind> {
    match op {
        Op::ListNew { .. } | Op::ListMap { .. } | Op::ListFilter { .. } | Op::StrSplit { .. } => {
            Some(Kind::List)
        }
        Op::TupleNew { .. } => Some(Kind::Tuple),
        Op::DictNew { .. } => Some(Kind::Dict),
        Op::ClassNew { .. } => Some(Kind::Class),
        Op::InstanceNew { .. } => Some(Kind::Instance),
        // The text of a value (AZ-0161), the name of a kind (AZ-0165) and
        // the index, the slice and the repetition of a string (AZ-0164) and
        // its `upper` (AZ-0171) are managed string boxes; the snapshot of
        // the keys of a dict and the parts of a `split` are list boxes
        // (AZ-0165, AZ-0171).
        Op::ValueText { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::TypeName { .. } => Some(Kind::Str),
        Op::DictKeys { .. } => Some(Kind::List),
        _ => None,
    }
}

/// Whether `kind` is one of the managed kinds a collection form names.
#[must_use]
pub fn is_managed(kind: Kind) -> bool {
    matches!(kind, Kind::List | Kind::Dict | Kind::Tuple)
}

/// The name of a managed kind in a message: `list`, `dict`, `class`,
/// `instance` or `tuple`.
#[must_use]
pub fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::List => "list",
        Kind::Str => "str",
        Kind::Dict => "dict",
        Kind::Class => "class",
        Kind::Instance => "instance",
        Kind::Tuple => "tuple",
        _ => "a value of another kind",
    }
}
