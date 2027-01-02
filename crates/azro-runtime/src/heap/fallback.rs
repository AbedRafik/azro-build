//! The entries of the managed heap on a target MMTk does not implement.
//!
//! The heap fails closed: every entry refuses with [`HeapError::UnsupportedTarget`]
//! and stores the error in the thread state it receives, so no caller can
//! reach a collector that does not exist. The one exception is the release of
//! the handle that names no slot: there is nothing to release, on any target.

use super::{
    Element, HeapError, ManagedClass, ManagedDict, ManagedEnvironment, ManagedInstance,
    ManagedList, ManagedString, NO_HANDLE, StringOperand,
};
use crate::AzroThread;
use crate::AzroValue;
use crate::explicit::rooted::{ManagedRef, Rooted};

/// Refuses: there is no collector on this target.
pub fn initialize(_heap_bytes: usize) -> Result<(), HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// Refuses: there is no collector on this target.
pub fn bind(ctx: &mut AzroThread) -> Result<(), HeapError> {
    Err(fail(ctx))
}

/// Nothing to end: no thread was ever bound.
pub fn unbind(_ctx: &mut AzroThread) {}

/// Nothing to stop: no worker was ever started.
pub fn shutdown() -> Result<(), HeapError> {
    Ok(())
}

/// Refuses: there is no collector on this target.
pub fn new_string(ctx: &mut AzroThread, _bytes: &[u8]) -> Result<Rooted<ManagedString>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn with_string_bytes<R>(
    ctx: &mut AzroThread,
    _string: &Rooted<ManagedString>,
    _read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn with_string_handle<R>(
    ctx: &mut AzroThread,
    _handle: u64,
    _read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn with_two_string_handles<R>(
    ctx: &mut AzroThread,
    _a: u64,
    _b: u64,
    _read: impl FnOnce(&[u8], &[u8]) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}

/// Ends the root the handle names: nothing to release for the handle that
/// names no slot; any other handle is refused, since no handle can be valid
/// where no collector exists.
pub fn release(ctx: &mut AzroThread, handle: u64) -> Result<(), HeapError> {
    if handle == NO_HANDLE {
        return Ok(());
    }
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target, hence no global root.
pub fn global_register(ctx: &mut AzroThread, _handle: u64) -> Result<u64, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target, hence no global root.
pub fn global_store(ctx: &mut AzroThread, _handle: u64, _source: u64) -> Result<(), HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target, hence no global root.
pub fn global_load(ctx: &mut AzroThread, _handle: u64) -> Result<ManagedRef, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target, hence no global root.
pub fn global_release(ctx: &mut AzroThread, _handle: u64) -> Result<(), HeapError> {
    Err(fail(ctx))
}

/// No global root exists on this target.
pub fn global_live_slots() -> usize {
    0
}

/// Refuses: there is no collector on this target.
pub fn concat(
    ctx: &mut AzroThread,
    _a: StringOperand<'_>,
    _b: StringOperand<'_>,
) -> Result<(Rooted<ManagedString>, usize), HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn new_list(ctx: &mut AzroThread, _capacity: usize) -> Result<Rooted<ManagedList>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn new_tuple(
    ctx: &mut AzroThread,
    _boxes: &[AzroValue],
) -> Result<Rooted<ManagedList>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn list_len(ctx: &mut AzroThread, _list: &Rooted<ManagedList>) -> Result<usize, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn list_get(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
    _index: usize,
) -> Result<Element, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn list_set(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
    _index: usize,
    _element: Element,
) -> Result<(), HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn list_append(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
    _element: Element,
) -> Result<Option<ManagedRef>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target, so no element is read and
/// the callback of R38 is never called.
/// The environment of a closure is not created on a target without a
/// managed heap (AZ-0066, slice 2).
pub fn new_environment(
    ctx: &mut AzroThread,
    _descriptor: u64,
    _values: &[AzroValue],
) -> Result<Rooted<ManagedEnvironment>, HeapError> {
    Err(fail(ctx))
}

/// No environment exists on this target (AZ-0066, slice 2).
pub fn environment_of_handle(
    ctx: &mut AzroThread,
    _handle: u64,
) -> Result<Rooted<ManagedEnvironment>, HeapError> {
    Err(fail(ctx))
}

/// No environment exists on this target (AZ-0066, slice 2).
pub fn environment_descriptor_of(
    ctx: &mut AzroThread,
    _reference: ManagedRef,
) -> Result<u64, HeapError> {
    Err(fail(ctx))
}

/// No environment exists on this target (AZ-0066, slice 2).
pub fn environment_descriptor(ctx: &mut AzroThread, _handle: u64) -> Result<u64, HeapError> {
    Err(fail(ctx))
}

/// No environment exists on this target (AZ-0066, slice 2).
pub fn environment_get(
    ctx: &mut AzroThread,
    _environment: &Rooted<ManagedEnvironment>,
    _index: usize,
) -> Result<Element, HeapError> {
    Err(fail(ctx))
}

pub fn list_map(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
    _filter: bool,
    _call: impl FnMut(&mut AzroThread, &AzroValue, &mut AzroValue) -> Result<(), i32>,
) -> Result<Rooted<ManagedList>, i32> {
    Err(fail(ctx).code())
}

/// Refuses: no class object exists on a target without a managed heap
/// (AZ-0158).
pub fn new_class(
    ctx: &mut AzroThread,
    _descriptor: u64,
    _base: Option<&AzroValue>,
) -> Result<Rooted<ManagedClass>, HeapError> {
    Err(fail(ctx))
}

/// No class exists on this target (AZ-0158).
pub fn class_of_handle(
    ctx: &mut AzroThread,
    _handle: u64,
) -> Result<Rooted<ManagedClass>, HeapError> {
    Err(fail(ctx))
}

/// No class exists on this target (AZ-0158).
pub fn class_descriptor(
    ctx: &mut AzroThread,
    _class: &Rooted<ManagedClass>,
) -> Result<u64, HeapError> {
    Err(fail(ctx))
}

/// No class exists on this target (AZ-0158).
pub fn class_descriptor_of(ctx: &mut AzroThread, _reference: ManagedRef) -> Result<u64, HeapError> {
    Err(fail(ctx))
}

/// No class exists on this target (AZ-0158).
pub fn class_base(
    ctx: &mut AzroThread,
    _class: &Rooted<ManagedClass>,
) -> Result<Option<ManagedRef>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: no instance exists on a target without a managed heap (AZ-0158).
pub fn new_instance(
    ctx: &mut AzroThread,
    _class: &AzroValue,
    _fields: usize,
) -> Result<Rooted<ManagedInstance>, HeapError> {
    Err(fail(ctx))
}

/// No instance exists on this target (AZ-0158).
pub fn instance_of_handle(
    ctx: &mut AzroThread,
    _handle: u64,
) -> Result<Rooted<ManagedInstance>, HeapError> {
    Err(fail(ctx))
}

/// No instance exists on this target (AZ-0158).
pub fn instance_class(
    ctx: &mut AzroThread,
    _instance: &Rooted<ManagedInstance>,
) -> Result<ManagedRef, HeapError> {
    Err(fail(ctx))
}

/// No instance exists on this target (AZ-0158).
pub fn instance_field_count(
    ctx: &mut AzroThread,
    _instance: &Rooted<ManagedInstance>,
) -> Result<usize, HeapError> {
    Err(fail(ctx))
}

/// No instance exists on this target (AZ-0158).
pub fn instance_get(
    ctx: &mut AzroThread,
    _instance: &Rooted<ManagedInstance>,
    _index: usize,
) -> Result<Element, HeapError> {
    Err(fail(ctx))
}

/// No instance exists on this target (AZ-0158).
pub fn instance_set(
    ctx: &mut AzroThread,
    _instance: &Rooted<ManagedInstance>,
    _index: usize,
    _element: Element,
) -> Result<(), HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn list_of_handle(
    ctx: &mut AzroThread,
    _handle: u64,
) -> Result<Rooted<ManagedList>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn element_of_box(ctx: &mut AzroThread, _value: &AzroValue) -> Result<Element, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn box_of_element(ctx: &mut AzroThread, _element: Element) -> Result<AzroValue, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn with_list_reference<R>(
    ctx: &mut AzroThread,
    _reference: ManagedRef,
    _read: impl FnOnce(&mut AzroThread, &Rooted<ManagedList>) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn with_string_reference<R>(
    ctx: &mut AzroThread,
    _reference: ManagedRef,
    _read: impl FnOnce(&[u8]) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn load_slot(_container: ManagedRef) -> Result<Option<ManagedRef>, HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// Refuses: there is no collector on this target.
pub fn collect(ctx: &mut AzroThread) -> Result<bool, HeapError> {
    Err(fail(ctx))
}

/// No object is live where no object can exist.
pub fn is_live(_reference: ManagedRef) -> bool {
    false
}

/// Refuses: there is no collector on this target.
pub fn new_dict(_ctx: &mut AzroThread, _capacity: usize) -> Result<Rooted<ManagedDict>, HeapError> {
    Err(fail(_ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_of_handle(
    ctx: &mut AzroThread,
    _handle: u64,
) -> Result<Rooted<ManagedDict>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_len(ctx: &mut AzroThread, _dict: &Rooted<ManagedDict>) -> Result<usize, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_get(
    ctx: &mut AzroThread,
    _dict: &Rooted<ManagedDict>,
    _key: Element,
) -> Result<Element, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_has(
    ctx: &mut AzroThread,
    _dict: &Rooted<ManagedDict>,
    _key: Element,
) -> Result<bool, HeapError> {
    Err(fail(ctx))
}

/// Refuses: a list exists on the managed heap alone.
pub fn list_has(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
    _element: Element,
) -> Result<bool, HeapError> {
    Err(fail(ctx))
}

/// Refuses: the boxes of the heap resolve through the slots of a thread
/// bound to a collector, which this target has none of. The service records
/// the code of the error.
pub fn same_object(_a: &Element, _b: &Element) -> Result<bool, HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// Refuses: a value of the heap is read through its reference, which this
/// target has none of. The service records the code of the error.
pub fn values_equal(_ctx: &AzroThread, _a: &Element, _b: &Element) -> Result<bool, HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// Refuses: there is no collector on this target.
pub fn dict_set(
    ctx: &mut AzroThread,
    _dict: &Rooted<ManagedDict>,
    _key: Element,
    _value: Element,
) -> Result<Option<ManagedRef>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target. The thread state is borrowed
/// for reading only (the hash allocates nothing and records nothing), so the
/// error is returned to the service, which records it.
pub fn hash_of_key(_ctx: &AzroThread, _key: &Element) -> Result<u64, HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// The text of a key a dict of no heap cannot hold: the refusal of the target.
pub fn key_text(_ctx: &AzroThread, _key: &Element) -> String {
    HeapError::UnsupportedTarget.text()
}

/// Refuses: there is no collector on this target.
pub fn with_dict_reference<R>(
    ctx: &mut AzroThread,
    _reference: ManagedRef,
    _read: impl FnOnce(&mut AzroThread, &Rooted<ManagedDict>) -> R,
) -> Result<R, HeapError> {
    Err(fail(ctx))
}
/// Refuses: there is no collector on this target.
pub fn list_reference(
    ctx: &mut AzroThread,
    _list: &Rooted<ManagedList>,
) -> Result<ManagedRef, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_reference(
    ctx: &mut AzroThread,
    _dict: &Rooted<ManagedDict>,
) -> Result<ManagedRef, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn dict_at(
    ctx: &mut AzroThread,
    _dict: &Rooted<ManagedDict>,
    _rank: usize,
) -> Result<(Element, Element), HeapError> {
    Err(fail(ctx))
}

fn fail(ctx: &mut AzroThread) -> HeapError {
    let error = HeapError::UnsupportedTarget;
    crate::set_error(ctx, error.code(), error.text());
    error
}

/// The number of collections of a target without a managed heap: none.
pub fn collection_count() -> u64 {
    0
}

/// Whether the report of the collections was asked: never answered here.
pub fn report_collections() -> bool {
    false
}
