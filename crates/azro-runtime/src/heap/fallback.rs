//! The entries of the managed heap on a target MMTk does not implement.
//!
//! The heap fails closed: every entry refuses with [`HeapError::UnsupportedTarget`]
//! and stores the error in the thread state it receives, so no caller can
//! reach a collector that does not exist. The one exception is the release of
//! the handle that names no slot: there is nothing to release, on any target.

use super::{Element, HeapError, ManagedList, ManagedString, NO_HANDLE, StringOperand};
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

fn fail(ctx: &mut AzroThread) -> HeapError {
    let error = HeapError::UnsupportedTarget;
    crate::set_error(ctx, error.code(), error.text());
    error
}
