//! The entries of the managed heap on a target MMTk does not implement.
//!
//! The heap fails closed: every entry refuses with [`HeapError::UnsupportedTarget`]
//! and stores the error in the thread state it receives, so no caller can
//! reach a collector that does not exist.

use super::{HeapError, ManagedList, ManagedString};
use crate::AzroThread;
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
pub fn new_list(
    ctx: &mut AzroThread,
    _target: Option<ManagedRef>,
) -> Result<Rooted<ManagedList>, HeapError> {
    Err(fail(ctx))
}

/// Refuses: there is no collector on this target.
pub fn load_slot(_container: ManagedRef) -> Result<Option<ManagedRef>, HeapError> {
    Err(HeapError::UnsupportedTarget)
}

/// Refuses: there is no collector on this target.
pub fn store_slot(
    ctx: &mut AzroThread,
    _container: ManagedRef,
    _target: Option<ManagedRef>,
) -> Result<(), HeapError> {
    Err(fail(ctx))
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
