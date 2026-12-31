//! R56, the snapshot of the keys of a dict (AZ-0165; the decision (496)).

use crate::err;
use crate::explicit::rooted::Rooted;
use crate::heap::{self, ManagedDict, ManagedList};
use crate::{AzroThread, AzroValue, dict_box, guarded, internal, kind, record, set_error};

/// R56: `azro_status_t azro_dict_keys(azro_thread_t* ctx, const azro_value_t* dict, azro_value_t* out)`.
///
/// Builds a **new** list of the keys of the dict `*dict`, on the managed heap,
/// and roots it in a new handle slot of the calling thread; on `AZ_OK` it
/// writes to `*out` the box `AZVK_LIST` of that handle. The list is a
/// snapshot: it is complete before the first iteration of a loop reads it,
/// so a key stored into the dict afterwards does not enter it. The keys come
/// in the order of the entries of the dict (the order R3 prints them); a key
/// that carries a handle (a managed string, a tuple) is stored by its
/// reference and comes back, through R25, under a new handle of the reading
/// frame. The handle of the list belongs to the frame that called, which
/// releases it through R19 on every exit (the rule of the handle). A box of
/// another kind than a dict is `AZ_ERR_TYPE` (8) with `expected dict, got
/// <type>`; a null `out`, the all-zero box and a handle that names no live
/// dict are `AZ_ERR_INTERNAL` (7). The service allocates on the managed heap
/// and may collect (M3): an exhausted heap is `AZ_ERR_OUT_OF_MEMORY` (15),
/// the error 13 over the limit of a list, and a target without a managed heap
/// the error 14; nothing stays rooted for a list that was not built (A4).
///
/// # Safety
///
/// `ctx` is a live thread state of this runtime; `dict` points to a box
/// borrowed for the call; `out` is a caller-owned 16-byte slot, written only
/// on `AZ_OK`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn azro_dict_keys(
    ctx: *mut AzroThread,
    dict: *const AzroValue,
    out: *mut AzroValue,
) -> i32 {
    guarded(ctx, "azro_dict_keys", || {
        // SAFETY: `ctx` is live and `dict` points to a box, per the contract.
        let dict = match unsafe { dict_box(ctx, dict, None, "azro_dict_keys") } {
            Ok(dict) => dict,
            Err(code) => return code,
        };
        if out.is_null() {
            return set_error(
                ctx,
                err::INTERNAL,
                internal(format_args!("azro_dict_keys received a null out pointer")),
            );
        }
        // SAFETY: `ctx` is a live thread state of this runtime.
        let thread = unsafe { &mut *ctx };
        let built = match keys_of(thread, &dict) {
            Ok(built) => built,
            Err(code) => return code,
        };
        let box_ = AzroValue {
            meta: u64::from(kind::LIST),
            payload: built.handle().bits(),
        };
        // SAFETY: `out` is the caller's 16-byte slot.
        unsafe { *out = box_ };
        err::OK
    })
}

/// The new list of the keys of the dict `dict`, rooted for the caller. The
/// count is read once; each key is read by its rank right before its store,
/// through the handle of the dict (a growth of the new list may run a pause
/// that moves the dict, M2). A key that carries a reference is rooted by
/// [`heap::box_of_element`] for its store and released right after it, as the
/// map of a list does (R38): the new list then keeps the object by its
/// reference. An error ends the build with nothing rooted (A4).
fn keys_of(
    thread: &mut AzroThread,
    dict: &Rooted<ManagedDict>,
) -> Result<Rooted<ManagedList>, i32> {
    let len = heap::dict_len(thread, dict).map_err(|error| record(thread, error))?;
    // The capacity is the count: no store grows the list, so no store can
    // run a pause between the read of a key and its store.
    let built = heap::new_list(thread, len).map_err(|error| record(thread, error))?;
    for rank in 0..len {
        let (key, _) = match heap::dict_at(thread, dict, rank) {
            Ok(entry) => entry,
            Err(error) => {
                let _ = built.remove(thread);
                return Err(record(thread, error));
            }
        };
        let rooted = key.reference.bits() != 0;
        let key_box = match heap::box_of_element(thread, key) {
            Ok(key_box) => key_box,
            Err(error) => {
                let _ = built.remove(thread);
                return Err(record(thread, error));
            }
        };
        let stored = heap::element_of_box(thread, &key_box)
            .and_then(|element| heap::list_append(thread, &built, element));
        if rooted {
            let _ = heap::release(thread, key_box.payload);
        }
        if let Err(error) = stored {
            let _ = built.remove(thread);
            return Err(record(thread, error));
        }
    }
    Ok(built)
}
