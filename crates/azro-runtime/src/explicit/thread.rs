//! Thread transfer and scoped sharing (service 5 of D-05).
//!
//! The two rules of the service (proposal 5.1, row 5):
//!
//! - A transfer is a move. [`transfer`] moves `value` to another thread for
//!   the duration of `run`: the thread that transfers holds nothing meanwhile,
//!   because the value was moved into the service, and the result crosses
//!   back. A value is transferable when its type is, which the compiler
//!   checks: a [`Rooted`](super::rooted::Rooted) handle names a slot of one
//!   thread's root structure and is not.
//! - A scoped share ends before the scope returns. [`share_scoped`] lends a
//!   shared borrow of `value` to another thread and joins that thread before
//!   it returns, so the borrow cannot outlive the scope.
//!
//! Neither service keeps a handle after it returns, and a failure of the
//! thread of a transfer is a [`Status`], never an unwinding.
//!
//! # The rules, as the Rust compiler states them
//!
//! A value that names a slot of the root structure of one thread is not
//! transferable, whatever the type it names: the wrapper itself is not `Send`, so
//! the compiler rejects the call to [`transfer`].
//!
//! ```compile_fail,E0277
//! use azro_runtime::AzroThread;
//! use azro_runtime::explicit::rooted::{ManagedRef, Rooted};
//! use azro_runtime::explicit::thread::transfer;
//!
//! let mut ctx = AzroThread::new(1000);
//! let rooted = Rooted::<u8>::register(&mut ctx, ManagedRef::from_bits(8));
//! // E0277 here: `Rooted<u8>` is not `Send`: its marker holds `*mut u8`.
//! let handle = transfer(&mut ctx, rooted, |rooted| rooted.handle());
//! ```
//!
//! The same value is not shareable either, although a share only borrows it: the
//! slot still belongs to the root structure of one thread.
//!
//! ```compile_fail,E0277
//! use azro_runtime::AzroThread;
//! use azro_runtime::explicit::rooted::{ManagedRef, Rooted};
//! use azro_runtime::explicit::thread::share_scoped;
//!
//! let mut ctx = AzroThread::new(1000);
//! let rooted = Rooted::<u8>::register(&mut ctx, ManagedRef::from_bits(8));
//! // E0277 here: `Rooted<u8>` is not `Sync`: its marker holds `*mut u8`.
//! let handle = share_scoped(&rooted, |rooted| rooted.handle());
//! ```
//!
//! A value that admits unsynchronized interior mutation is not shareable:
//!
//! ```compile_fail,E0277
//! use std::cell::Cell;
//!
//! use azro_runtime::explicit::thread::share_scoped;
//!
//! let cell = Cell::new(1);
//! let doubled = share_scoped(&cell, |cell| cell.get() * 2);
//! ```

use std::thread;

use crate::AzroThread;

use super::status::{Status, fail};

/// Moves `value` to a thread of the runtime, runs `run` there, and returns
/// its result: a transfer is a move.
///
/// When the thread cannot start, `value` is released, and the service returns
/// [`Status::Thread`]. When `run` panics, the panic does not cross into the
/// caller: the service returns [`Status::Thread`] as well.
pub fn transfer<T, R>(
    ctx: &mut AzroThread,
    value: T,
    run: impl FnOnce(T) -> R + Send + 'static,
) -> Result<R, Status>
where
    T: Send + 'static,
    R: Send + 'static,
{
    // `value` is moved into the closure: nothing on this thread reaches it.
    let worker = thread::Builder::new()
        .name("azro-transfer".to_owned())
        .spawn(move || run(value));
    let joined = match worker {
        Ok(handle) => handle.join(),
        Err(error) => {
            return Err(fail(
                ctx,
                Status::Thread,
                format_args!("cannot start the transfer thread: {error}"),
            ));
        }
    };
    match joined {
        Ok(result) => Ok(result),
        Err(_) => Err(fail(
            ctx,
            Status::Thread,
            format_args!("the transfer thread panicked"),
        )),
    }
}

/// Lends `value`, shared, to a thread of the runtime for `run`, and returns
/// the result after that thread ended: the share ends before this function
/// returns.
///
/// A value is shareable when its type admits no interior mutation that is
/// not synchronized, which the compiler checks.
pub fn share_scoped<T, R>(value: &T, run: impl FnOnce(&T) -> R + Send) -> R
where
    T: Sync + ?Sized,
    R: Send,
{
    thread::scope(|scope| {
        let worker = scope.spawn(|| run(value));
        match worker.join() {
            Ok(result) => result,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    })
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::Ordering;

    use super::*;
    use crate::DEFAULT_MAX_CALL_DEPTH;
    use crate::err;
    use crate::explicit::block::Block;
    use crate::explicit::probe;

    #[test]
    fn a_transfer_is_a_move_across_threads_and_the_result_comes_back() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();
        let (probe, drops) = probe::Probe::new(7, &order);
        let block = Block::new(&mut ctx, probe, 8).unwrap();

        let (block, worker) = transfer(&mut ctx, block, |mut block| {
            let worker = thread::current().id();
            block.get_mut().id = 9;
            (block, worker)
        })
        .unwrap_or_else(|status| panic!("the transfer failed with {status:?}"));
        assert_ne!(worker, thread::current().id());
        assert_eq!(block.get().id, 9);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            0,
            "the transfer released nothing"
        );

        // The owner releases the block once, after the transfer.
        let value = block.into_inner();
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        drop(value);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn a_panicking_transfer_is_a_status_and_never_an_unwinding() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let order = probe::order();
        let (probe, drops) = probe::Probe::new(1, &order);
        let status = transfer(&mut ctx, probe, |_probe| -> i32 {
            panic!("the worker failed");
        });
        assert_eq!(status.err(), Some(Status::Thread));
        assert_eq!(drops.load(Ordering::SeqCst), 1, "the value is released");
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(
            ctx.text,
            "internal error: transfer thread failed: the transfer thread panicked"
        );
    }

    #[test]
    fn a_scoped_share_ends_before_the_scope_returns() {
        let caller = thread::current().id();
        let order = probe::order();
        let (probe, drops) = probe::Probe::new(3, &order);
        let (seen, worker) = share_scoped(&probe, |probe| (probe.id, thread::current().id()));
        assert_eq!(seen, 3);
        assert_ne!(worker, caller);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            0,
            "the value is still owned here"
        );
        // The share has ended: the owner may release the value.
        drop(probe);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
}
