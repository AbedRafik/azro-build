//! The services of the explicit domain: decision D-05 of D0017, the six
//! services of section 5.1 of `HYBRID_MEMORY_AND_VERIFICATION_PROPOSAL.md`.
//!
//! Explicit safe memory is a local choice of a function or a scope, checked at
//! compile time; automatic memory stays the default. This module is the
//! runtime side of the explicit domain. It is not a collector and it never
//! allocates a managed object: the managed heap stays with MMTk StickyImmix.
//!
//! | Service | Module | Rule |
//! |---|---|---|
//! | `rooted<T>` handle registration and removal | [`rooted`] | the slot is a root the collector scans (M1); a write into it is a barrier; removal is deterministic |
//! | explicit block allocation and release | [`block`] with [`layout`] | never the MMTk heap; a block is not a traced object |
//! | arena creation and teardown | [`arena`]: [`arena::Arena`] and [`arena::LocalArena`] | two arenas and one allocation (decision D0027); the teardown with a live borrow is refused, by construction |
//! | error status | [`status`] | a failed service returns a status; nothing unwinds |
//! | thread transfer and scoped sharing | [`thread`] | a transfer is a move; a scoped share ends before the scope returns |
//! | handle categories | [`handles`] | owner, retain and release, borrow scope, transfer, sharing, pinning, thread affinity, shutdown |
//!
//! What this domain has none of (proposal 5.2): a runtime borrow checker, a
//! runtime ownership registry, verification state. The borrow rules of the
//! explicit domain are enforced where the values are created, by the types of
//! the owners and by the compiler; the services report failures as a status.

pub mod arena;
pub mod block;
pub mod handles;
pub mod layout;
pub mod rooted;
pub mod status;
pub mod thread;

/// A value of the tests of the services: it records its releases.
#[cfg(test)]
pub(crate) mod probe {
    use std::sync::PoisonError;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    #[derive(Debug)]
    pub(crate) struct Probe {
        pub id: usize,
        pub drops: Arc<AtomicUsize>,
        pub order: Arc<Mutex<Vec<usize>>>,
    }

    impl Probe {
        /// A probe number `id` that records its releases in `order`; the
        /// counter of its releases is returned with it.
        pub(crate) fn new(id: usize, order: &Arc<Mutex<Vec<usize>>>) -> (Self, Arc<AtomicUsize>) {
            let drops = Arc::new(AtomicUsize::new(0));
            (
                Self {
                    id,
                    drops: Arc::clone(&drops),
                    order: Arc::clone(order),
                },
                drops,
            )
        }
    }

    impl Drop for Probe {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
            self.order
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(self.id);
        }
    }

    /// The record of the releases of the probes of one test, in their order.
    pub(crate) fn order() -> Arc<Mutex<Vec<usize>>> {
        Arc::new(Mutex::new(Vec::new()))
    }
}

#[cfg(test)]
mod tests {
    use std::sync::PoisonError;

    use super::block::{Block, Global};
    use super::probe;
    use super::rooted::{ManagedRef, Rooted};
    use super::status::Status;
    use crate::{AzroThread, DEFAULT_MAX_CALL_DEPTH, err, kind};

    /// A managed object of the tests.
    struct Node;

    /// A value of the explicit domain that holds two managed references.
    struct Pair {
        a: Rooted<Node>,
        b: Rooted<Node>,
    }

    /// What a collector sees: the references the scan of the thread hands out.
    fn scanned(ctx: &mut AzroThread) -> Vec<u64> {
        let mut seen = Vec::new();
        ctx.roots_mut()
            .scan(|reference| seen.push(reference.bits()));
        seen
    }

    #[test]
    fn rooted_handles_inside_an_explicit_block_keep_their_objects_alive() {
        // Case 12 of the proposal: `own pair = alloc Pair(a: rooted(..), b: rooted(..))`.
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let a = Rooted::register(&mut ctx, ManagedRef::from_bits(0x11));
        let b = Rooted::register(&mut ctx, ManagedRef::from_bits(0x22));
        let pair = Block::new(&mut ctx, Pair { a, b }, 64).unwrap();
        assert_eq!(ctx.roots().live_slots(), 2);
        assert_eq!(scanned(&mut ctx), [0x11, 0x22]);
        assert_eq!(pair.get().a.as_box().kind(), kind::REF);
        assert_eq!(pair.get().b.as_box().kind(), kind::REF);
        assert_ne!(pair.get().a.handle(), pair.get().b.handle());

        // `pair.b = rooted(..)`: a write into a root slot, through the barrier.
        let mut pair = pair.into_inner();
        assert_eq!(
            pair.b.store(&mut ctx, ManagedRef::from_bits(0x33)),
            Ok(ManagedRef::from_bits(0x22))
        );
        assert_eq!(scanned(&mut ctx), [0x11, 0x33]);

        // The release of the owner: each root is removed once, then the block.
        assert_eq!(pair.a.remove(&mut ctx), Status::Ok);
        assert_eq!(pair.b.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());
        assert_eq!(ctx.pending_error, err::OK);
    }

    #[test]
    fn a_block_of_the_host_allocator_is_not_a_traced_object() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let block = Block::<u64, Global>::new(&mut ctx, 5, 8).unwrap();
        assert_eq!(*block.get(), 5);
        assert_eq!(ctx.roots().live_slots(), 0);
        assert!(scanned(&mut ctx).is_empty());
        block.release();
        assert_eq!(ctx.roots().live_slots(), 0);
    }

    #[test]
    fn the_explicit_domain_is_state_appended_to_the_thread_state() {
        // M6: the three fields generated code reads keep their offsets, and
        // the root structure comes after the text of the pending error.
        assert_eq!(std::mem::offset_of!(AzroThread, pending_error), 0);
        assert_eq!(std::mem::offset_of!(AzroThread, call_depth), 8);
        assert_eq!(std::mem::offset_of!(AzroThread, max_call_depth), 16);
        assert_eq!(std::mem::offset_of!(AzroThread, text), 24);
        assert!(std::mem::offset_of!(AzroThread, roots) >= 24);

        // An ABI service and an explicit service share the thread state.
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        let rooted = Rooted::<Node>::register(&mut ctx, ManagedRef::from_bits(1));
        // SAFETY: `ctx` is live and owned by this test.
        unsafe { crate::azro_err_raise(&mut ctx, err::DIV_BY_ZERO) };
        assert_eq!(ctx.pending_error, err::DIV_BY_ZERO);
        assert_eq!(rooted.load(&mut ctx), Ok(ManagedRef::from_bits(1)));
        assert_eq!(rooted.remove(&mut ctx), Status::Ok);
        assert_eq!(ctx.pending_error, err::DIV_BY_ZERO);
        assert_eq!(
            probe::order()
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .len(),
            0
        );
    }
}
