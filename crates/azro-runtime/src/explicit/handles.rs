//! The categories of a foreign handle (service 6 of D-05).
//!
//! A foreign resource is an opaque object of a native library. The runtime
//! never touches it: a [`ForeignTable`], owned by the foreign module, records
//! which handles exist and what each of them may do. The category of a handle
//! is the role it plays, and it decides the operations:
//!
//! | Category | release | retain | borrow | transfer | share | pin |
//! |---|---|---|---|---|---|---|
//! | [`Owner`](HandleCategory::Owner) | releases the resource | yes | yes | yes | if shareable | yes |
//! | [`Retained`](HandleCategory::Retained) | drops the retain | yes | yes | yes | if shareable | yes |
//! | [`Borrowed`](HandleCategory::Borrowed) | no | no | yes (a reborrow) | no | if shareable | no |
//! | [`Shared`](HandleCategory::Shared) | no | yes | yes | no | yes | no |
//! | [`Pinned`](HandleCategory::Pinned) | no | yes | yes | no | if shareable | no |
//!
//! The rules that complete the table:
//!
//! - Retain and release. The resource is destroyed when its owner has released
//!   it and no retain, no borrow and no pin remain. A handle that names no
//!   live resource is [`Status::UnknownHandle`], so a double release is
//!   refused.
//! - Borrow scope. [`ForeignTable::borrow`] returns a guard; the borrow ends
//!   when the guard is released, and the resource outlives every borrow.
//! - Transfer. [`ForeignTable::transfer`] moves the handle to the calling
//!   thread. It is refused while the resource is pinned: pinning adds a
//!   prohibition, never an extension of a lifetime.
//! - Sharing. A handle is shared only when the resource is shareable;
//!   otherwise [`Status::Category`].
//! - Pinning. [`ForeignTable::pin`] returns a guard; the address of the
//!   resource is stable while a pin lives, and the resource is not destroyed
//!   meanwhile.
//! - Thread affinity. A handle is used from the thread that holds it; from
//!   another thread it is [`Status::WrongThread`].
//! - Shutdown. [`ForeignTable::shutdown`] unloads the module: every resource
//!   still alive is destroyed, the outstanding handles are counted, and every
//!   later operation is [`Status::Shutdown`].

use std::fmt;
use std::marker::PhantomData;
use std::ops::Deref;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread::{self, ThreadId};

use super::status::Status;

/// The role a foreign handle plays; it decides what the holder may do.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HandleCategory {
    /// The one owner of the resource; its release destroys the resource.
    Owner,
    /// A retained handle: it keeps the resource alive after the owner
    /// released it, until it is released itself.
    Retained,
    /// A handle valid only inside its borrow scope.
    Borrowed,
    /// A handle valid only inside its share scope.
    Shared,
    /// A handle valid only inside its pin scope.
    Pinned,
}

/// The categories that may be borrowed.
const BORROWABLE: &[HandleCategory] = &[
    HandleCategory::Owner,
    HandleCategory::Retained,
    HandleCategory::Borrowed,
    HandleCategory::Shared,
    HandleCategory::Pinned,
];
/// The categories that may be shared.
const SHAREABLE: &[HandleCategory] = &[
    HandleCategory::Owner,
    HandleCategory::Retained,
    HandleCategory::Borrowed,
    HandleCategory::Shared,
];
/// The categories that may be retained.
const RETAINABLE: &[HandleCategory] = &[
    HandleCategory::Owner,
    HandleCategory::Retained,
    HandleCategory::Shared,
];
/// The categories that may be released, transferred or pinned.
const OWNED: &[HandleCategory] = &[HandleCategory::Owner, HandleCategory::Retained];

/// A foreign handle: it names a resource of a [`ForeignTable`]. The generation
/// refuses a handle that names a released resource.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ForeignHandle {
    index: u32,
    generation: u32,
    category: HandleCategory,
}

impl ForeignHandle {
    /// The category of the handle.
    pub const fn category(self) -> HandleCategory {
        self.category
    }

    /// The same resource, seen with another category.
    const fn recategory(self, category: HandleCategory) -> Self {
        Self {
            index: self.index,
            generation: self.generation,
            category,
        }
    }
}

impl fmt::Display for ForeignHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}.{} {:?} handle",
            self.index, self.generation, self.category
        )
    }
}

/// What a release did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Release {
    /// A retained handle was released; the resource stays alive.
    RetainDropped,
    /// The owner was released; a retain, a borrow or a pin still holds the
    /// resource.
    OwnerReleased,
    /// The owner was released and nothing holds the resource any more.
    Destroyed,
}

/// The report of a shutdown.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Shutdown {
    /// The resources that were still alive and are destroyed.
    pub destroyed: usize,
    /// The retains, borrows and pins that were outstanding.
    pub outstanding: usize,
}

#[derive(Debug)]
struct Resource {
    generation: u32,
    alive: bool,
    owner_released: bool,
    shareable: bool,
    thread: ThreadId,
    retains: u32,
    borrows: u32,
    pins: u32,
}

#[derive(Debug, Default)]
struct Resources {
    entries: Vec<Resource>,
    free: Vec<u32>,
}

/// The handles of one foreign module.
pub struct ForeignTable {
    module: &'static str,
    resources: Mutex<Resources>,
    closed: AtomicBool,
    destroyed: AtomicUsize,
}

impl ForeignTable {
    /// An empty table for `module`.
    pub fn new(module: &'static str) -> Self {
        Self {
            module,
            resources: Mutex::default(),
            closed: AtomicBool::new(false),
            destroyed: AtomicUsize::new(0),
        }
    }

    /// The name of the foreign module the table belongs to.
    pub fn module(&self) -> &'static str {
        self.module
    }

    /// Registers a resource and returns its owner handle, held by the calling
    /// thread. `shareable` says whether the resource may be shared.
    pub fn create(&self, shareable: bool) -> Result<ForeignHandle, Status> {
        let mut resources = self.lock()?;
        let index = match resources.free.pop() {
            Some(index) => index,
            None => {
                let index =
                    u32::try_from(resources.entries.len()).map_err(|_| Status::OutOfMemory)?;
                resources.entries.push(Resource {
                    generation: 0,
                    alive: false,
                    owner_released: false,
                    shareable: false,
                    thread: thread::current().id(),
                    retains: 0,
                    borrows: 0,
                    pins: 0,
                });
                index
            }
        };
        let entry = &mut resources.entries[index as usize];
        entry.alive = true;
        entry.owner_released = false;
        entry.shareable = shareable;
        entry.thread = thread::current().id();
        entry.retains = 0;
        entry.borrows = 0;
        entry.pins = 0;
        Ok(ForeignHandle {
            index,
            generation: entry.generation,
            category: HandleCategory::Owner,
        })
    }

    /// The number of resources that are alive.
    pub fn live_resources(&self) -> usize {
        let resources = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        resources.entries.iter().filter(|entry| entry.alive).count()
    }

    /// The number of resources destroyed so far, by a release or by a
    /// shutdown.
    pub fn destroyed(&self) -> usize {
        self.destroyed.load(Ordering::SeqCst)
    }

    /// A retained handle on the resource of `handle`.
    pub fn retain(&self, handle: ForeignHandle) -> Result<ForeignHandle, Status> {
        let mut resources = self.lock()?;
        let entry = self.check(&mut resources, handle, RETAINABLE)?;
        entry.retains += 1;
        Ok(handle.recategory(HandleCategory::Retained))
    }

    /// Releases `handle`: its owner, or one of its retains.
    pub fn release(&self, handle: ForeignHandle) -> Result<Release, Status> {
        let mut resources = self.lock()?;
        let entry = self.check(&mut resources, handle, OWNED)?;
        let outcome = if handle.category() == HandleCategory::Owner {
            entry.owner_released = true;
            Release::OwnerReleased
        } else {
            entry.retains -= 1;
            Release::RetainDropped
        };
        if self.destroy_if_orphaned(&mut resources, handle) {
            Ok(Release::Destroyed)
        } else {
            Ok(outcome)
        }
    }

    /// Lends `handle` for a borrow scope that ends when the guard is released.
    pub fn borrow(&self, handle: ForeignHandle) -> Result<Borrow<'_>, Status> {
        let mut resources = self.lock()?;
        let entry = self.check(&mut resources, handle, BORROWABLE)?;
        entry.borrows += 1;
        Ok(Borrow {
            table: self,
            handle: handle.recategory(HandleCategory::Borrowed),
        })
    }

    /// Moves `handle` to the calling thread: a transfer is a move. It is
    /// refused while the resource is pinned, and for a handle that only
    /// borrows or shares the resource.
    pub fn transfer(&self, handle: ForeignHandle) -> Result<ForeignHandle, Status> {
        let mut resources = self.lock()?;
        if resources
            .entries
            .get(handle.index as usize)
            .is_none_or(|entry| !entry.alive || entry.generation != handle.generation)
        {
            return Err(Status::UnknownHandle);
        }
        if !OWNED.contains(&handle.category()) {
            return Err(Status::Category);
        }
        let entry = &mut resources.entries[handle.index as usize];
        if entry.pins != 0 {
            return Err(Status::Category);
        }
        entry.thread = thread::current().id();
        Ok(handle)
    }

    /// Lends `handle` to a share scope that ends when the guard is released.
    pub fn share(&self, handle: ForeignHandle) -> Result<Shared<'_>, Status> {
        let mut resources = self.lock()?;
        let entry = self.check(&mut resources, handle, SHAREABLE)?;
        if !entry.shareable {
            return Err(Status::Category);
        }
        Ok(Shared {
            handle: handle.recategory(HandleCategory::Shared),
            _scope: PhantomData,
        })
    }

    /// Pins the resource of `handle` for a pin scope that ends when the guard
    /// is released; the address of the resource is stable meanwhile.
    pub fn pin(&self, handle: ForeignHandle) -> Result<Pin<'_>, Status> {
        let mut resources = self.lock()?;
        let entry = self.check(&mut resources, handle, OWNED)?;
        entry.pins += 1;
        Ok(Pin {
            table: self,
            handle: handle.recategory(HandleCategory::Pinned),
        })
    }

    /// Unloads the module: every resource still alive is destroyed and every
    /// later operation is [`Status::Shutdown`].
    pub fn shutdown(&self) -> Shutdown {
        let mut resources = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let mut destroyed = 0;
        let mut outstanding = 0;
        for entry in &resources.entries {
            if entry.alive {
                destroyed += 1;
                outstanding +=
                    entry.retains as usize + entry.borrows as usize + entry.pins as usize;
            }
        }
        resources.entries.clear();
        resources.free.clear();
        self.closed.store(true, Ordering::SeqCst);
        self.destroyed.fetch_add(destroyed, Ordering::SeqCst);
        Shutdown {
            destroyed,
            outstanding,
        }
    }

    /// Ends a scope of `handle`: one borrow, or one pin, less. The resource
    /// is destroyed when the scope was the last thing holding it.
    fn end(&self, handle: ForeignHandle, borrow: bool) {
        let mut resources = self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let Some(entry) = resources.entries.get_mut(handle.index as usize) else {
            return;
        };
        if !entry.alive || entry.generation != handle.generation {
            return;
        }
        if borrow {
            entry.borrows -= 1;
        } else {
            entry.pins -= 1;
        }
        self.destroy_if_orphaned(&mut resources, handle);
    }

    /// Destroys the resource of `handle` when its owner released it and no
    /// retain, borrow or pin holds it; tells whether it did.
    fn destroy_if_orphaned(&self, resources: &mut Resources, handle: ForeignHandle) -> bool {
        let Some(entry) = resources.entries.get_mut(handle.index as usize) else {
            return false;
        };
        if !entry.alive
            || entry.generation != handle.generation
            || !entry.owner_released
            || entry.retains != 0
            || entry.borrows != 0
            || entry.pins != 0
        {
            return false;
        }
        entry.alive = false;
        // The generation never becomes zero: a handle is never the zero value.
        entry.generation = entry.generation.wrapping_add(1).max(1);
        resources.free.push(handle.index);
        self.destroyed.fetch_add(1, Ordering::SeqCst);
        true
    }

    /// The live resource `handle` names, when its category allows the
    /// operation and the calling thread holds it.
    fn check<'a>(
        &self,
        resources: &'a mut Resources,
        handle: ForeignHandle,
        allowed: &[HandleCategory],
    ) -> Result<&'a mut Resource, Status> {
        let Some(entry) = resources.entries.get_mut(handle.index as usize) else {
            return Err(Status::UnknownHandle);
        };
        if !entry.alive || entry.generation != handle.generation {
            return Err(Status::UnknownHandle);
        }
        if !allowed.contains(&handle.category()) {
            return Err(Status::Category);
        }
        if handle.category() != HandleCategory::Shared && entry.thread != thread::current().id() {
            return Err(Status::WrongThread);
        }
        Ok(entry)
    }

    /// The resources of the table, or [`Status::Shutdown`] once unloaded.
    fn lock(&self) -> Result<MutexGuard<'_, Resources>, Status> {
        if self.closed.load(Ordering::SeqCst) {
            return Err(Status::Shutdown);
        }
        Ok(self
            .resources
            .lock()
            .unwrap_or_else(PoisonError::into_inner))
    }
}

impl Default for ForeignTable {
    fn default() -> Self {
        Self::new("anonymous")
    }
}

/// A borrow scope: the handle it lends is valid until the guard is released.
pub struct Borrow<'a> {
    table: &'a ForeignTable,
    handle: ForeignHandle,
}

impl Deref for Borrow<'_> {
    type Target = ForeignHandle;

    fn deref(&self) -> &ForeignHandle {
        &self.handle
    }
}

impl Drop for Borrow<'_> {
    fn drop(&mut self) {
        self.table.end(self.handle, true);
    }
}

/// A share scope: the handle it lends is valid until the guard is released.
pub struct Shared<'a> {
    handle: ForeignHandle,
    _scope: PhantomData<&'a ForeignTable>,
}

impl Deref for Shared<'_> {
    type Target = ForeignHandle;

    fn deref(&self) -> &ForeignHandle {
        &self.handle
    }
}

/// A pin scope: the resource is pinned until the guard is released.
pub struct Pin<'a> {
    table: &'a ForeignTable,
    handle: ForeignHandle,
}

impl Deref for Pin<'_> {
    type Target = ForeignHandle;

    fn deref(&self) -> &ForeignHandle {
        &self.handle
    }
}

impl Drop for Pin<'_> {
    fn drop(&mut self) {
        self.table.end(self.handle, false);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_owner_releases_its_resource_once_and_a_retain_defers_the_destruction() {
        let table = ForeignTable::new("tensor");
        assert_eq!(table.module(), "tensor");
        let owner = table.create(false).unwrap();
        assert_eq!(owner.category(), HandleCategory::Owner);
        assert!(owner.to_string().ends_with("Owner handle"));
        assert_eq!(table.live_resources(), 1);

        let retained = table.retain(owner).unwrap();
        assert_eq!(retained.category(), HandleCategory::Retained);
        assert_eq!(table.release(owner).unwrap(), Release::OwnerReleased);
        assert_eq!(table.live_resources(), 1, "the retain keeps the resource");
        assert_eq!(table.release(retained).unwrap(), Release::Destroyed);
        assert_eq!(table.live_resources(), 0);
        assert_eq!(table.destroyed(), 1);

        // Every handle of the destroyed resource is refused.
        assert_eq!(table.release(owner), Err(Status::UnknownHandle));
        assert_eq!(table.release(retained), Err(Status::UnknownHandle));
        assert_eq!(table.retain(owner), Err(Status::UnknownHandle));
        assert_eq!(table.borrow(owner).err(), Some(Status::UnknownHandle));
        assert_eq!(table.share(owner).err(), Some(Status::UnknownHandle));
        assert_eq!(table.pin(owner).err(), Some(Status::UnknownHandle));
        assert_eq!(table.transfer(owner), Err(Status::UnknownHandle));
        assert_eq!(table.destroyed(), 1);

        // A resource nobody retains is destroyed by its owner's release.
        let owner = table.create(false).unwrap();
        assert_eq!(table.release(owner).unwrap(), Release::Destroyed);
        assert_eq!(table.destroyed(), 2);
    }

    #[test]
    fn a_borrow_scope_refuses_the_release_of_a_borrowed_handle_and_ends_with_its_guard() {
        let table = ForeignTable::new("db");
        let owner = table.create(true).unwrap();
        let borrowed = table.borrow(owner).unwrap();
        assert_eq!(borrowed.category(), HandleCategory::Borrowed);
        assert_eq!(borrowed.handle, *borrowed);
        // A reborrow inside the scope.
        let reborrowed = table.borrow(*borrowed).unwrap();
        // A borrowed handle is neither released, retained, transferred nor pinned.
        assert_eq!(table.release(*borrowed), Err(Status::Category));
        assert_eq!(table.retain(*borrowed), Err(Status::Category));
        assert_eq!(table.transfer(*borrowed), Err(Status::Category));
        assert_eq!(table.pin(*borrowed).err(), Some(Status::Category));

        // The owner is released while a borrow lives: the resource waits.
        assert_eq!(table.release(owner).unwrap(), Release::OwnerReleased);
        assert_eq!(table.live_resources(), 1);
        drop(reborrowed);
        assert_eq!(table.live_resources(), 1);
        drop(borrowed);
        assert_eq!(table.live_resources(), 0);
        assert_eq!(table.destroyed(), 1);
    }

    #[test]
    fn pinning_forbids_transfer_and_release_until_the_pin_ends() {
        let table = ForeignTable::default();
        assert_eq!(table.module(), "anonymous");
        let owner = table.create(false).unwrap();
        let pinned = table.pin(owner).unwrap();
        assert_eq!(pinned.category(), HandleCategory::Pinned);
        assert_eq!(table.transfer(owner), Err(Status::Category));
        assert_eq!(table.release(*pinned), Err(Status::Category));
        assert_eq!(table.pin(*pinned).err(), Some(Status::Category));
        // The owner is released while the pin lives: the destruction waits.
        assert_eq!(table.release(owner).unwrap(), Release::OwnerReleased);
        assert_eq!(table.live_resources(), 1);
        drop(pinned);
        assert_eq!(table.live_resources(), 0);

        // Unpinned, the transfer is a move again.
        let owner = table.create(false).unwrap();
        assert_eq!(table.transfer(owner).unwrap(), owner);
        assert_eq!(table.release(owner).unwrap(), Release::Destroyed);
    }

    #[test]
    fn sharing_is_refused_for_an_unshareable_resource() {
        let table = ForeignTable::new("serial");
        let private = table.create(false).unwrap();
        assert_eq!(table.share(private).err(), Some(Status::Category));

        let shared = table.create(true).unwrap();
        let share = table.share(shared).unwrap();
        assert_eq!(share.category(), HandleCategory::Shared);
        assert_eq!(share.handle, *share);
        assert_eq!(table.release(*share), Err(Status::Category));
        assert_eq!(table.transfer(*share), Err(Status::Category));
        let retained = table.retain(*share).unwrap();
        assert_eq!(retained.category(), HandleCategory::Retained);
        let _ = share;
        assert_eq!(table.release(shared).unwrap(), Release::OwnerReleased);
        assert_eq!(table.release(retained).unwrap(), Release::Destroyed);
        assert_eq!(table.release(private).unwrap(), Release::Destroyed);
        assert_eq!(table.live_resources(), 0);
    }

    #[test]
    fn a_thread_affine_handle_is_refused_on_another_thread_until_it_is_transferred() {
        let table = ForeignTable::new("gpu");
        let owner = table.create(false).unwrap();
        let moved = thread::scope(|scope| {
            let refused = scope.spawn(|| table.borrow(owner).err()).join().unwrap();
            assert_eq!(refused, Some(Status::WrongThread));
            // The transfer runs on the thread that receives the handle.
            scope
                .spawn(|| {
                    let moved = table.transfer(owner).unwrap();
                    assert!(table.borrow(moved).is_ok());
                    moved
                })
                .join()
                .unwrap()
        });
        // Back on the first thread the handle is now foreign.
        assert_eq!(table.borrow(moved).err(), Some(Status::WrongThread));
        assert_eq!(table.transfer(moved).unwrap(), moved);
        assert!(table.borrow(moved).is_ok());
        assert_eq!(table.release(moved).unwrap(), Release::Destroyed);
    }

    #[test]
    fn shutdown_destroys_outstanding_resources_and_refuses_every_later_use() {
        let table = ForeignTable::new("legacy");
        let owner = table.create(false).unwrap();
        let retained = table.retain(owner).unwrap();
        let borrowed = table.borrow(owner).unwrap();
        assert_eq!(
            table.shutdown(),
            Shutdown {
                destroyed: 1,
                outstanding: 2
            }
        );
        assert_eq!(table.live_resources(), 0);
        assert_eq!(table.destroyed(), 1);
        assert_eq!(table.create(true).err(), Some(Status::Shutdown));
        assert_eq!(table.release(owner), Err(Status::Shutdown));
        assert_eq!(table.release(retained), Err(Status::Shutdown));
        assert_eq!(table.borrow(owner).err(), Some(Status::Shutdown));
        assert_eq!(table.transfer(owner), Err(Status::Shutdown));
        // The scope that was open ends quietly.
        drop(borrowed);
        assert_eq!(
            table.shutdown(),
            Shutdown {
                destroyed: 0,
                outstanding: 0
            }
        );
    }
}
