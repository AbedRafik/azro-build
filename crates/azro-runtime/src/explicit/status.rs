//! The status of every service of the explicit domain (service 4 of D-05).
//!
//! A service of the explicit domain never unwinds: it returns [`Status`]. A
//! failing service first stores its code and its detail in the thread state,
//! as every service of the ABI does (`RUNTIME_ABI.md`, 6.1), then returns the
//! status: nothing unwinds through a generated frame (4.2).
//!
//! Code 13 `AZ_ERR_SIZE_LIMIT` keeps the text the ABI fixes for it,
//! `size limit exceeded: <limit>`. Version 1 of the ABI fixes no code for the
//! other failures of this domain (section 8 leaves the code of an exhausted
//! memory open), so they are code 7 `AZ_ERR_INTERNAL` with a detail written
//! here. The explicit-domain services carry no verifier state (proposal 5.2).

use std::fmt::{Arguments, Display};

use crate::{AzroThread, err};

/// The outcome of a service of the explicit domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// The service succeeded; the thread state is unchanged.
    Ok,
    /// The alignment is not a power of two, or it is below the natural
    /// alignment of the type: `E-MEM-LAYOUT` when the values are constants.
    Layout,
    /// The size, rounded up to the alignment, exceeds `isize::MAX`:
    /// `E-MEM-SIZE` when the value is a constant.
    SizeLimit,
    /// The host refused the memory.
    OutOfMemory,
    /// The handle names no live slot or resource: it was removed or released,
    /// it is stale, or it belongs to another structure or thread.
    UnknownHandle,
    /// A thread-affine handle was used from a thread other than its own.
    WrongThread,
    /// The category of the handle refuses the operation.
    Category,
    /// The foreign module is unloaded: the table is shut down.
    Shutdown,
    /// The thread of a transfer could not start, or it panicked.
    Thread,
}

impl Status {
    /// Whether the service succeeded.
    pub const fn is_ok(self) -> bool {
        matches!(self, Self::Ok)
    }

    /// The `AZ_ERR_*` code the service stores in the thread state (6.1) and
    /// returns.
    pub const fn code(self) -> i32 {
        match self {
            Self::Ok => err::OK,
            Self::SizeLimit => err::SIZE_LIMIT,
            _ => err::INTERNAL,
        }
    }

    /// The text the code fixes, before the detail of the service.
    const fn prefix(self) -> &'static str {
        match self {
            Self::Ok => "",
            Self::Layout => "internal error: invalid explicit layout: ",
            Self::SizeLimit => "size limit exceeded: ",
            Self::OutOfMemory => "internal error: explicit allocation failed: ",
            Self::UnknownHandle => "internal error: unknown explicit handle: ",
            Self::WrongThread => "internal error: thread-affine handle used from another thread: ",
            Self::Category => "internal error: operation refused for the category of the handle: ",
            Self::Shutdown => "internal error: foreign module shut down: ",
            Self::Thread => "internal error: transfer thread failed: ",
        }
    }

    /// The whole text R8 prints for a failure of this status.
    pub fn detail(self, what: impl Display) -> String {
        if self == Status::Ok {
            return String::new();
        }
        format!("{}{what}", self.prefix())
    }
}

/// Stores the code and the text of a failure in the thread state and returns
/// the status: what a failing service does before it returns (6.1).
pub(crate) fn fail(ctx: &mut AzroThread, status: Status, what: Arguments<'_>) -> Status {
    let text = status.detail(what);
    crate::set_error(ctx, status.code(), text);
    status
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::DEFAULT_MAX_CALL_DEPTH;

    #[test]
    fn a_failed_service_stores_its_code_and_text_and_returns_the_status() {
        let mut ctx = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
        assert_eq!(ctx.pending_error, err::OK);
        let status = fail(&mut ctx, Status::Layout, format_args!("alignment 3"));
        assert_eq!(status, Status::Layout);
        assert_eq!(status.code(), err::INTERNAL);
        assert_eq!(ctx.pending_error, err::INTERNAL);
        assert_eq!(
            ctx.text,
            "internal error: invalid explicit layout: alignment 3"
        );
        assert_eq!(Status::SizeLimit.code(), err::SIZE_LIMIT);
        assert_eq!(err::SIZE_LIMIT, 13);
        assert_eq!(
            Status::SizeLimit.detail(isize::MAX),
            "size limit exceeded: 9223372036854775807"
        );
    }

    #[test]
    fn every_failure_has_a_code_and_a_text() {
        assert!(Status::Ok.is_ok());
        assert_eq!(Status::Ok.code(), err::OK);
        assert!(Status::Ok.detail("x").is_empty());
        for status in [
            Status::Layout,
            Status::SizeLimit,
            Status::OutOfMemory,
            Status::UnknownHandle,
            Status::WrongThread,
            Status::Category,
            Status::Shutdown,
            Status::Thread,
        ] {
            assert!(!status.is_ok());
            assert!(status.code() != err::OK);
            assert!(!status.detail("detail").is_empty());
        }
        for status in [
            Status::Layout,
            Status::OutOfMemory,
            Status::UnknownHandle,
            Status::WrongThread,
            Status::Category,
            Status::Shutdown,
            Status::Thread,
        ] {
            assert_eq!(status.code(), err::INTERNAL);
            assert!(status.detail("d").starts_with("internal error: "));
        }
    }
}
