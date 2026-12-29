//! The status of an entry of the managed heap.
//!
//! An entry of the heap never unwinds: it returns [`HeapError`], after storing
//! the code and the text of the error in the thread state, as every failing
//! service of the ABI does (6.1). An exhausted heap is the language error 15
//! `AZ_ERR_OUT_OF_MEMORY`; the other failures are the refusals of a runtime
//! that cannot serve the heap on this target or on this thread.

use crate::err;

/// The failure of an entry of the managed heap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeapError {
    /// This target has no implementation of MMTk: the heap fails closed and
    /// every entry refuses. Code 14, `AZ_ERR_UNSUPPORTED`.
    UnsupportedTarget,
    /// The heap is not initialised, is shut down, or the calling thread is not
    /// bound to it as a mutator: a runtime fault, never a condition of the
    /// program. Code 7, `AZ_ERR_INTERNAL`.
    Unavailable,
    /// The heap cannot hold the request, after every collection MMTk could
    /// run. Code 15, `AZ_ERR_OUT_OF_MEMORY`.
    OutOfMemory,
    /// The collector failed in a way the runtime cannot recover from; the
    /// string says how. Code 7, `AZ_ERR_INTERNAL`.
    Runtime(String),
}

impl HeapError {
    /// The `AZ_ERR_*` code of the error, which the entry stores in the thread
    /// state before it returns.
    #[must_use]
    pub fn code(&self) -> i32 {
        match self {
            Self::UnsupportedTarget => err::UNSUPPORTED,
            Self::Unavailable | Self::Runtime(_) => err::INTERNAL,
            Self::OutOfMemory => err::OUT_OF_MEMORY,
        }
    }

    /// The text R8 prints for the error.
    #[must_use]
    pub fn text(&self) -> String {
        match self {
            Self::UnsupportedTarget => {
                "unsupported in slice 0: the managed heap has no collector on this target"
                    .to_owned()
            }
            Self::Unavailable => {
                "internal error: the managed heap is not available on this thread".to_owned()
            }
            Self::OutOfMemory => "memory error: out of memory".to_owned(),
            Self::Runtime(detail) => format!("internal error: the managed heap failed: {detail}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_exhausted_heap_is_the_error_15_and_an_unsupported_target_the_14() {
        assert_eq!(err::OUT_OF_MEMORY, 15);
        assert_eq!(err::UNSUPPORTED, 14);
        assert_eq!(HeapError::OutOfMemory.code(), err::OUT_OF_MEMORY);
        assert_eq!(HeapError::OutOfMemory.text(), "memory error: out of memory");
        assert_eq!(HeapError::UnsupportedTarget.code(), err::UNSUPPORTED);
        assert!(
            HeapError::UnsupportedTarget
                .text()
                .starts_with("unsupported in slice 0: ")
        );
        for error in [
            HeapError::Unavailable,
            HeapError::Runtime("worker".to_owned()),
        ] {
            assert_eq!(error.code(), err::INTERNAL);
            assert!(error.text().starts_with("internal error: "));
        }
        assert_eq!(
            HeapError::Runtime("worker".to_owned()).text(),
            "internal error: the managed heap failed: worker"
        );
    }
}
