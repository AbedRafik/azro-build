//! The status of an entry of the managed heap.
//!
//! An entry of the heap never unwinds: it returns [`HeapError`], after storing
//! the code and the text of the error in the thread state, as every failing
//! service of the ABI does (6.1). An exhausted heap is the language error 15
//! `AZ_ERR_OUT_OF_MEMORY`; a string or a list over the limit of the language
//! is the error 13 `AZ_ERR_SIZE_LIMIT`; the other failures are the refusals of a
//! runtime that cannot serve the heap on this target or on this thread.

use azro_diagnostics::RuntimeError;

use crate::err;

/// The failure of an entry of the managed heap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeapError {
    /// This target has no implementation of MMTk: the heap fails closed and
    /// every entry refuses. Code 14, `AZ_ERR_UNSUPPORTED`. The text names
    /// the target: the absence of a collector is a property of the target,
    /// not of a slice.
    UnsupportedTarget,
    /// The heap cannot serve this thread: it is not initialised, it is shut
    /// down, or the calling thread does not hold this state bound as a
    /// mutator — a runtime fault, never a condition of the program. Code 7,
    /// `AZ_ERR_INTERNAL`. `cause` names the fault when the answer says more
    /// than the generic text: a thread that holds a bound state already is
    /// refused a second one with ``a thread holds a bound state already:
    /// one bound state per thread`` (AZ-0197).
    Unavailable {
        /// Why the heap is unavailable on this thread, or `None` for the
        /// generic answer.
        cause: Option<&'static str>,
    },
    /// The size asked for the heap is below [`super::MIN_HEAP_BYTES`]: the
    /// collector would hang at its first allocation, so the heap refuses the
    /// size before the collector exists. R1 refuses it earlier from the value
    /// of the environment ([`super::HeapSizeError`]). Code 16,
    /// `AZ_ERR_CONFIG`: an error of the configuration, whichever entry
    /// reports it (decision (116)).
    HeapTooSmall {
        /// The size asked for, in bytes.
        requested: usize,
        /// The smallest size served, in bytes.
        minimum: usize,
    },
    /// The heap cannot hold the request. A request larger than the whole
    /// heap is refused before any collection; a request that fits the heap
    /// but not the free memory is refused after the collection MMTk ran for
    /// it. Code 15, `AZ_ERR_OUT_OF_MEMORY`.
    OutOfMemory,
    /// A request over a limit of the language, tested before anything is
    /// allocated: a string longer than 10,000,000 characters (RUNTIME_ABI.md
    /// 3.2, LIM-1), or a list of more than 1,000,000 elements (the limit of
    /// the retired interpreter, kept as a guardrail of the heap). Code 13,
    /// `AZ_ERR_SIZE_LIMIT`.
    SizeLimit {
        /// The limit the request passed.
        limit: usize,
    },
    /// An index out of range for a list, raised by the services R25 and R26
    /// (the plan of the collections, section 3): the written index and the
    /// length of the list, as the retired interpreter reported them. Code 17,
    /// `AZ_ERR_INDEX`.
    Index {
        /// The index as written, negative or not.
        index: i64,
        /// The number of elements of the list.
        len: usize,
    },
    /// A key absent from a dict, raised by the service R30 when the dict
    /// lands (the slice 4d): the code and its text exist since the slice 4b.
    /// Code 18, `AZ_ERR_KEY`.
    Key {
        /// The key, as the language prints it.
        key: String,
    },
    /// A key of a kind the language refuses in a dict (a list, a dict, a
    /// function), raised by the services R28, R30, R31 and R32 (the slice 4d,
    /// D-C8): the type of the key, as the retired interpreter named it. Code
    /// 8, `AZ_ERR_TYPE`, with the text `type error: unhashable type: <type>`.
    Unhashable {
        /// The type of the key, in lower case.
        ty: String,
    },
    /// A comparison of two values (R35) walked deeper than
    /// [`super::MAX_COMPARISON_DEPTH`] nested containers without meeting two
    /// references to one object: the walk would not end on two distinct
    /// containers that contain themselves. Code 9, `AZ_ERR_VALUE`, with the
    /// limit in the text (AZ-0099, slice 4e).
    ComparisonTooDeep {
        /// The depth the comparison passed.
        max: usize,
    },
    /// An attribute absent from an instance of a class, raised by R48, R49
    /// and R50 (AZ-0158; the decision (450)), or asked of a box of another
    /// kind. Code 19, `AZ_ERR_ATTRIBUTE`; `text` is the text of the retired
    /// interpreter, ``attribute `<name>` not found on `<class or kind>` ``.
    /// The text is composed once here and carried as one string, so the
    /// error is no larger than the others: the walk of R35 recurses to its
    /// depth limit with a `HeapError` in every frame.
    Attribute {
        /// The text of the error.
        text: String,
    },
    /// An attribute store into a value of a kind that holds no attribute
    /// (R49 on a box that is no instance): the type of the value, as the
    /// retired interpreter named it. Code 8, `AZ_ERR_TYPE`, with the text
    /// `type error: <type> does not support attribute assignment`.
    AttributeStore {
        /// The type of the value, in lower case.
        ty: String,
    },
    /// A comparison (R35) of two values one of which is an instance (the
    /// decision (454)): the kinds of the two operands, left first and joined
    /// by `and`. Code 8, `AZ_ERR_TYPE`, with the text of the retired
    /// interpreter for an operator it does not define, `unsupported operand
    /// types for Eq: <left> and <right>`.
    UnsupportedOperands {
        /// The kinds of the two operands, as `left and right`.
        operands: String,
    },
    /// The collector failed in a way the runtime cannot recover from; the
    /// string says how. Code 7, `AZ_ERR_INTERNAL`.
    Runtime(String),
}

impl HeapError {
    /// The error 19 for the attribute `name` asked of `ty`, a class or a
    /// kind (AZ-0158): its text is that of the retired interpreter.
    #[must_use]
    pub fn missing_attribute(name: &str, ty: &str) -> Self {
        Self::Attribute {
            text: RuntimeError::AttributeNotFound {
                attr: name.to_owned(),
                ty: ty.to_owned(),
            }
            .to_string(),
        }
    }

    /// The refusal of `==` on two operands one of which is an instance (the
    /// decision (454)): `left` and `right` are the kinds of the operands.
    #[must_use]
    pub fn instance_operands(left: &str, right: &str) -> Self {
        Self::UnsupportedOperands {
            operands: format!("{left} and {right}"),
        }
    }

    /// The `AZ_ERR_*` code of the error, which the entry stores in the thread
    /// state before it returns.
    #[must_use]
    pub fn code(&self) -> i32 {
        match self {
            Self::UnsupportedTarget => err::UNSUPPORTED,
            Self::HeapTooSmall { .. } => err::CONFIG,
            Self::Unavailable { .. } | Self::Runtime(_) => err::INTERNAL,
            Self::OutOfMemory => err::OUT_OF_MEMORY,
            Self::SizeLimit { .. } => err::SIZE_LIMIT,
            Self::Index { .. } => err::INDEX,
            Self::Key { .. } => err::KEY,
            Self::Unhashable { .. } => err::TYPE,
            Self::ComparisonTooDeep { .. } => err::VALUE,
            Self::Attribute { .. } => err::ATTRIBUTE,
            Self::AttributeStore { .. } | Self::UnsupportedOperands { .. } => err::TYPE,
        }
    }

    /// The text R8 prints for the error.
    #[must_use]
    pub fn text(&self) -> String {
        match self {
            Self::UnsupportedTarget => {
                "unsupported on this target: the managed heap has no collector here".to_owned()
            }
            Self::HeapTooSmall { requested, minimum } => format!(
                "configuration error: a heap of {requested} bytes is below the minimum of {minimum} bytes"
            ),
            Self::Unavailable { cause: None } => {
                "internal error: the managed heap is not available on this thread".to_owned()
            }
            Self::Unavailable { cause: Some(cause) } => {
                format!("internal error: {cause}")
            }
            Self::OutOfMemory => "memory error: out of memory".to_owned(),
            Self::SizeLimit { limit } => {
                RuntimeError::SizeLimitExceeded { limit: *limit }.to_string()
            }
            Self::Index { index, len } => RuntimeError::IndexOutOfRange {
                index: *index,
                len: *len,
            }
            .to_string(),
            Self::Key { key } => RuntimeError::KeyNotFound { key: key.clone() }.to_string(),
            Self::Unhashable { ty } => RuntimeError::TypeError {
                msg: format!("unhashable type: {ty}"),
            }
            .to_string(),
            Self::ComparisonTooDeep { max } => RuntimeError::ValueError {
                msg: format!("comparison nested deeper than {max}"),
            }
            .to_string(),
            Self::Attribute { text } => text.clone(),
            Self::AttributeStore { ty } => RuntimeError::TypeError {
                msg: format!("{ty} does not support attribute assignment"),
            }
            .to_string(),
            Self::UnsupportedOperands { operands } => RuntimeError::TypeError {
                msg: format!("unsupported operand types for Eq: {operands}"),
            }
            .to_string(),
            Self::Runtime(detail) => format!("internal error: the managed heap failed: {detail}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_exhausted_heap_is_the_error_15_and_an_unsupported_target_the_14() {
        use super::super::MIN_HEAP_BYTES;

        assert_eq!(err::OUT_OF_MEMORY, 15);
        assert_eq!(err::UNSUPPORTED, 14);
        assert_eq!(err::CONFIG, 16);
        assert_eq!(HeapError::OutOfMemory.code(), err::OUT_OF_MEMORY);
        assert_eq!(HeapError::OutOfMemory.text(), "memory error: out of memory");
        assert_eq!(
            HeapError::SizeLimit {
                limit: super::super::STRING_CHAR_LIMIT
            }
            .code(),
            err::SIZE_LIMIT
        );
        assert_eq!(err::SIZE_LIMIT, 13);
        assert_eq!(err::INDEX, 17);
        assert_eq!(err::KEY, 18);
        assert_eq!(err::VALUE, 9);
        assert_eq!(
            err::ATTRIBUTE,
            19,
            "the code of a missing attribute (the decision (450))"
        );
        let attribute = HeapError::missing_attribute("z", "Point");
        assert_eq!(attribute.code(), err::ATTRIBUTE);
        assert_eq!(attribute.text(), "attribute `z` not found on `Point`");
        let on_a_kind = HeapError::missing_attribute("x", "int");
        assert_eq!(on_a_kind.text(), "attribute `x` not found on `int`");
        // The three errors of the class are no larger than the others: the
        // walk of R35 carries a `HeapError` in every frame of its recursion.
        assert_eq!(
            std::mem::size_of::<HeapError>(),
            std::mem::size_of::<String>() + 8
        );
        let store = HeapError::AttributeStore {
            ty: "int".to_owned(),
        };
        assert_eq!(store.code(), err::TYPE);
        assert_eq!(
            store.text(),
            "type error: int does not support attribute assignment"
        );
        let operands = HeapError::instance_operands("instance", "int");
        assert_eq!(operands.code(), err::TYPE);
        assert_eq!(
            operands.text(),
            "type error: unsupported operand types for Eq: instance and int"
        );
        assert_eq!(HeapError::ComparisonTooDeep { max: 512 }.code(), err::VALUE);
        assert_eq!(
            HeapError::ComparisonTooDeep { max: 512 }.text(),
            "value error: comparison nested deeper than 512"
        );
        let index = HeapError::Index { index: 3, len: 3 };
        assert_eq!(index.code(), err::INDEX);
        assert_eq!(index.text(), "index out of range: 3, length 3");
        assert_eq!(
            HeapError::Index { index: -4, len: 3 }.text(),
            "index out of range: -4, length 3"
        );
        let key = HeapError::Key {
            key: "b".to_owned(),
        };
        assert_eq!(key.code(), err::KEY);
        assert_eq!(key.text(), "key not found: `b`");
        assert_eq!(
            HeapError::SizeLimit {
                limit: super::super::STRING_CHAR_LIMIT
            }
            .text(),
            "size limit exceeded: 10000000"
        );
        assert_eq!(
            HeapError::SizeLimit {
                limit: super::super::COLLECTION_LIMIT
            }
            .text(),
            "size limit exceeded: 1000000"
        );
        assert_eq!(super::super::STRING_CHAR_LIMIT, 10_000_000);
        assert_eq!(super::super::COLLECTION_LIMIT, 1_000_000);
        assert_eq!(HeapError::UnsupportedTarget.code(), err::UNSUPPORTED);
        assert_eq!(
            HeapError::UnsupportedTarget.text(),
            "unsupported on this target: the managed heap has no collector here"
        );
        for error in [
            HeapError::Unavailable { cause: None },
            HeapError::Runtime("worker".to_owned()),
        ] {
            assert_eq!(error.code(), err::INTERNAL);
            assert!(error.text().starts_with("internal error: "));
        }
        // The refusal of a second bound state on one thread names its cause
        // in the text (AZ-0197).
        let twice = HeapError::Unavailable {
            cause: Some("a thread holds a bound state already: one bound state per thread"),
        };
        assert_eq!(twice.code(), err::INTERNAL);
        assert_eq!(
            twice.text(),
            "internal error: a thread holds a bound state already: one bound state per thread"
        );
        assert_eq!(
            HeapError::Runtime("worker".to_owned()).text(),
            "internal error: the managed heap failed: worker"
        );
        let too_small = HeapError::HeapTooSmall {
            requested: 2 * MIN_HEAP_BYTES - 1,
            minimum: 2 * MIN_HEAP_BYTES,
        };
        // A heap below the minimum is an error of the configuration: the
        // code 16, as the refusal of R1 (decision (116)).
        assert_eq!(too_small.code(), err::CONFIG);
        assert_eq!(
            too_small.text(),
            format!(
                "configuration error: a heap of {} bytes is below the minimum of {} bytes",
                2 * MIN_HEAP_BYTES - 1,
                2 * MIN_HEAP_BYTES
            )
        );
    }
}
