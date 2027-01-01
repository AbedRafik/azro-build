//! The size of the heap of a program: the environment variable R1 reads and
//! the contract of its value (RUNTIME_ABI.md 6.1).
//!
//! The environment of a program is read by R1 alone, before the heap is
//! initialised, and nothing else in the runtime reads it. The value of
//! [`HEAP_BYTES_ENV`] is a number of bytes, or a number followed by one of
//! the suffixes `k`, `m` and `g`, each a power of two (2^10, 2^20 and 2^30).
//! A variable that is not set means the default, [`super::DEFAULT_HEAP_BYTES`].
//!
//! Three values end the start of the program, with one line that names the
//! variable and the value and the status 16: one that is not a number of
//! bytes ([`HeapSizeError::Malformed`]), one that counts more bytes than the
//! address space of the target can hold ([`HeapSizeError::BeyondAddressSpace`])
//! and one below [`MIN_HEAP_BYTES`], the smallest heap the collector serves
//! ([`HeapSizeError::BelowMinimum`]). Each is the code 16
//! `AZ_ERR_CONFIG` ([`err::CONFIG`]; decision (116) of the Director), an
//! error of the configuration of the program: R1 leaves no thread state to
//! carry it, so the status of the process is the code.

use super::MIN_HEAP_BYTES;
use crate::err;

/// The environment variable of the size of the heap of a program, in bytes.
pub const HEAP_BYTES_ENV: &str = "AZRO_HEAP_BYTES";

/// Why R1 refuses the value of [`HEAP_BYTES_ENV`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeapSizeError {
    /// The value is not a number of bytes.
    Malformed,
    /// The value counts more bytes than the address space of this target can
    /// hold: the number does not fit in a `usize`.
    BeyondAddressSpace,
    /// The value is a heap below [`MIN_HEAP_BYTES`], which the collector
    /// cannot serve.
    BelowMinimum {
        /// The number of bytes the value names.
        requested: usize,
    },
}

impl HeapSizeError {
    /// The `AZ_ERR_*` code of the error: code 16, `AZ_ERR_CONFIG`, the code
    /// of an error of the start that comes from the environment (it replaced
    /// the interim code 14, decision (116)).
    #[must_use]
    pub fn code(&self) -> i32 {
        err::CONFIG
    }

    /// The detail of the error, after the variable and its value: R1 writes
    /// `error: configuration error: AZRO_HEAP_BYTES=<value>: <detail>`.
    #[must_use]
    pub fn text(&self) -> String {
        match self {
            Self::Malformed => "not a number of bytes: expected an integer, or an integer \
                 followed by k, m or g (each a power of two)"
                .to_owned(),
            Self::BeyondAddressSpace => "more bytes than this target can address".to_owned(),
            Self::BelowMinimum { requested } => format!(
                "a heap of {requested} bytes is below the minimum of {MIN_HEAP_BYTES} bytes"
            ),
        }
    }
}

/// The number of bytes the value of [`HEAP_BYTES_ENV`] names.
///
/// The value is an integer, or an integer followed by `k`, `m` or `g`; nothing
/// else is accepted: no sign, no space, no other letter and no other case.
/// A number that does not fit in a `usize` is [`HeapSizeError::BeyondAddressSpace`],
/// and a heap below [`MIN_HEAP_BYTES`] is [`HeapSizeError::BelowMinimum`].
pub fn parse_heap_bytes(value: &str) -> Result<usize, HeapSizeError> {
    let multiplier = match value.as_bytes().last() {
        Some(b'k') => 1u128 << 10,
        Some(b'm') => 1u128 << 20,
        Some(b'g') => 1u128 << 30,
        Some(b'0'..=b'9') => 1,
        // The empty value, or a value that ends with anything else.
        _ => return Err(HeapSizeError::Malformed),
    };
    let digits = if multiplier == 1 {
        value
    } else {
        &value[..value.len() - 1]
    };
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(HeapSizeError::Malformed);
    }
    // More than 128 bits of digits count more bytes than any target addresses.
    let Some(number) = digits.parse::<u128>().ok() else {
        return Err(HeapSizeError::BeyondAddressSpace);
    };
    let bytes = number
        .checked_mul(multiplier)
        .and_then(|bytes| usize::try_from(bytes).ok())
        .ok_or(HeapSizeError::BeyondAddressSpace)?;
    if bytes < MIN_HEAP_BYTES {
        return Err(HeapSizeError::BelowMinimum { requested: bytes });
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The three refusals of the value carry the code 16 of the configuration
    /// (decision (116)), the one that replaced the interim code 14.
    #[test]
    fn the_variable_is_azro_heap_bytes_and_its_errors_are_the_code_16() {
        assert_eq!(HEAP_BYTES_ENV, "AZRO_HEAP_BYTES");
        assert_eq!(err::CONFIG, 16);
        for error in [
            HeapSizeError::Malformed,
            HeapSizeError::BeyondAddressSpace,
            HeapSizeError::BelowMinimum {
                requested: MIN_HEAP_BYTES - 1,
            },
        ] {
            assert_eq!(error.code(), err::CONFIG);
        }
    }

    /// A number of bytes, and the suffixes `k`, `m` and `g` as powers of two.
    #[test]
    fn a_number_of_bytes_with_a_suffix_is_a_power_of_two() {
        assert_eq!(parse_heap_bytes("1048576"), Ok(1 << 20));
        assert_eq!(parse_heap_bytes("1024k"), Ok(1 << 20));
        assert_eq!(parse_heap_bytes("1m"), Ok(1 << 20));
        assert_eq!(parse_heap_bytes("1g"), Ok(1 << 30));
        assert_eq!(
            parse_heap_bytes("256m"),
            Ok(super::super::DEFAULT_HEAP_BYTES)
        );
        assert_eq!(parse_heap_bytes("0001024k"), Ok(1 << 20));
        assert_eq!(
            parse_heap_bytes(&MIN_HEAP_BYTES.to_string()),
            Ok(MIN_HEAP_BYTES)
        );
        // The default in the format of the variable, and the minimum in KiB
        // (a multiple of the page of MMTk).
        assert_eq!(super::super::DEFAULT_HEAP_BYTES, 256 * 1024 * 1024);
        assert_eq!(MIN_HEAP_BYTES, 304 * 1024);
    }

    /// Anything but an integer with an optional `k`, `m` or `g` is refused:
    /// an empty value, a word, a sign, a space, a decimal point, another
    /// suffix or an uppercase one, a suffix without a number.
    #[test]
    fn a_value_that_is_not_a_number_of_bytes_is_refused() {
        for value in [
            "", "abc", "1mb", "1t", "1K", "1M", "1G", "k", "k1", "1k1", "1 k", " 1k", "1k ", "1 k",
            "-1", "+1", "1.5", "1_000", "1e3", "0x10", "١٢٣",
        ] {
            assert_eq!(
                parse_heap_bytes(value),
                Err(HeapSizeError::Malformed),
                "{value:?}"
            );
        }
    }

    /// A heap below the minimum is refused with the number of bytes of the
    /// value; the minimum itself is accepted.
    #[test]
    fn a_value_below_the_minimum_is_refused() {
        for (value, requested) in [
            ("0", 0),
            ("1", 1),
            ("4096", 4096),
            ("64k", 64 * 1024),
            ("300k", 300 * 1024),
        ] {
            assert_eq!(
                parse_heap_bytes(value),
                Err(HeapSizeError::BelowMinimum { requested }),
                "{value:?}"
            );
        }
        let below = (MIN_HEAP_BYTES - 1).to_string();
        assert_eq!(
            parse_heap_bytes(&below),
            Err(HeapSizeError::BelowMinimum {
                requested: MIN_HEAP_BYTES - 1
            })
        );
        assert_eq!(
            HeapSizeError::BelowMinimum {
                requested: MIN_HEAP_BYTES - 1
            }
            .text(),
            format!(
                "a heap of {} bytes is below the minimum of {MIN_HEAP_BYTES} bytes",
                MIN_HEAP_BYTES - 1
            )
        );
        assert_eq!(
            parse_heap_bytes(&MIN_HEAP_BYTES.to_string()),
            Ok(MIN_HEAP_BYTES)
        );
    }

    /// A value that does not fit in a `usize` counts more bytes than the
    /// address space of this target can hold: 2^64 in both forms, and a
    /// number of more digits than 128 bits. The largest byte count of this
    /// target is within the format: what the collector does with it is the
    /// error 15, never a refusal of the start.
    #[test]
    fn a_value_beyond_the_address_space_is_refused() {
        for value in [
            "18446744073709551616",
            "17179869184g",
            "18446744073709551615k",
            "18446744073709551615m",
            "18446744073709551615g",
        ] {
            assert_eq!(
                parse_heap_bytes(value),
                Err(HeapSizeError::BeyondAddressSpace),
                "{value:?}"
            );
        }
        let long = "9".repeat(40);
        assert_eq!(
            parse_heap_bytes(&long),
            Err(HeapSizeError::BeyondAddressSpace)
        );
        #[cfg(target_pointer_width = "32")]
        assert_eq!(
            parse_heap_bytes("4g"),
            Err(HeapSizeError::BeyondAddressSpace)
        );
        #[cfg(target_pointer_width = "64")]
        assert_eq!(parse_heap_bytes("18446744073709551615"), Ok(usize::MAX));
    }
}
