//! The bounds of the work of the kernel.

/// The bounds of the work of one check. When a bound is reached, the outcome
/// is INCONCLUSIVE: the kernel never returns PASS for a check that it did
/// not complete.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// The largest artifact, in bytes, that the kernel reads.
    pub max_input_bytes: usize,
    /// The largest depth of a proof term, of a proposition or of an
    /// expression.
    pub max_depth: u32,
    /// The largest number of units of work of one check. The kernel charges
    /// one unit per node that it visits, per node that it copies and per
    /// multiplier of a certificate.
    pub max_work: u64,
}

impl Default for Limits {
    /// The bounds of the kernel: one mebibyte, a depth of 1024 and twenty
    /// millions of units of work.
    fn default() -> Self {
        Limits {
            max_input_bytes: 1_048_576,
            max_depth: 1024,
            max_work: 20_000_000,
        }
    }
}
