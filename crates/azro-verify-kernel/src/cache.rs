//! The cache of proofs. Its entries are untrusted data.
//!
//! An entry holds a digest and the bytes of a proof term; it never holds a
//! verdict. Before an entry is used, the kernel recomputes the digest of
//! every semantic input (the version of the kernel, the version of the
//! format, the registry of axioms, the context and the proposition), finds
//! the entry by that key only, and checks the proof term again. A forged
//! entry (a digest with the bytes of another proof) is rejected by the check,
//! and a stale entry (written for another context, proposition, registry or
//! version of the kernel) is not found.

use crate::digest::Digest;
use crate::syntax::{Context, Prop};
use crate::{Evidence, Kernel, Report, Verdict};

const MAGIC: [u8; 4] = *b"AZPC";
const VERSION: u16 = 1;

fn take<'b>(rest: &mut &'b [u8], n: usize) -> Result<&'b [u8], CacheError> {
    let (head, tail) = rest.split_at_checked(n).ok_or(CacheError::Truncated)?;
    *rest = tail;
    Ok(head)
}

/// The result of a lookup in the cache.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Lookup {
    /// The cache holds no entry for the key of these inputs.
    Miss,
    /// An entry was found and checked again: it proves the proposition.
    Verified(Report),
    /// An input is not well-formed, or an entry was found and checked again:
    /// it does not prove the proposition.
    Rejected(Report),
}

/// Why the bytes are not a cache.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheError {
    /// The bytes are not in the format of the cache.
    Malformed,
    /// The bytes end before the cache is complete.
    Truncated,
    /// The bytes are in a version that this kernel does not read.
    UnsupportedVersion(u16),
    /// The cache holds more entries than allowed.
    TooManyEntries,
    /// An entry is larger than allowed.
    EntryTooLarge,
}

/// The cache of proofs.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProofCache {
    max_entries: usize,
    entries: Vec<(Digest, Vec<u8>)>,
}

impl ProofCache {
    /// An empty cache that holds at most `max_entries` entries.
    pub fn new(max_entries: usize) -> Self {
        ProofCache {
            max_entries,
            entries: Vec::new(),
        }
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the cache holds no entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// A cache built from raw entries, for the tests of the cache only: it
    /// is how a test plays the part of a forger.
    #[cfg(test)]
    pub(crate) fn forge(max_entries: usize, entries: Vec<(Digest, Vec<u8>)>) -> Self {
        ProofCache {
            max_entries,
            entries,
        }
    }

    fn find(&self, key: &Digest) -> Option<&[u8]> {
        self.entries
            .iter()
            .find(|(d, _)| d == key)
            .map(|(_, b)| b.as_slice())
    }

    /// Looks for a proof of the proposition in the context. The key is
    /// recomputed from the inputs; an entry is used only after the kernel
    /// has checked its proof term again.
    pub fn lookup(&self, kernel: &Kernel, goal: &Prop, context: &Context) -> Lookup {
        let digests = match kernel.input_digests(goal, context) {
            Ok(d) => d,
            Err(report) => return Lookup::Rejected(*report),
        };
        let Some(bytes) = self.find(&digests.key) else {
            return Lookup::Miss;
        };
        match kernel.check(goal, context, Evidence::Encoded(bytes)) {
            report if report.verdict == Verdict::Pass => Lookup::Verified(report),
            report => Lookup::Rejected(report),
        }
    }

    /// Adds the bytes of a proof term. The kernel checks the bytes first;
    /// the entry is written only when the check passes, under the key that
    /// the kernel recomputes. The result tells whether an entry was written.
    pub fn insert(
        &mut self,
        kernel: &Kernel,
        goal: &Prop,
        context: &Context,
        bytes: &[u8],
    ) -> bool {
        let report = kernel.check(goal, context, Evidence::Encoded(bytes));
        if report.verdict != Verdict::Pass {
            return false;
        }
        let Ok(digests) = kernel.input_digests(goal, context) else {
            return false;
        };
        self.entries.retain(|(d, _)| d != &digests.key);
        if self.entries.len() >= self.max_entries {
            self.entries.remove(0);
        }
        self.entries.push((digests.key, bytes.to_vec()));
        true
    }

    /// Writes the cache. An entry is a digest and the bytes of a proof term;
    /// no verdict is written.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&VERSION.to_le_bytes());
        out.extend_from_slice(
            &u32::try_from(self.entries.len())
                .unwrap_or(u32::MAX)
                .to_le_bytes(),
        );
        for (d, b) in &self.entries {
            out.extend_from_slice(d);
            out.extend_from_slice(&u32::try_from(b.len()).unwrap_or(u32::MAX).to_le_bytes());
            out.extend_from_slice(b);
        }
        out
    }

    /// Reads a cache. The entries are read as bytes only; nothing in them is
    /// trusted before a lookup has checked the proof term again.
    pub fn from_bytes(
        bytes: &[u8],
        max_entries: usize,
        max_bytes: usize,
    ) -> Result<ProofCache, CacheError> {
        if bytes.len() > max_bytes {
            return Err(CacheError::EntryTooLarge);
        }
        let mut rest = bytes;
        if take(&mut rest, 4)? != MAGIC {
            return Err(CacheError::Malformed);
        }
        let version =
            u16::from_le_bytes(take(&mut rest, 2)?.try_into().expect("two bytes are a u16"));
        if version != VERSION {
            return Err(CacheError::UnsupportedVersion(version));
        }
        let count = u32::from_le_bytes(
            take(&mut rest, 4)?
                .try_into()
                .expect("four bytes are a u32"),
        );
        let count = usize::try_from(count).map_err(|_| CacheError::Malformed)?;
        if count > max_entries {
            return Err(CacheError::TooManyEntries);
        }
        let mut entries = Vec::new();
        for _ in 0..count {
            let d: Digest = take(&mut rest, 32)?
                .try_into()
                .expect("thirty-two bytes are a digest");
            let n = u32::from_le_bytes(
                take(&mut rest, 4)?
                    .try_into()
                    .expect("four bytes are a u32"),
            );
            let n = usize::try_from(n).map_err(|_| CacheError::Malformed)?;
            let b = take(&mut rest, n)?;
            entries.push((d, b.to_vec()));
        }
        if !rest.is_empty() {
            return Err(CacheError::Malformed);
        }
        Ok(ProofCache {
            max_entries,
            entries,
        })
    }
}
