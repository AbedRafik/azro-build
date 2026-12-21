//! The two editions of the crate (item 7 of the brief).
//!
//! `Core` has no theorem source: a goal is proven by the synthesis alone.
//! `Full` reads a local directory of documented entries; every entry is
//! validated by the kernel when the directory is opened, the valid entries
//! are offered to a goal before the synthesis, and a goal that no entry
//! covers falls back to the synthesis.

use std::path::Path;

use crate::corpus::Corpus;

/// The edition of a verification.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Edition {
    /// No theorem source.
    #[default]
    Core,
    /// A corpus of entries, validated at the opening of its directory.
    Full(Corpus),
}

impl Edition {
    /// The name of the edition.
    pub fn name(&self) -> &'static str {
        match self {
            Edition::Core => "Core",
            Edition::Full(_) => "Full",
        }
    }

    /// The validated theorems, in the `Full` edition.
    pub fn corpus(&self) -> Option<&Corpus> {
        match self {
            Edition::Core => None,
            Edition::Full(corpus) => Some(corpus),
        }
    }

    /// Opens the `Full` edition on a directory. The entries that the kernel
    /// refuses are listed in [`Corpus::rejected`] and never offered.
    pub fn open(directory: &Path) -> Self {
        Edition::Full(Corpus::open(directory))
    }
}
