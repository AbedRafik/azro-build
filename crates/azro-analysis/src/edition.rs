//! The single distributable edition of Azro: Full.
//!
//! Every verification uses the same independent kernel and automatic proof
//! synthesis. A local theorem corpus is loaded when available; a missing
//! theorem always falls back to synthesis. There is no Core edition.

use std::path::{Path, PathBuf};

use crate::corpus::Corpus;

/// The only Azro language/proof-system edition: Full.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edition {
    corpus: Corpus,
}

impl Default for Edition {
    /// A Full edition with no preloaded local corpus. This is useful for
    /// development and tests; proof synthesis remains available. Official
    /// Full installations should use open() with their corpus.
    fn default() -> Self {
        Self::empty()
    }
}

impl Edition {
    /// A Full edition whose local corpus is empty.
    pub fn empty() -> Self {
        Self {
            corpus: Corpus {
                directory: PathBuf::new(),
                theorems: Vec::new(),
                rejected: Vec::new(),
            },
        }
    }

    /// The name of the only distributable edition.
    pub fn name(&self) -> &'static str {
        "Full"
    }

    /// The validated local theorem corpus.
    pub fn corpus(&self) -> Option<&Corpus> {
        Some(&self.corpus)
    }

    /// Opens the Full edition on a directory. Entries the kernel refuses
    /// are listed in Corpus::rejected and are never offered to synthesis.
    pub fn open(directory: &Path) -> Self {
        Self {
            corpus: Corpus::open(directory),
        }
    }

    /// Opens the locally installed corpus. AZRO_CORPUS_DIR overrides the
    /// default share/azro/corpus directory beside the executable. If no
    /// installed corpus is found, synthesis remains available with an empty
    /// local corpus; no network lookup is attempted.
    pub fn open_default() -> Self {
        if let Some(directory) = std::env::var_os("AZRO_CORPUS_DIR") {
            return Self::open(Path::new(&directory));
        }
        let directory = std::env::current_exe().ok().and_then(|exe| {
            exe.parent()
                .map(|parent| parent.join("../share/azro/corpus"))
        });
        match directory {
            Some(path) if path.is_dir() => Self::open(&path),
            _ => Self::empty(),
        }
    }
}
