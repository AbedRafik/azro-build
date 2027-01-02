//! The units of a program: the `.az` files a build reads.
//!
//! [`discover`] starts from one entry file and follows its import
//! statements: a dependency that is not yet a unit becomes one, and the
//! discovery ends when every import of every unit is resolved (R-D1). An
//! import path `a.b.c` names the folders `a/b/` and the file `c`, searched
//! relative to the folder of the importing unit: `a/b/c.az`, then
//! `a/b/c/lib.az` (R-D2). A path that leaves the project root is refused
//! (R-D3); the current folder is never searched and no installed package is
//! read (R-D4). The units are ordered by the depth of the longest chain of
//! imports from the entry, the deepest first, then by the bytes of their
//! module names, from the graph alone (R-D5).
//!
//! Every unit is read and every diagnostic of the discovery is collected
//! before the result is returned, sorted by (file, line, column); a program
//! with an error returns no unit, a program with a warning alone is returned
//! with its warnings (R-R5). A dependency cycle, a unit importing itself
//! included, is refused (R-C1), as are two statements binding one name
//! (R-R3), one file under two module names (R-R4), a top-level function
//! named `module` (R-V5) and a top-level name that starts with the prefix of
//! the declarations of the imported functions (R-IMP1).
//!
//! The slice reads no object, no interface and no visibility: whether an
//! imported declaration is exported is not decided here.

mod graph;
mod walk;

use std::fmt;
use std::path::{Component, Path, PathBuf};

use graph::{cycles, ordered};
use walk::walk;

/// The entry is absent, is not a regular file or has no suffix `.az`.
pub const E_ENTRY: &str = "E-ENTRY";
/// An import path leaves the project root (R-D3).
pub const E_IMPORT_ESCAPE: &str = "E-IMPORT-ESCAPE";
/// No candidate file exists for an import path (R-R1).
pub const E_IMPORT_UNRESOLVED: &str = "E-IMPORT-UNRESOLVED";
/// Two statements of one unit bind one name: two imports, or an import and
/// a top-level declaration (R-R3).
pub const E_IMPORT_DUPLICATE: &str = "E-IMPORT-DUPLICATE";
/// Two import paths of the program resolve to one file under two module
/// names (R-R4).
pub const E_MODULE_DUPLICATE: &str = "E-MODULE-DUPLICATE";
/// A dependency cycle, a unit importing itself included (R-C1).
pub const E_IMPORT_CYCLE: &str = "E-IMPORT-CYCLE";
/// A top-level function is named `module`, the name of the body of a unit
/// (R-V5), or a top-level name starts with [`RESERVED_PREFIX`] (R-IMP1).
pub const E_RESERVED_NAME: &str = "E-RESERVED-NAME";
/// The prefix of every mangled declaration of a program: the symbol the ABI
/// gives a function of a unit under its module starts with it, as
/// `azro_fn_1_x_6_double` names `double` of the unit `x`. The discovery
/// refuses every top-level name of a unit that starts with it
/// ([`E_RESERVED_NAME`], R-IMP1): a function of that name would meet the
/// declaration of an imported function, since a call is looked up by the
/// name of its callee.
pub const RESERVED_PREFIX: &str = "azro_fn_";
/// The lexer or the parser refuses a unit.
pub const E_PARSE: &str = "E-PARSE";
/// A unit of the program cannot be read as UTF-8 text.
pub const E_UNIT_UNREADABLE: &str = "E-UNIT-UNREADABLE";
/// Both candidates of an import path exist: the first is taken and the
/// second is named (R-D2). A warning: the program is still returned.
pub const W_IMPORT_CANDIDATES: &str = "W-IMPORT-CANDIDATES";

/// One `.az` file of the program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unit {
    /// The file, relative to [`Program::root`].
    pub path: PathBuf,
    /// The path without its suffix `.az`, `/` between its folders: `main`,
    /// `util/text`.
    pub module_name: String,
    /// The import statements of the unit, in source order. Every one
    /// resolves: [`Import::unit`] indexes [`Program::units`].
    pub imports: Vec<Import>,
}

/// One import statement of a unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// The line of the statement, from 1.
    pub line: u32,
    /// The column of the first character of the statement, from 1.
    pub column: u32,
    /// The dotted path of the statement: `a.b.c` gives `["a", "b", "c"]`.
    pub segments: Vec<String>,
    /// Whether the statement is `import` or `from … import`.
    pub kind: ImportKind,
    /// The name the statement binds in its unit: the alias when there is
    /// one, or else the last segment for `import` and the name for `from`.
    pub binds: String,
    /// The index, in [`Program::units`], of the unit the statement resolves
    /// to.
    pub unit: usize,
}

/// The two forms of an import statement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportKind {
    /// `import a.b.c [as d]`.
    Import,
    /// `from a.b.c import f [as g]`.
    From,
}

/// The units of one program, discovered from its entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    /// The project root: the canonical folder of the entry. Every
    /// [`Unit::path`] and the `file` of every [`Diagnostic`] of a unit are
    /// relative to it.
    pub root: PathBuf,
    /// The units in the order of the design (R-D5): a unit comes after
    /// every unit it imports, and the entry is last.
    pub units: Vec<Unit>,
    /// The warnings of the discovery, sorted by (file, line, column).
    pub warnings: Vec<Diagnostic>,
}

/// One diagnostic of the discovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// One of the `E_*` codes of this module, an error that returns no
    /// program, or [`W_IMPORT_CANDIDATES`], a warning.
    pub code: &'static str,
    /// The file the diagnostic is about: a unit's path relative to
    /// [`Program::root`], or the entry as it was given for [`E_ENTRY`].
    pub file: PathBuf,
    /// The line, from 1.
    pub line: u32,
    /// The column, from 1.
    pub column: u32,
    /// What is wrong.
    pub message: String,
    /// One line each, printed after the first line and indented by two
    /// spaces.
    pub notes: Vec<String>,
}

impl Diagnostic {
    /// Whether the diagnostic is a warning, which lets the program be
    /// returned. A code that starts with `W-` is a warning; every other
    /// code is an error.
    #[must_use]
    pub fn is_warning(&self) -> bool {
        self.code.starts_with("W-")
    }
}

impl fmt::Display for Diagnostic {
    /// `file:line:column: error[CODE]: message`, then one note per line,
    /// indented by two spaces; a warning writes `warning[CODE]`. The file
    /// is written with `/` between its folders on every platform.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let severity = if self.is_warning() {
            "warning"
        } else {
            "error"
        };
        write!(
            f,
            "{}:{}:{}: {}[{}]: {}",
            shown(&self.file),
            self.line,
            self.column,
            severity,
            self.code,
            self.message
        )?;
        for note in &self.notes {
            write!(f, "\n  {note}")?;
        }
        Ok(())
    }
}

/// Discovers the units of the program whose entry is `entry`.
///
/// The entry must be a regular file whose suffix is `.az`; the project root
/// is its folder. Every unit is read, parsed and resolved before anything
/// is returned (R-R5): the diagnostics of the whole discovery come together,
/// sorted by (file, line, column), and no program is returned while an
/// error stands. The warnings alone do not stop the program.
///
/// # Errors
///
/// Every error of the discovery, sorted: the entry refused, a unit that
/// cannot be read or parsed, an import path that leaves the root or names
/// no file, a name bound twice, one file under two module names, a function
/// named `module`, a name that starts with the prefix of the mangled
/// declarations or a dependency cycle.
pub fn discover(entry: &Path) -> Result<Program, Vec<Diagnostic>> {
    let walked = walk(entry)?;
    let mut diagnostics = walked.diagnostics;
    diagnostics.extend(cycles(&walked.units));
    if diagnostics
        .iter()
        .any(|diagnostic| !diagnostic.is_warning())
    {
        return Err(sorted(diagnostics));
    }
    Ok(Program {
        root: walked.root,
        units: ordered(walked.units),
        warnings: sorted(diagnostics),
    })
}

/// The diagnostics by (file, line, column); two diagnostics at one position
/// keep the order in which the discovery met them.
fn sorted(mut diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    diagnostics.sort_by(|first, second| {
        (&first.file, first.line, first.column).cmp(&(&second.file, second.line, second.column))
    });
    diagnostics
}

/// The path of a unit in a diagnostic, the entry included: its parts joined
/// by `/` on every platform. The root of a path is written `/` on every
/// platform too, once, alone or after a prefix (`C:/`); the discovery writes
/// the path of a unit under the root of its program this way, and the
/// translation and the commands spell a unit alike through this one function:
/// a path built with the separator of the platform (`\` on Windows) is
/// written `util/text.az`.
pub fn shown(path: &Path) -> String {
    let mut text = String::new();
    for component in path.components() {
        if component == Component::RootDir {
            // The root of the platform is `\` on Windows: it is `/` here.
            text.push('/');
            continue;
        }
        let part = component.as_os_str().to_string_lossy();
        if !text.is_empty() && !text.ends_with('/') {
            text.push('/');
        }
        text.push_str(&part);
    }
    text
}
