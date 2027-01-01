//! The walk of the discovery (R-D1): from the entry, every unit is read,
//! parsed, and each of its import statements is resolved to a unit or to a
//! diagnostic. A unit that fails to be read or parsed gets its diagnostic
//! and the walk goes on, so that one run reports the whole program (R-R5).
//! The units are met in the order of a breadth-first search; the order of
//! the program is fixed later, from the graph of the imports alone.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use azro_ast::{AssignTarget, DestructPattern, Module, StmtKind};
use azro_diagnostics::{AzroError, offset_to_location};

use super::{
    Diagnostic, E_ENTRY, E_IMPORT_DUPLICATE, E_IMPORT_ESCAPE, E_IMPORT_UNRESOLVED,
    E_MODULE_DUPLICATE, E_PARSE, E_RESERVED_NAME, E_UNIT_UNREADABLE, Import, ImportKind,
    RESERVED_PREFIX, W_IMPORT_CANDIDATES, shown,
};

/// The suffix of a unit.
const SUFFIX: &str = ".az";
/// The second candidate of an import path (R-D2).
const LIBRARY_FILE: &str = "lib.az";
/// The name of the body of a unit; no top-level function can take it
/// (R-V5).
const RESERVED: &str = "module";
/// What follows the reserved prefix in the symbol of a function of a unit;
/// a note names the whole shape.
const MANGLED_REST: &str = "<n>_<module>_<n>_<name>";

/// What the walk found, before the graph of the imports is read.
pub(super) struct Walked {
    /// The project root: the canonical folder of the entry.
    pub(super) root: PathBuf,
    /// The units in the order of their discovery; the entry is 0.
    pub(super) units: Vec<WalkedUnit>,
    /// The diagnostics met on the way, in the order they were met.
    pub(super) diagnostics: Vec<Diagnostic>,
}

/// One unit as the walk left it.
pub(super) struct WalkedUnit {
    /// The file, relative to the root.
    pub(super) path: PathBuf,
    pub(super) module_name: String,
    /// The import statements that resolve, in source order.
    pub(super) imports: Vec<Import>,
}

/// An import statement as the scan of a unit read it.
struct Statement {
    line: u32,
    column: u32,
    segments: Vec<String>,
    kind: ImportKind,
    binds: String,
}

impl Statement {
    /// The dotted path as written: `a.b.c`.
    fn dotted(&self) -> String {
        self.segments.join(".")
    }
}

/// A name that a top-level statement of a unit binds.
struct Binding {
    name: String,
    line: u32,
    column: u32,
    /// Whether an import statement binds the name; else a declaration does.
    is_import: bool,
    /// What the statement declares, for a diagnostic: a function, a class
    /// or a binding (a `let`, an assignment, a `for` variable, an import).
    what: &'static str,
    /// The first line of the statement, as written.
    text: String,
}

impl Binding {
    /// The statement with its position, for a note: `main.az:2:1: let x = 1`.
    fn at(&self, file: &Path) -> String {
        format!(
            "{}:{}:{}: {}",
            shown(file),
            self.line,
            self.column,
            self.text
        )
    }
}

/// What the scan of one unit found.
struct Scanned {
    statements: Vec<Statement>,
    bindings: Vec<Binding>,
    /// The positions of the top-level functions named [`RESERVED`].
    reserved: Vec<(u32, u32)>,
}

/// Walks from the entry to every unit its imports name.
///
/// The entry must be a regular `.az` file; the project root is its folder.
/// A dependency that is not yet a unit becomes one, and the walk ends when
/// every import of every unit was resolved or refused.
///
/// # Errors
///
/// [`E_ENTRY`], alone, when the entry is not a regular `.az` file.
pub(super) fn walk(entry: &Path) -> Result<Walked, Vec<Diagnostic>> {
    let (root, canonical_entry) = entry_root(entry).map_err(|diagnostic| vec![diagnostic])?;
    let name = entry
        .file_name()
        .expect("an entry that is a regular file has a name");
    let path = PathBuf::from(name);
    let mut walked = Walked {
        root,
        units: vec![WalkedUnit {
            module_name: module_name_of(&path),
            path,
            imports: Vec::new(),
        }],
        diagnostics: Vec::new(),
    };
    // The canonical file of every unit, for R-R4: one file, one unit.
    let mut files = HashMap::from([(canonical_entry, 0)]);
    let mut next = 0;
    while next < walked.units.len() {
        let index = next;
        next += 1;
        let path = walked.units[index].path.clone();
        let file = walked.root.join(&path);
        let source = match fs::read_to_string(&file) {
            Ok(source) => source,
            Err(error) => {
                walked.diagnostics.push(Diagnostic {
                    code: E_UNIT_UNREADABLE,
                    file: path,
                    line: 1,
                    column: 1,
                    message: format!("the unit cannot be read as UTF-8 text: {error}"),
                    notes: Vec::new(),
                });
                continue;
            }
        };
        let module = match azro_parser::parse(&source) {
            Ok(module) => module,
            Err(error) => {
                walked.diagnostics.push(parse_error(&path, &error));
                continue;
            }
        };
        let scanned = scan(&module, &source);
        walked
            .diagnostics
            .extend(reserved_names(&path, &scanned.reserved, &scanned.bindings));
        walked
            .diagnostics
            .extend(duplicate_bindings(&path, &scanned.bindings));
        let folder = file
            .parent()
            .map_or_else(|| walked.root.clone(), Path::to_path_buf);
        let mut imports = Vec::with_capacity(scanned.statements.len());
        for statement in &scanned.statements {
            let unit = resolve(&mut walked, &mut files, &folder, &path, statement);
            match unit {
                Ok(unit) => imports.push(Import {
                    line: statement.line,
                    column: statement.column,
                    segments: statement.segments.clone(),
                    kind: statement.kind,
                    binds: statement.binds.clone(),
                    unit,
                }),
                Err(diagnostic) => walked.diagnostics.push(diagnostic),
            }
        }
        walked.units[index].imports = imports;
    }
    Ok(walked)
}

/// The project root of an entry that is a regular `.az` file: its canonical
/// folder, with the canonical file of the entry.
fn entry_root(entry: &Path) -> Result<(PathBuf, PathBuf), Diagnostic> {
    let regular = entry.is_file() && entry.extension().is_some_and(|suffix| suffix == "az");
    let found = || -> Option<(PathBuf, PathBuf)> {
        if !regular {
            return None;
        }
        let file = fs::canonicalize(entry).ok()?;
        let root = file.parent()?.to_path_buf();
        Some((root, file))
    };
    found().ok_or_else(|| entry_refused(entry))
}

/// The diagnostic that refuses an entry ([`E_ENTRY`]): the path, what is
/// wrong with it, and the one form this version reads. It carries no
/// position: no source was read.
fn entry_refused(entry: &Path) -> Diagnostic {
    let path = shown(entry);
    let wrong = if entry.is_dir() {
        format!("`{path}` is a folder")
    } else if entry.exists() {
        format!("`{path}` has no suffix `{SUFFIX}`")
    } else {
        format!("`{path}` does not exist")
    };
    Diagnostic {
        code: E_ENTRY,
        file: entry.to_path_buf(),
        line: 1,
        column: 1,
        message: format!("{wrong}: the entry is not a regular `{SUFFIX}` file"),
        notes: vec![format!(
            "this version reads one `{SUFFIX}` file as its entry, as `azro build main{SUFFIX}`; a folder or a manifest is not read"
        )],
    }
}

/// The two candidates of an import path (R-D2): `<folder>/a/b/c.az`, then
/// `<folder>/a/b/c/lib.az`, the folder being that of the importing unit, so
/// that no other folder is searched (R-D4).
///
/// A segment that is not a plain name (`..`, `.`, an empty segment, or one
/// holding a separator) gives no candidate: such a path would leave the
/// folder (R-D3). The parser writes identifiers only; the check keeps the
/// rule true whatever it writes.
fn candidates(folder: &Path, segments: &[String]) -> Result<[PathBuf; 2], ()> {
    let mut file = folder.to_path_buf();
    for segment in segments {
        let plain = !segment.is_empty()
            && segment != "."
            && segment != ".."
            && !segment.contains(['/', '\\', ':']);
        if !plain {
            return Err(());
        }
        file.push(segment);
    }
    let mut first = file.clone().into_os_string();
    first.push(SUFFIX);
    Ok([PathBuf::from(first), file.join(LIBRARY_FILE)])
}

/// Which of the two candidates of an import path is a regular file. A
/// symbolic link counts as the file it names; whether its target stays in
/// the project root is read after (R-D3).
enum Located {
    /// Neither: the import is unresolved (R-R1).
    None,
    /// One of the two.
    One(PathBuf),
    /// Both: the first is taken and the second is named by a warning.
    Two { first: PathBuf, second: PathBuf },
}

fn locate(first: &Path, second: &Path) -> Located {
    match (first.is_file(), second.is_file()) {
        (false, false) => Located::None,
        (false, true) => Located::One(second.to_path_buf()),
        (true, false) => Located::One(first.to_path_buf()),
        (true, true) => Located::Two {
            first: first.to_path_buf(),
            second: second.to_path_buf(),
        },
    }
}

/// Resolves one import statement of the unit `path`: the index of the unit
/// it names, or its diagnostic. A file met for the first time becomes a
/// unit at the end of the walk's list; a file already met under another
/// module name is refused (R-R4).
fn resolve(
    walked: &mut Walked,
    files: &mut HashMap<PathBuf, usize>,
    folder: &Path,
    path: &Path,
    statement: &Statement,
) -> Result<usize, Diagnostic> {
    let root = &walked.root;
    let (line, column) = (statement.line, statement.column);
    let dotted = statement.dotted();
    let relative = |file: &Path| file.strip_prefix(root).map_or_else(|_| shown(file), shown);
    let [first, second] = candidates(folder, &statement.segments).map_err(|()| {
        escape(
            path,
            statement,
            format!(
                "`{dotted}` is not a path of the project: `..`, an absolute path and an empty segment are refused"
            ),
        )
    })?;
    let file = match locate(&first, &second) {
        Located::None => {
            return Err(Diagnostic {
                code: E_IMPORT_UNRESOLVED,
                file: path.to_path_buf(),
                line,
                column,
                message: format!("`{dotted}` names no file"),
                notes: vec![
                    format!("searched {}", relative(&first)),
                    format!("searched {}", relative(&second)),
                ],
            });
        }
        Located::One(file) => file,
        Located::Two { first, second } => {
            walked.diagnostics.push(Diagnostic {
                code: W_IMPORT_CANDIDATES,
                file: path.to_path_buf(),
                line,
                column,
                message: format!(
                    "`{dotted}` names two files: `{}` is taken",
                    relative(&first)
                ),
                notes: vec![format!("`{}` is not read", relative(&second))],
            });
            first
        }
    };
    // R-D3: the real path of the file must stay in the project root.
    let canonical = fs::canonicalize(&file)
        .ok()
        .filter(|file| file.starts_with(root));
    let path_of_unit = file.strip_prefix(root).ok();
    let (Some(canonical), Some(path_of_unit)) = (canonical, path_of_unit) else {
        return Err(escape(
            path,
            statement,
            format!(
                "`{dotted}` leaves the project root: `{}` resolves outside it",
                relative(&file)
            ),
        ));
    };
    let name = module_name_of(path_of_unit);
    let known = files.get(&canonical).copied();
    match known {
        Some(unit) if walked.units[unit].module_name == name => Ok(unit),
        Some(unit) => {
            let first = &walked.units[unit].module_name;
            Err(Diagnostic {
                code: E_MODULE_DUPLICATE,
                file: path.to_path_buf(),
                line,
                column,
                message: format!(
                    "`{dotted}` names the file of the unit `{first}` under a second module name"
                ),
                notes: vec![
                    format!("the module `{first}`"),
                    format!("the module `{name}`, the same file `{}`", relative(&file)),
                ],
            })
        }
        None => {
            let unit = walked.units.len();
            walked.units.push(WalkedUnit {
                path: path_of_unit.to_path_buf(),
                module_name: name,
                imports: Vec::new(),
            });
            files.insert(canonical, unit);
            Ok(unit)
        }
    }
}

/// The diagnostic of an import path that leaves the project root (R-D3), at
/// the position of its statement, with the notes of the rule: the path and
/// the importing file.
fn escape(path: &Path, statement: &Statement, message: String) -> Diagnostic {
    Diagnostic {
        code: E_IMPORT_ESCAPE,
        file: path.to_path_buf(),
        line: statement.line,
        column: statement.column,
        message,
        notes: vec![
            format!(
                "the path `{}` is read relative to the folder of its unit",
                statement.dotted()
            ),
            format!("imported by `{}`", shown(path)),
        ],
    }
}

/// The module name of a unit path: the path without its suffix, `/`
/// between its folders.
fn module_name_of(path: &Path) -> String {
    let shown = shown(path);
    shown.strip_suffix(SUFFIX).unwrap_or(&shown).to_owned()
}

/// Whether an import statement names a built-in module (AZ-0306): a path of
/// one name the native path knows, `math` or `list`, in either form. A
/// built-in module is not a unit of the program: the walk reads no
/// candidate for the statement, gives no diagnostic, binds no name and
/// makes no unit, even when a file of that name stands in the project.
fn known_module(path: &[String]) -> bool {
    path.len() == 1 && azro_verify_pipeline::is_known_module(&path[0])
}

/// Reads one unit: its import statements, the names its top-level
/// statements bind, and the positions of the functions named `module`. An
/// import of a built-in module is not read ([`known_module`]).
fn scan(module: &Module, source: &str) -> Scanned {
    let mut scanned = Scanned {
        statements: Vec::new(),
        bindings: Vec::new(),
        reserved: Vec::new(),
    };
    for statement in &module.stmts {
        if let StmtKind::Import { path, .. } | StmtKind::FromImport { path, .. } = &statement.node
            && known_module(path)
        {
            continue;
        }
        let location = offset_to_location(source, statement.span.start);
        let line = u32::try_from(location.line).unwrap_or(u32::MAX);
        let column = u32::try_from(location.column).unwrap_or(u32::MAX);
        let text = first_line(source, statement.span.start);
        let declaration = |name: &str, what: &'static str| Binding {
            name: name.to_owned(),
            line,
            column,
            is_import: false,
            what,
            text: text.clone(),
        };
        let import = |segments: &[String], kind, binds: String| {
            (
                Statement {
                    line,
                    column,
                    segments: segments.to_vec(),
                    kind,
                    binds: binds.clone(),
                },
                Binding {
                    name: binds,
                    line,
                    column,
                    is_import: true,
                    what: "binding",
                    text: text.clone(),
                },
            )
        };
        match &statement.node {
            StmtKind::Import { path, alias } => {
                let binds = alias
                    .clone()
                    .unwrap_or_else(|| path.last().cloned().unwrap_or_default());
                let (statement, binding) = import(path, ImportKind::Import, binds);
                scanned.statements.push(statement);
                scanned.bindings.push(binding);
            }
            StmtKind::FromImport { path, name, alias } => {
                let binds = alias.clone().unwrap_or_else(|| name.clone());
                let (statement, binding) = import(path, ImportKind::From, binds);
                scanned.statements.push(statement);
                scanned.bindings.push(binding);
            }
            StmtKind::FnDef(function) => {
                if function.name == RESERVED {
                    scanned.reserved.push((line, column));
                }
                scanned
                    .bindings
                    .push(declaration(&function.name, "function"));
            }
            StmtKind::ClassDef(class) => {
                scanned.bindings.push(declaration(&class.name, "class"));
            }
            StmtKind::Let { name, .. } => {
                scanned.bindings.push(declaration(name, "binding"));
            }
            StmtKind::Assign {
                target: AssignTarget::Name(name),
                ..
            } => {
                scanned.bindings.push(declaration(name, "binding"));
            }
            StmtKind::LetDestruct { pattern, .. } => {
                for name in destructured(pattern) {
                    scanned.bindings.push(declaration(name, "binding"));
                }
            }
            StmtKind::For { name, .. } => {
                scanned.bindings.push(declaration(name, "binding"));
            }
            _ => {}
        }
    }
    scanned
}

/// The first line of the statement that starts at `start`, as written.
fn first_line(source: &str, start: usize) -> String {
    source
        .get(start..)
        .and_then(|rest| rest.lines().next())
        .unwrap_or("")
        .trim_end()
        .to_owned()
}

/// The names a destructuring `let` binds.
fn destructured(pattern: &DestructPattern) -> Vec<&str> {
    match pattern {
        DestructPattern::List { names, rest } => names
            .iter()
            .map(String::as_str)
            .chain(rest.as_deref())
            .collect(),
        DestructPattern::Dict { entries, rest } => entries
            .iter()
            .map(|(_, name)| name.as_str())
            .chain(rest.as_deref())
            .collect(),
    }
}

/// One [`E_RESERVED_NAME`] per top-level function named `module` (R-V5) and
/// per top-level name that starts with [`RESERVED_PREFIX`] (R-IMP1), at the
/// position of the declaration. The prefix decides alone, whatever follows
/// it: a function of a unit named as the declaration of an imported
/// function would meet it, since a call is looked up by the name of its
/// callee; a class, a binding and the name an import binds are refused on
/// it as well, so that no top-level name of a unit is of that shape.
fn reserved_names(path: &Path, reserved: &[(u32, u32)], bindings: &[Binding]) -> Vec<Diagnostic> {
    let body = reserved.iter().map(|&(line, column)| Diagnostic {
        code: E_RESERVED_NAME,
        file: path.to_path_buf(),
        line,
        column,
        message: format!(
            "no function can be named `{RESERVED}`: the name is that of the body of a unit"
        ),
        notes: vec![format!("the name `{RESERVED}`")],
    });
    let prefixed = bindings
        .iter()
        .filter(|binding| binding.name.starts_with(RESERVED_PREFIX))
        .map(|binding| Diagnostic {
            code: E_RESERVED_NAME,
            file: path.to_path_buf(),
            line: binding.line,
            column: binding.column,
            message: format!(
                "no {} can be named `{}`: the name starts with `{RESERVED_PREFIX}`, the prefix of \
                 every declaration of an imported function",
                binding.what, binding.name
            ),
            notes: vec![format!(
                "a name of that shape would meet the declaration of an imported function, \
                 `{RESERVED_PREFIX}{MANGLED_REST}`: a call is looked up by the name of its callee, \
                 so the unit would hold two functions of one name"
            )],
        });
    body.chain(prefixed).collect()
}

/// One [`E_IMPORT_DUPLICATE`] per name bound twice in a unit (R-R3): by two
/// import statements, or by an import and a top-level declaration. Two
/// declarations of one name are not read here. The diagnostic is at the
/// second statement; its notes name both.
fn duplicate_bindings(path: &Path, bindings: &[Binding]) -> Vec<Diagnostic> {
    let mut imports: HashMap<&str, &Binding> = HashMap::new();
    let mut declarations: HashMap<&str, &Binding> = HashMap::new();
    let mut diagnostics = Vec::new();
    for binding in bindings {
        let name = binding.name.as_str();
        let earlier = if binding.is_import {
            // An import clashes with any earlier binding of the name.
            imports
                .get(name)
                .or_else(|| declarations.get(name))
                .copied()
        } else {
            // A declaration clashes with an import alone.
            imports.get(name).copied()
        };
        if let Some(earlier) = earlier {
            let what = if binding.is_import == earlier.is_import {
                "two imports bind"
            } else {
                "an import and a declaration bind"
            };
            diagnostics.push(Diagnostic {
                code: E_IMPORT_DUPLICATE,
                file: path.to_path_buf(),
                line: binding.line,
                column: binding.column,
                message: format!("{what} `{name}`"),
                notes: vec![earlier.at(path), binding.at(path)],
            });
        }
        let taken = if binding.is_import {
            &mut imports
        } else {
            &mut declarations
        };
        taken.entry(name).or_insert(binding);
    }
    diagnostics
}

/// One [`E_PARSE`] for a unit the lexer or the parser refuses, at the
/// position of the fault and with the text of the fault.
fn parse_error(path: &Path, error: &AzroError) -> Diagnostic {
    let text = match error {
        AzroError::Lex(error) => error.to_string(),
        AzroError::Parse(error) => error.to_string(),
        AzroError::Runtime(error) => error.to_string(),
    };
    let (line, column, message) = split_position(&text).unwrap_or((1, 1, text.as_str()));
    Diagnostic {
        code: E_PARSE,
        file: path.to_path_buf(),
        line,
        column,
        message: message.to_owned(),
        notes: Vec::new(),
    }
}

/// `2:5: expected …` gives `(2, 5, "expected …")`: the position the lexer
/// and the parser print at the head of their text, and the text without
/// it. Anything else gives `None`, and the caller keeps the whole text.
fn split_position(text: &str) -> Option<(u32, u32, &str)> {
    let (line, rest) = text.split_once(':')?;
    let (column, message) = rest.split_once(": ")?;
    Some((line.parse().ok()?, column.parse().ok()?, message))
}
