//! The driver over the units of a program (AZ-0307; the design of the
//! multi-file build): from one entry file, the units of the program are
//! discovered, gated, translated with the interfaces of their dependencies,
//! lowered each with its role into one object, and linked into one
//! executable.
//!
//! [`translate_program`] needs no LLVM. It assembles the pieces that each
//! know one step: the discovery ([`units::discover`]), the gate
//! ([`azro_verify_pipeline::verify_module_in_program`]), the translation of a unit
//! ([`azro_verify_pipeline::translate_unit`]) and the interface of a unit
//! ([`interface::interface_of`]). Every unit is handled in the order of the
//! discovery (R-D5): a dependency before the units that import it, the entry
//! last. Its file is read and parsed; a verified file goes through the gate
//! exactly once, and a file the gate refuses refuses the program: the report
//! is kept in the error for the command to print, and no unit after it is
//! translated. The proof evidence is erased, then the unit is translated
//! with an [`Imports`] built from the units translated before it: for each
//! of its import statements, the name it binds and the interface of the unit
//! it resolves to. The entry alone is the entry of its `Imports`, and its
//! module body calls the body of every other unit, in the order of the
//! discovery. The interface of a unit that is not the entry
//! ([`TranslatedUnit::interface`]) is what its importers read; the entry has
//! none. A local of a function of a unit that hides a module binding of the
//! unit is admitted with a warning (the choice 19 of the multi-file build),
//! which joins the warnings of the discovery.
//!
//! [`compile_program`], behind the `llvm23-1` feature, lowers each unit with
//! its role ([`lower::UnitRole`]) into one object of `<out-dir>/obj/`, as
//! [`compile_slice_with_releases`] emits the object of one module, and links
//! the objects into one executable, the entry last.
//! [`compile_program_with_jobs`] lowers the units with several threads at
//! once, each exactly as `compile_program` lowers it (AZ-0122): the lowering
//! of a unit depends on no other unit.

use std::borrow::Cow;
use std::fmt;
use std::path::{Path, PathBuf};
#[cfg(feature = "llvm23-1")]
use std::sync::OnceLock;
#[cfg(feature = "llvm23-1")]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use azro_ast::Module as Ast;
use azro_verify_pipeline::{
    Edition, FileReport, Imports, TranslateError, TranslatedModule, translate_unit,
    translate_unit_admitted, verify_module_in_program,
};

use crate::interface::{Interface, interface_of};
use crate::units::{self, E_ENTRY, ImportKind, Program, Unit};
#[cfg(feature = "llvm23-1")]
use crate::{CodegenError, CompileOptions, compile, link, lower};

/// A unit of the program after its translation.
#[derive(Debug)]
pub struct TranslatedUnit {
    /// The file of the unit, relative to [`TranslatedProgram::root`].
    pub path: PathBuf,
    /// The name of the unit: its path without the suffix `.az`, `/` between
    /// its folders. The name of its module in its Typed IR.
    pub module_name: String,
    /// The translation of the unit: its Typed IR, the publication of each of
    /// its `mem explicit` functions and the names its `export` statements
    /// mark.
    pub translated: TranslatedModule,
    /// The interface of the unit, what its importers read ([`interface_of`]).
    /// `None` for the entry, which no unit imports.
    pub interface: Option<Interface>,
}

/// The units of a program, translated in the order of the build.
#[derive(Debug)]
pub struct TranslatedProgram {
    /// The project root: the folder of the entry. Every
    /// [`TranslatedUnit::path`] and the file of every warning are relative
    /// to it.
    pub root: PathBuf,
    /// The units in the order of the build (R-D5): a unit comes after every
    /// unit it imports, and the entry is last.
    pub units: Vec<TranslatedUnit>,
    /// The warnings of the program, sorted by (file, line, column): those of
    /// the discovery and those on the locals of the units that hide a module
    /// binding of their unit. The program is translated despite them; a
    /// command prints them.
    pub warnings: Vec<units::Diagnostic>,
}

/// Why a program is refused. Every case names the file it is about as a
/// diagnostic writes a unit: its path under the root of the program, the
/// entry included (B-48).
pub enum ProgramError {
    /// The discovery refuses the program: every diagnostic of the discovery,
    /// sorted by (file, line, column). Their files are relative to the
    /// folder of the entry, as the discovery writes them.
    Discovery(Vec<units::Diagnostic>),
    /// A unit cannot be read as UTF-8 text, or cannot be parsed: the message
    /// of the file system, of the lexer or of the parser.
    Source {
        /// The file of the unit.
        file: PathBuf,
        /// What is wrong.
        message: String,
    },
    /// The gate refuses a verified unit ([`verify_module`]): the report of
    /// the gate is kept for the command to print, as it prints the report of
    /// an entry it refuses.
    Gate {
        /// The file of the unit.
        file: PathBuf,
        /// The report of the gate on the unit, boxed: the report is large,
        /// and the error travels through every return of the driver.
        report: Box<FileReport>,
    },
    /// The translation refuses a unit: a construct outside the subset
    /// ([`TranslateError::Outside`], whose diagnostics carry their position)
    /// or a `mem explicit` function the ownership analysis refuses
    /// ([`TranslateError::Ownership`]).
    Translate {
        /// The file of the unit.
        file: PathBuf,
        /// The refusal of the translation.
        error: TranslateError,
    },
    /// The interface of a unit cannot be read from its Typed IR: an error of
    /// the compiler ([`interface_of`]).
    Interface {
        /// The file of the unit.
        file: PathBuf,
        /// What is wrong.
        message: String,
    },
}

impl fmt::Debug for ProgramError {
    /// The case, the file of its unit, and the message, the diagnostics or
    /// the lines of the report.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Discovery(diagnostics) => f.debug_tuple("Discovery").field(diagnostics).finish(),
            Self::Source { file, message } => f
                .debug_struct("Source")
                .field("file", file)
                .field("message", message)
                .finish(),
            Self::Gate { file, report } => f
                .debug_struct("Gate")
                .field("file", file)
                .field("report", &report.describe())
                .finish(),
            Self::Translate { file, error } => f
                .debug_struct("Translate")
                .field("file", file)
                .field("error", error)
                .finish(),
            Self::Interface { file, message } => f
                .debug_struct("Interface")
                .field("file", file)
                .field("message", message)
                .finish(),
        }
    }
}

impl fmt::Display for ProgramError {
    /// The diagnostics of the discovery as the discovery writes them; a
    /// diagnostic of the translation the same way, through the `Display` of
    /// the diagnostic, after the file of its unit; the lines of the gate
    /// after that file, indented by two spaces. A unit is spelled as the
    /// discovery spells it, `/` between its folders on every platform
    /// ([`units::shown`]).
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Discovery(diagnostics) => {
                for (index, diagnostic) in diagnostics.iter().enumerate() {
                    if index > 0 {
                        writeln!(f)?;
                    }
                    write!(f, "{diagnostic}")?;
                }
                Ok(())
            }
            Self::Source { file, message } => write!(
                f,
                "`{}`: the unit cannot be read or parsed: {message}",
                units::shown(file)
            ),
            Self::Gate { file, report } => {
                write!(
                    f,
                    "`{}`: a verified file that the verification refuses ({})",
                    units::shown(file),
                    reason(report)
                )?;
                for line in report.describe() {
                    write!(f, "\n  {file}: {line}", file = units::shown(file))?;
                }
                Ok(())
            }
            Self::Translate {
                file,
                error: TranslateError::Outside(diagnostics),
            } => {
                for (index, diagnostic) in diagnostics.iter().enumerate() {
                    if index > 0 {
                        writeln!(f)?;
                    }
                    write!(f, "{}:{diagnostic}", units::shown(file))?;
                }
                Ok(())
            }
            Self::Translate {
                file,
                error: TranslateError::Ownership(refusal),
            } => write!(f, "{}", refusal.render(&units::shown(file))),
            Self::Interface { file, message } => write!(
                f,
                "`{}`: the interface of the unit cannot be read: {message}",
                units::shown(file)
            ),
        }
    }
}

impl std::error::Error for ProgramError {}

/// Why the gate refuses a verified unit: a required obligation is not proved,
/// or the translation reports a construct outside the verified fragment. The
/// answer the commands agree on.
fn reason(report: &FileReport) -> &'static str {
    if report.diagnostics.is_empty() {
        "a required obligation is not proved"
    } else {
        "a required obligation is not proved or the translation reports a construct outside the verified fragment"
    }
}

/// Whether the gate refuses a verified unit: the report admits no artifact
/// for the file, or holds a diagnostic of the translation.
fn refused(report: &FileReport) -> bool {
    !report.artifact_permitted || !report.diagnostics.is_empty()
}

/// Translates the program whose entry is the file `entry`: the units are
/// discovered from the entry ([`units::discover`]) and translated in the
/// order of the discovery, as the module describes. A file is read from
/// disk; a verified file goes through the gate here, exactly once, under the
/// edition the commands open.
///
/// # Errors
///
/// [`ProgramError::Discovery`] when the discovery refuses the program: no
/// unit is translated. Then, for the first unit the driver refuses in the
/// order of the build, [`ProgramError::Source`] when its file cannot be read
/// or parsed, [`ProgramError::Gate`] when the gate refuses it,
/// [`ProgramError::Translate`] when its translation refuses it and
/// [`ProgramError::Interface`] when its interface cannot be read.
pub fn translate_program(entry: &Path) -> Result<TranslatedProgram, ProgramError> {
    translate(entry, None)
}

/// [`translate_program`] for a command that holds the entry as it read it
/// (`azroc build`, `azroc run`), so that the entry goes through the gate
/// exactly once: `module` is the entry as the command parsed it, `source`
/// the text it was parsed from and `gate` the answer of the gate on it when
/// the command ran the gate ([`verify_module`]); without a report, a
/// verified entry goes through the gate inside its translation, as
/// [`translate_program`] runs it. The other units of the program are read,
/// gated and translated as [`translate_program`] does.
///
/// An entry the discovery refuses as a file ([`units::E_ENTRY`]: absent, a
/// folder, or without the suffix `.az`) is the program of one unit: the text
/// the command holds, which can import no unit. Any other refusal of the
/// discovery is [`ProgramError::Discovery`].
///
/// # Errors
///
/// As [`translate_program`]. The entry is named in an error as every unit
/// is: by its path under the root of the program, its name alone.
pub fn translate_program_admitted(
    entry: &Path,
    source: &str,
    module: &Ast,
    gate: Option<&FileReport>,
) -> Result<TranslatedProgram, ProgramError> {
    translate(
        entry,
        Some(Given {
            source,
            module,
            gate,
        }),
    )
}

/// The entry as the caller of [`translate_program_admitted`] holds it.
struct Given<'a> {
    /// The text of the entry.
    source: &'a str,
    /// The entry as it was parsed.
    module: &'a Ast,
    /// The answer of the gate on the entry when the caller ran it.
    gate: Option<&'a FileReport>,
}

/// Translates the program of `entry`, whose entry the caller may hold in
/// `given`.
fn translate(entry: &Path, given: Option<Given<'_>>) -> Result<TranslatedProgram, ProgramError> {
    let discovered = match units::discover(entry) {
        Ok(program) => Some(program),
        // The caller holds the text of an entry that is no file of a folder:
        // the program is that one unit.
        Err(diagnostics) if given.is_some() && entry_alone(&diagnostics) => None,
        Err(diagnostics) => return Err(ProgramError::Discovery(diagnostics)),
    };
    let one_unit = one_unit(entry);
    let program = discovered.as_ref().unwrap_or(&one_unit);
    translate_discovered(program, given.as_ref())
}

/// Whether `diagnostics` is the refusal of the entry alone ([`E_ENTRY`]),
/// the one answer of the discovery that names no unit.
fn entry_alone(diagnostics: &[units::Diagnostic]) -> bool {
    matches!(diagnostics, [diagnostic] if diagnostic.code == E_ENTRY)
}

/// The program of one unit: the entry `entry`, which imports no unit. The
/// root is the folder of the entry as it was given.
fn one_unit(entry: &Path) -> Program {
    let path = PathBuf::from(entry.file_name().unwrap_or_default());
    let name = path.to_string_lossy();
    let module_name = name.strip_suffix(".az").unwrap_or(&name).to_owned();
    Program {
        root: entry.parent().unwrap_or(Path::new("")).to_path_buf(),
        units: vec![Unit {
            path,
            module_name,
            imports: Vec::new(),
        }],
        warnings: Vec::new(),
    }
}

/// Translates every unit of `program` in its order, then gathers the
/// warnings of the program: those of the discovery and those on the locals of
/// the units that hide a module binding of their unit, sorted together.
/// `given` is the entry as the caller holds it, when it does; the entry is
/// read from the root of the program when it does not.
fn translate_discovered(
    program: &Program,
    given: Option<&Given<'_>>,
) -> Result<TranslatedProgram, ProgramError> {
    let mut units: Vec<TranslatedUnit> = Vec::with_capacity(program.units.len());
    let mut warnings = program.warnings.clone();
    for (index, unit) in program.units.iter().enumerate() {
        let is_entry = index + 1 == program.units.len();
        let imports = imports_of(&units, unit, is_entry);
        // The file of the unit on disk, and its name in an error: its path
        // under the root of the program, as the discovery writes a unit.
        let file = program.root.join(&unit.path);
        let named = unit.path.clone();
        let refused = |error| ProgramError::Translate {
            file: named.clone(),
            error,
        };
        let given = given.filter(|_| is_entry);
        // The text of the unit and its module: the entry as the caller holds
        // it, or the file of the unit, read and parsed here.
        let (source, module) = match given {
            Some(Given { source, module, .. }) => (Cow::Borrowed(*source), Cow::Borrowed(*module)),
            None => {
                let (source, module) = read_unit(&file, &named)?;
                (Cow::Owned(source), Cow::Owned(module))
            }
        };
        let translated = match given {
            // The gate ran on the entry: its report goes to the translation,
            // which runs no gate.
            Some(Given {
                gate: Some(report), ..
            }) => translate_unit_admitted(&module, &unit.module_name, &source, &imports, report)
                .map_err(refused),
            // Without the report of a gate, the entry goes through the gate
            // inside its translation, as before: the routes that hold no
            // report keep the refusal of the translation.
            Some(Given { gate: None, .. }) => {
                translate_unit(&module, &unit.module_name, &source, &imports).map_err(refused)
            }
            None => gate_and_translate(&module, &unit.module_name, &source, &imports, &named),
        }?;
        let interface = if is_entry {
            None
        } else {
            Some(
                interface_of(
                    &translated.module,
                    &translated.exports,
                    &translated.annotations,
                )
                .map_err(|message| ProgramError::Interface {
                    file: named.clone(),
                    message,
                })?,
            )
        };
        units.push(TranslatedUnit {
            path: unit.path.clone(),
            module_name: unit.module_name.clone(),
            translated,
            interface,
        });
        // The locals of the unit that hide a module binding of the unit are
        // admitted with a warning (the choice 19 of the multi-file build),
        // which joins the warnings of the discovery.
        warnings.extend(hidden_module_diagnostics(
            &imports, &module, &source, &unit.path,
        ));
    }
    Ok(TranslatedProgram {
        root: program.root.clone(),
        units,
        warnings: sorted(warnings),
    })
}

/// The warnings by (file, line, column), as the discovery orders its own
/// (R-R5); two at one position keep the order in which they joined.
fn sorted(mut diagnostics: Vec<units::Diagnostic>) -> Vec<units::Diagnostic> {
    diagnostics.sort_by(|first, second| {
        (&first.file, first.line, first.column).cmp(&(&second.file, second.line, second.column))
    });
    diagnostics
}

/// The diagnostics on the locals of the functions of the unit that hide a
/// module binding of the unit (the choice 19 of the multi-file build): the
/// warnings of its translation ([`Imports::hidden_module_warnings`]) at the
/// boundary of the driver, each with the file of the unit, as a diagnostic of
/// the discovery is written. Nothing is refused: the local wins in its scope,
/// the program is translated as before, and a command prints them with the
/// warnings of the discovery. The type of the warning is the pipeline's
/// alone: its fields are read here, its code included.
fn hidden_module_diagnostics(
    imports: &Imports,
    module: &Ast,
    source: &str,
    file: &Path,
) -> Vec<units::Diagnostic> {
    imports
        .hidden_module_warnings(module, source)
        .into_iter()
        .map(|warning| units::Diagnostic {
            code: warning.code,
            file: file.to_path_buf(),
            line: warning.line,
            column: warning.column,
            message: warning.message,
            notes: warning.notes,
        })
        .collect()
}

/// Reads the file of a unit as UTF-8 text and parses it: what the driver
/// holds of a unit it reads, as the caller of [`translate_program_admitted`]
/// holds the entry it gives. `file` is read; `named` is the path of the unit
/// under the root of the program, which an error names it by, as every error
/// of the driver does.
///
/// # Errors
///
/// [`ProgramError::Source`] when the file cannot be read as UTF-8 text or
/// cannot be parsed.
fn read_unit(file: &Path, named: &Path) -> Result<(String, Ast), ProgramError> {
    let source = std::fs::read_to_string(file).map_err(|error| ProgramError::Source {
        file: named.to_path_buf(),
        message: format!("the unit cannot be read as UTF-8 text: {error}"),
    })?;
    let module = azro_parser::parse(&source).map_err(|error| ProgramError::Source {
        file: named.to_path_buf(),
        message: error.to_string(),
    })?;
    Ok((source, module))
}

/// Gates a verified unit with the units it imports, then translates it, as
/// the driver does of every unit it reads once its file is read and parsed:
/// the gate runs here, exactly once, before anything is erased or
/// translated, with the [`Imports`] the driver resolved for the unit
/// (AZ-0313), and the translation takes the report of the gate.
fn gate_and_translate(
    module: &Ast,
    name: &str,
    source: &str,
    imports: &Imports,
    file: &Path,
) -> Result<TranslatedModule, ProgramError> {
    if !module.verification().is_verified {
        return translate_unit(module, name, source, imports).map_err(|error| {
            ProgramError::Translate {
                file: file.to_path_buf(),
                error,
            }
        });
    }
    // The gate, before anything is erased or translated: the edition the
    // commands verify under decides here too.
    let report = verify_module_in_program(module, &Edition::open_default(), source, imports);
    if refused(&report) {
        return Err(ProgramError::Gate {
            file: file.to_path_buf(),
            report: Box::new(report),
        });
    }
    translate_unit_admitted(module, name, source, imports, &report).map_err(|error| {
        ProgramError::Translate {
            file: file.to_path_buf(),
            error,
        }
    })
}

/// What the unit `unit` imports, as its translation reads it: built from the
/// units translated before it, which every unit it imports is among (the
/// order of the discovery). For each of its import statements the name it
/// binds and the interface of the unit the statement resolves to, in
/// [`Imports::modules`] for an `import` and in [`Imports::names`] for a
/// `from`. The entry alone is the entry of the program, and its module body
/// calls the body of every other unit, in the order of the discovery.
fn imports_of(before: &[TranslatedUnit], unit: &Unit, entry: bool) -> Imports {
    let mut imports = Imports::none();
    imports.entry = entry;
    for import in &unit.imports {
        let dependency = &before[import.unit];
        let interface = dependency
            .interface
            .as_ref()
            .expect("a unit before the entry has an interface");
        let interface = as_imported(interface);
        let bindings = if import.kind == ImportKind::Import {
            &mut imports.modules
        } else {
            &mut imports.names
        };
        bindings.insert(import.binds.clone(), interface);
    }
    if entry {
        imports.bodies = before.iter().map(|unit| unit.module_name.clone()).collect();
    }
    imports
}

/// The interface of a unit in the type its importers read
/// ([`azro_verify_pipeline::Interface`]): the same entries, the declared
/// collection of a result included.
fn as_imported(interface: &Interface) -> azro_verify_pipeline::Interface {
    azro_verify_pipeline::Interface {
        module_name: interface.module_name.clone(),
        entries: interface
            .entries
            .iter()
            .map(|entry| azro_verify_pipeline::Entry {
                name: entry.name.clone(),
                params: entry.params.clone(),
                result: entry.result.clone(),
                declared: entry.declared,
            })
            .collect(),
    }
}

/// The folder of the objects and of the textual IR files of the units, under
/// the output folder of the compilation of a program.
#[cfg(feature = "llvm23-1")]
const OBJECTS_FOLDER: &str = "obj";

/// What the compilation of a program produces ([`compile_program`]).
#[cfg(feature = "llvm23-1")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledProgram {
    /// The object of each unit, in the order of the build: the entry last.
    /// `<out-dir>/obj/<n>-<unit>.o` for the unit at `n` in that order.
    pub objects: Vec<PathBuf>,
    /// The executable of the program.
    pub executable: PathBuf,
}

/// A failure of [`compile_program`].
#[cfg(feature = "llvm23-1")]
#[derive(Debug)]
pub enum ProgramCodegenError {
    /// The lowering or LLVM refuses a unit: the file of the unit, relative
    /// to the root of the program, and the refusal.
    Codegen {
        /// The file of the unit.
        unit: PathBuf,
        /// The refusal of the lowering or of LLVM.
        error: CodegenError,
    },
    /// The link of the objects fails.
    Link(crate::link::LinkError),
}

#[cfg(feature = "llvm23-1")]
impl fmt::Display for ProgramCodegenError {
    /// The unit spelled as the discovery spells it, `/` between its folders
    /// on every platform ([`units::shown`]), then the refusal.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Codegen { unit, error } => {
                write!(f, "the unit `{}`: {error}", units::shown(unit))
            }
            Self::Link(error) => write!(f, "{error}"),
        }
    }
}

#[cfg(feature = "llvm23-1")]
impl std::error::Error for ProgramCodegenError {}

/// Compiles a translated program into one executable: one object per unit,
/// in the order of the build, then the link. Each unit is lowered with its
/// role ([`lower::UnitRole`]: the entry is the entry of the program, and the
/// exports of any other unit are the names its `export` statements mark) and
/// emitted as [`compile_slice_with_releases`] emits one module: the pipeline
/// of `options`, the verification of the LLVM IR before and after it, and
/// the two textual IR files and the object under
/// `<out-dir>/obj/<n>-<unit>`, `<n>` the index of the unit in the order of
/// the build and `<unit>` its module name with `/` written `_`. The index
/// keeps the stems of two units apart. Then the objects are linked with the
/// runtime static library `runtime_staticlib` into `output`, the entry
/// last, as [`link_executables`] links them.
///
/// The units are lowered one after the other: this is
/// [`compile_program_with_jobs`] with one job.
///
/// `options.out_dir` is the folder of the work files and `options.stem` is
/// not read: the stems of the units follow their names.
///
/// # Errors
///
/// [`ProgramCodegenError::Codegen`] when the lowering or LLVM refuses a
/// unit, naming it; [`ProgramCodegenError::Link`] when the link fails. The
/// files of the units that were emitted stay in `<out-dir>/obj/`.
///
/// [`link_executables`]: crate::link::link_executables
#[cfg(feature = "llvm23-1")]
pub fn compile_program(
    program: &TranslatedProgram,
    options: &CompileOptions,
    runtime_staticlib: impl AsRef<Path>,
    output: impl AsRef<Path>,
) -> Result<CompiledProgram, ProgramCodegenError> {
    compile_program_with_jobs(program, options, runtime_staticlib, output, 1)
}

/// [`compile_program`] with at most `jobs` threads lowering the units at a
/// time (AZ-0122). The lowering of a unit depends on no other unit: its
/// Typed IR is translated, a call of a function of another unit is an
/// external declaration, and each lowering creates its own LLVM `Context`.
/// So the units may be lowered at once, and the result is the result of one
/// thread: the same objects, under the same stems, linked in the order of
/// the build.
///
/// `jobs` is the greatest number of threads lowering a unit at a time. One
/// is [`compile_program`], the units one after the other; zero means the
/// parallelism available ([`std::thread::available_parallelism`]). Above
/// one, the units are taken from one queue, in the order of the build, by at
/// most `jobs` threads, never more than there are units, and every thread
/// lowers its unit exactly as the sequential path does. A unit is never
/// lowered twice, and no thread outlives the call.
///
/// When a unit fails, no unit that is not started yet is lowered: the
/// threads that started a unit finish it, and the refusal of the unit of the
/// lowest index is returned, as the sequential path returns the refusal of
/// the first unit it meets. The objects of the units emitted stay in
/// `<out-dir>/obj/`, and nothing is linked.
///
/// # Errors
///
/// As [`compile_program`]: [`ProgramCodegenError::Codegen`] when the
/// lowering or LLVM refuses a unit, naming the unit of the lowest index
/// among those refused; [`ProgramCodegenError::Link`] when the link fails.
#[cfg(feature = "llvm23-1")]
pub fn compile_program_with_jobs(
    program: &TranslatedProgram,
    options: &CompileOptions,
    runtime_staticlib: impl AsRef<Path>,
    output: impl AsRef<Path>,
    jobs: usize,
) -> Result<CompiledProgram, ProgramCodegenError> {
    let objects_dir = options.out_dir.join(OBJECTS_FOLDER);
    let units = &program.units;
    let jobs = if jobs == 0 {
        std::thread::available_parallelism().map_or(1, usize::from)
    } else {
        jobs
    };
    // One job, or one unit to lower: the sequential path, without a thread.
    let objects = if jobs == 1 || units.len() <= 1 {
        let mut objects = Vec::with_capacity(units.len());
        for (index, unit) in units.iter().enumerate() {
            objects.push(lower_unit(unit, index, units.len(), options, &objects_dir)?);
        }
        objects
    } else {
        lower_units_in_parallel(units, options, &objects_dir, jobs)?
    };
    let output = output.as_ref();
    link::link_executables(&objects, runtime_staticlib, output)
        .map_err(ProgramCodegenError::Link)?;
    Ok(CompiledProgram {
        objects,
        executable: output.to_path_buf(),
    })
}

/// Lowers every unit of `units` with at most `jobs` threads. The units are
/// taken from one queue in the order of the build: a thread takes the next
/// unit, lowers it as [`lower_unit`] does, with its own LLVM `Context`, and
/// writes the outcome into the slot of the unit, until the queue is empty or
/// a unit failed. So each index is handed out once, the threads that started
/// a unit finish it, and no unit is started after a failure. The threads are
/// joined before the answer: the objects in the order of the build, or the
/// refusal of the unit of the lowest index.
#[cfg(feature = "llvm23-1")]
fn lower_units_in_parallel(
    units: &[TranslatedUnit],
    options: &CompileOptions,
    objects_dir: &Path,
    jobs: usize,
) -> Result<Vec<PathBuf>, ProgramCodegenError> {
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let slots: Vec<OnceLock<Result<PathBuf, ProgramCodegenError>>> =
        units.iter().map(|_| OnceLock::new()).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs.min(units.len()) {
            scope.spawn(|| {
                loop {
                    // The relaxed orders suffice: a thread reads the slots and
                    // the failure only once every thread is joined.
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(unit) = units.get(index) else {
                        break;
                    };
                    let result = lower_unit(unit, index, units.len(), options, objects_dir);
                    if result.is_err() {
                        failed.store(true, Ordering::Relaxed);
                    }
                    // The index was handed out to this thread alone.
                    let _ = slots[index].set(result);
                }
            });
        }
    });
    let mut objects = Vec::with_capacity(units.len());
    for slot in slots {
        match slot.into_inner() {
            Some(Ok(object)) => objects.push(object),
            // The first refusal met in the order of the build is the refusal
            // of the lowest index.
            Some(Err(error)) => return Err(error),
            // A unit no thread started: a unit before it failed.
            None => {}
        }
    }
    Ok(objects)
}

/// Lowers the unit at `index` among `count` units as [`compile_program`]
/// lowers every unit, on either path: with its role (the entry is the last
/// unit), under the stem of its index, into the folder `objects_dir`, as
/// `compile_unit_observed` emits one module. Returns the path of its object.
#[cfg(feature = "llvm23-1")]
fn lower_unit(
    unit: &TranslatedUnit,
    index: usize,
    count: usize,
    options: &CompileOptions,
    objects_dir: &Path,
) -> Result<PathBuf, ProgramCodegenError> {
    let role = lower::UnitRole {
        entry: index + 1 == count,
        exports: unit.translated.exports.clone(),
    };
    let unit_options = CompileOptions {
        optimization: options.optimization,
        out_dir: objects_dir.to_path_buf(),
        stem: stem_of(index, &unit.module_name),
        target_triple: options.target_triple.clone(),
    };
    compile::compile_unit_observed(
        &unit.translated.module,
        &unit.translated.explicit,
        &role,
        &unit_options,
        &mut |_, _| {},
    )
    .map(|compiled| compiled.object_path)
    .map_err(|error| ProgramCodegenError::Codegen {
        unit: unit.path.clone(),
        error,
    })
}

/// The stem of the files of the unit at `index`: the index, then its module
/// name with `/` written `_` and every character outside the ASCII letters,
/// the digits, `_` and `-` written `_`, so that the stem is a plain name.
/// The index keeps two units whose names differ by such a character apart.
#[cfg(feature = "llvm23-1")]
fn stem_of(index: usize, module_name: &str) -> String {
    let name: String = module_name
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || character == '_' || character == '-' {
                character
            } else {
                '_'
            }
        })
        .collect();
    format!("{index}-{name}")
}
