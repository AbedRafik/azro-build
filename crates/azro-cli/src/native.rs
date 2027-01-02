//! The native entry of `azroc` (slice R1): [`build`] compiles a file to a
//! native executable, and [`run_file`] is the route of `azroc run` and of
//! `azro run`: the file is parsed (a contract clause that requires the
//! directive `@verify` is the error E-VFY-DIRECTIVE, decision D0023), a
//! verified file is verified before anything runs or is built (D0022 and
//! D0026: a file the verification refuses is neither executed nor built, and
//! the report of its findings is printed), then every file the gate admits
//! goes to the native entry with the report of that verification, so that the
//! file is verified once. An entry that imports a unit of a file is the one
//! exception (AZ-0319): the gate of a file alone refuses its import, so the
//! commands hand the entry to the native entry WITHOUT a report, and the
//! driver over the units gates it once, with the units it imports, refusing
//! it as the commands refuse a file. Then [`run_file`] compiles the file to
//! a temporary executable, runs it and removes it, and [`build`] writes the
//! executable; a refusal leaves nothing of the command under the temporary
//! folder of the process. A file outside the subset the native entry
//! translates is refused, with
//! the construct and its position; the interpreter is never a route (slice
//! R5). Every entry the
//! gate admits is a program ([`azro_codegen::program`], AZ-0307): a file
//! without an import of a file is a program of one unit, and the units an
//! entry imports are discovered, gated once each and translated with the
//! interfaces of their dependencies before each is lowered into one object;
//! the objects are linked into the one executable. A function declared
//! `mem explicit` goes through the publication of the ownership analysis
//! (AZ-0145): the native entry translates the file with the analysis, refuses
//! a function the analysis refuses with every diagnostic and its position,
//! and lowers the releases as their plan says. Without the feature `llvm23-1`
//! every build and every run is refused by [`LLVM_NOT_COMPILED_IN`] and
//! nothing runs.
//!
//! `check` and `verify` answer every file the gate admits with the static
//! answer of `run` ([`static_answer`], the decision (536)): the translation
//! for the native entry, then the verifier of the Typed IR, short of codegen
//! and execution. A refusal is the refusal of `run`, and it needs no LLVM: the
//! two commands refuse a file by name in a build without it too.

use std::path::{Path, PathBuf};
#[cfg(feature = "llvm23-1")]
use std::time::{SystemTime, UNIX_EPOCH};

use crate::report::{self, Failure};
use azro_ast::Module;
use azro_verify_pipeline::{FileReport, OwnershipRefusal, TranslateError, TranslatedModule};

/// The refusal of a build or of a run asked of an `azroc` built without LLVM.
pub const LLVM_NOT_COMPILED_IN: &str =
    "LLVM support is not compiled in: rebuild azroc with the cargo feature `llvm23-1`";

/// The step that needs LLVM, or its refusal without it: nothing is built and
/// nothing runs.
#[cfg(not(feature = "llvm23-1"))]
fn not_compiled_in() -> Failure {
    Failure::new(LLVM_NOT_COMPILED_IN).with_next_step("rebuild with `--features llvm23-1`")
}

/// Read a source file as written: the lexer and the parser receive the text
/// of the file, whatever files lie in its directory.
pub fn read_source(path: &Path) -> Result<String, Failure> {
    azro_pkg::read_source_file_bounded(path)
        .map_err(|message| report::unreadable_file(report::FileRefusal::of_path(path), &message))
}

/// Parses a file for `run`, `check` and `verify`, and reports the error
/// E-VFY-DIRECTIVE (decision D0023): a `requires` or `ensures` clause of a
/// file that carries no `@verify` directive. The directive is what applies
/// the verification to the entire file, so the clause requires it. `lex` and
/// `ast` do not come here: they show such a file. `program` names the program
/// and `command` the command of the next step of a syntax error.
pub fn parse_for_verification(
    src: &str,
    path: &Path,
    program: &str,
    command: &str,
) -> Result<Module, Failure> {
    let module = azro_parser::parse(src)
        .map_err(|error| report::syntax_error_as(program, path, src, &error, command))?;
    let Some(azro_ast::VerificationCause::Contract {
        fn_name,
        clause,
        clause_span,
        ..
    }) = module.clause_without_directive()
    else {
        return Ok(module);
    };
    let (article, clause) = match clause {
        azro_ast::ContractKind::Requires => ("a", "requires"),
        azro_ast::ContractKind::Ensures => ("an", "ensures"),
        // The query reports a `requires` or an `ensures` clause only.
        azro_ast::ContractKind::UnsafeContract => ("an", "unsafe contract"),
    };
    Err(report::clause_without_directive(
        path,
        src,
        azro_diagnostics::offset_to_location(src, clause_span.start),
        clause.chars().count(),
        article,
        clause,
        &fn_name,
    ))
}

/// The verification pipeline on one parsed file, under the single Full
/// edition. The source is the text the module was parsed from: the spans of
/// the AST are byte offsets in it.
pub fn verify_parsed(module: &Module, src: &str) -> FileReport {
    let edition = azro_analysis::Edition::open_default();
    azro_verify_pipeline::verify_module(module, &edition, src)
}

/// Why the verification refuses a verified file: a required obligation is
/// not PROVEN, or the translation reports a construct outside the verified
/// fragment. A translation diagnostic refuses the file by itself, even
/// when every translated obligation is PROVEN.
pub fn reason(report: &FileReport) -> &'static str {
    if report.diagnostics.is_empty() {
        "a required obligation is not proved"
    } else {
        "a required obligation is not proved or the translation reports a construct outside the verified fragment"
    }
}

/// Whether the verification refuses a verified file (decisions D0022 and
/// D0026). `run`, `check`, `verify` and `build` agree on this answer.
pub fn refused(report: &FileReport) -> bool {
    report.is_verified() && (!report.artifact_permitted || !report.diagnostics.is_empty())
}

/// The error of `run`, `check` and `build` on a verified file that the
/// verification refuses. `consequence` ends the message: what the command
/// refuses. The report of the pipeline is printed before it. `path` is the
/// file as a diagnostic names it ([`under_root`] for the entry,
/// `azro_codegen::units::shown` for a unit): the report writes a `Path` as
/// it stands, so it is handed the name already spelled.
pub fn refusal(path: &str, report: &FileReport, consequence: &str) -> Failure {
    report::verification_refused(Path::new(path), reason(report), consequence)
}

/// The file of the entry `entry` as a diagnostic of a command names it: its
/// path under the root of its program, which is the folder of the entry, so
/// its name alone; a diagnostic of the discovery names the entry the same
/// way. A file name holds no folder separator on any platform, so the name
/// is the spelling of the discovery (`azro_codegen::units::shown`) as it
/// stands. An entry without a name is named as it was given.
pub fn under_root(entry: &Path) -> String {
    entry.file_name().map_or_else(
        || entry.display().to_string(),
        |name| name.to_string_lossy().into_owned(),
    )
}

/// A diagnostic of the translation of the unit `file`, as a command prints
/// it: the file, then what `azro_verify_pipeline::TranslationDiagnostic`
/// writes, the form of the discovery of the units of a program,
/// `line:column: error[CODE]: message` and its notes. `file` is the path of
/// the unit under the root of its program as a diagnostic spells it
/// (`azro_codegen::units::shown`), the entry by its name alone
/// ([`under_root`]). The one place a diagnostic of the translation is
/// written for a command.
pub fn translation_diagnostic(
    file: &str,
    diagnostic: &azro_verify_pipeline::TranslationDiagnostic,
) -> String {
    format!("{file}:{diagnostic}")
}

/// The diagnostics of the translation of the unit `file`, one element per
/// line printed: [`translation_diagnostic`] splits them, so that a note never
/// shares a line with a message. `file` is spelled as [`translation_diagnostic`]
/// spells it.
pub fn translation_lines(
    file: &str,
    diagnostics: &[azro_verify_pipeline::TranslationDiagnostic],
) -> Vec<String> {
    let mut lines = Vec::new();
    for diagnostic in diagnostics {
        lines.extend(
            translation_diagnostic(file, diagnostic)
                .lines()
                .map(str::to_owned),
        );
    }
    lines
}

/// Lines of a report on a stream, one at a time, each sanitized as a line
/// of a report is: the output stream when `on_stdout`, the error stream
/// otherwise. The output stream is the program's.
fn print_lines(lines: &[String], on_stdout: bool) {
    for line in lines {
        let line = azro_pkg::sanitize_terminal_text(line, 4096);
        if on_stdout {
            println!("{line}");
        } else {
            eprintln!("{line}");
        }
    }
}

/// The report of the verification of the unit `file` on the output stream
/// (`check`, `verify`) or on the error stream (`run`, `build`): its
/// diagnostics of the translation in the form of the discovery, each at its
/// file, then one line per finding of the analysis, as `FileReport::describe`
/// writes the findings. `file` is spelled as [`translation_diagnostic`]
/// spells it.
pub fn print_report(file: &str, report: &FileReport, on_stdout: bool) {
    let mut lines = translation_lines(file, &report.diagnostics);
    // `describe` writes its translation diagnostics first, one element
    // each; the elements that follow are its findings.
    lines.extend(report.describe().into_iter().skip(report.diagnostics.len()));
    print_lines(&lines, on_stdout);
}

/// The route of `azroc run` and of `azro run`, one implementation for the two
/// binaries: `input` is read as written, parsed (E-VFY-DIRECTIVE) and
/// verified; a verified file the verification refuses is not executed; every
/// other file goes to the native entry with the report of that verification
/// (the file is verified once), an entry that imports a unit of a file
/// without one ([`admitted`]: the driver over the units gates it); the exit
/// status of the native entry is returned: the exit code of a program that
/// runs is its own. `program` names the program of the next step of a syntax
/// error.
pub fn run_file(input: &Path, program: &str) -> Result<i32, Failure> {
    let src = read_source(input)?;
    // The program is parsed once, here. The error of the lexer or of the parser keeps its own
    // kind (`lex error` or `parse error`), as with `azroc check`: it is not a run-time error.
    let module = parse_for_verification(&src, input, program, "run")?;
    // A verified file is verified before it runs (decision D0022): `run` and
    // `check` agree on it. An ordinary file receives no obligation. The
    // report goes to the error stream: the output stream is the program's.
    let report = admitted(input, &module, &src, NOT_EXECUTED)?;
    // The gate ran once, or the driver runs it with the units: the report
    // goes to the translation, which runs none.
    run_with(input, &src, &module, report.as_ref())
}

/// Where [`build`] writes the executable of `input` when no path is given:
/// next to the source, named after it without `.az` (`dir/prog.az` gives
/// `dir/prog`).
pub fn default_output(input: &Path) -> PathBuf {
    let mut output = input.to_path_buf();
    output.set_extension("");
    output
}

fn parse(input: &Path, source: &str) -> Result<Module, Failure> {
    azro_parser::parse(source).map_err(|error| report::syntax_error(input, source, &error, "build"))
}

/// The consequence of the refusal of `run` and `build` on a `mem explicit`
/// function the ownership analysis refused.
#[cfg(feature = "llvm23-1")]
const NOTHING_BUILT_NOTHING_RUNS: &str = "nothing is built and nothing runs";

/// The refusal of a file, or of a unit, of which the translation reports
/// constructs outside the subset the native compiler builds: a summary,
/// ended by `consequence`, what the command refuses. The diagnostics
/// themselves are printed before it ([`translation_lines`]): one per
/// construct, in the form of the discovery, with the function that holds it
/// and its position. `input` is the file as a diagnostic names it
/// ([`under_root`] for the entry, `azro_codegen::units::shown` for a unit).
pub fn outside(
    input: &str,
    diagnostics: &[azro_verify_pipeline::TranslationDiagnostic],
    consequence: &str,
) -> Failure {
    let count = diagnostics.len();
    let constructs = match count {
        1 => "a construct".to_owned(),
        count => format!("{count} constructs"),
    };
    Failure::new(format!(
        "{input}: {constructs} outside the subset the native compiler builds; {consequence}"
    ))
    .with_next_step("remove the construct, then rerun the command")
}

/// The diagnostics of a `mem explicit` function the ownership analysis
/// refused (AZ-0145, A3), on the error stream: every diagnostic in the form
/// of the proposal (its section 7), `error <code> at <file>:<line>:<column>:
/// <message>`, then one line per label that names a second position, as the
/// release that explains a use after it. `input` is the file as a diagnostic
/// names it ([`under_root`] for the entry, `azro_codegen::units::shown` for a
/// unit). The output stream is the program's.
pub fn print_ownership_refusal(input: &str, refusal: &OwnershipRefusal) {
    for line in refusal.render(input).lines() {
        let line = azro_pkg::sanitize_terminal_text(line, 4096);
        eprintln!("{line}");
    }
}

/// The error of `run` and `build` on a file of which the ownership analysis
/// refused a `mem explicit` function (AZ-0145, A3): its diagnostics are
/// printed on the error stream before it ([`print_ownership_refusal`]), and
/// the failure names the function, their number and the position of the
/// first, ended by `consequence`: what the command refuses. `input` is the
/// file as a diagnostic names it.
pub fn ownership(input: &str, refusal: &OwnershipRefusal, consequence: &str) -> Failure {
    print_ownership_refusal(input, refusal);
    let count = refusal.diagnostics.len();
    let mut failure = Failure::new(format!(
        "the ownership analysis refused the `mem explicit` function `{}` ({count} diagnostic{}); \
         {consequence}",
        refusal.function,
        if count == 1 { "" } else { "s" }
    ))
    .with_next_step(format!(
        "read the diagnostics above from the first: each names its code, its position and its \
         message; correct the function `{}`, then rerun the command",
        refusal.function
    ));
    if let Some(first) = refusal.diagnostics.first() {
        failure = failure.at(format!("{input}:{}", first.position));
    }
    failure
}

/// A directory of the temporary files of one command.
#[cfg(feature = "llvm23-1")]
fn temp(purpose: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    std::env::temp_dir().join(format!("azroc-{purpose}-{}-{nanos}", std::process::id()))
}

/// The base name of the artifacts and the name of the module of the Typed
/// IR: the letters, the digits, `_` and `-` of the name of the source.
fn stem(input: &Path) -> String {
    let name = input
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("program");
    let mut stem: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if stem.is_empty() {
        stem.push_str("program");
    }
    stem
}

/// The consequence of the refusal of `build` on a verified entry the gate
/// refuses, as the commands refuse it and as the driver's refusal of an
/// entry handed over to it is written ([`compile`]).
const NO_ARTIFACT_IS_BUILT: &str = "no artifact is built";

/// The consequence of the refusal of `run` on a verified entry the gate
/// refuses ([`NO_ARTIFACT_IS_BUILT`]).
const NOT_EXECUTED: &str = "the file is not executed";

/// Whether the entry imports a unit of a file: the discovery of its program
/// ([`azro_codegen::units::discover`]) answers with units and the unit of
/// the entry imports one. An import of a built-in module such as `math` is
/// no unit, and an entry whose program the discovery refuses imports none
/// here: both keep the gate of the commands. Such an entry is handed to the
/// driver over the units without a report, and the driver gates it once,
/// with the units it imports ([`compile`]).
#[cfg(feature = "llvm23-1")]
fn in_program(entry: &Path) -> bool {
    let Ok(program) = azro_codegen::units::discover(entry) else {
        return false;
    };
    // The entry is the last unit of the discovery.
    program
        .units
        .last()
        .is_some_and(|unit| !unit.imports.is_empty())
}

/// [`in_program`] without LLVM: never. No driver gates an entry with its
/// units, so every entry keeps the gate of the commands.
#[cfg(not(feature = "llvm23-1"))]
fn in_program(_: &Path) -> bool {
    false
}

/// The gate of the commands on the entry of a program ([`build`], [`run_file`]).
/// The report of the gate when the commands run it on the entry and it admits
/// the file, for the translation, which runs no gate again; no report when
/// the entry imports a unit of a file ([`in_program`]), which the commands
/// hand to the driver as the file it is, to be gated there once, with its
/// units. The error of the command when a verified entry the commands gate
/// refuses ([`refused`]): the report on the error stream, then the refusal
/// ended by `consequence`, what the command refuses.
fn admitted(
    input: &Path,
    module: &Module,
    source: &str,
    consequence: &str,
) -> Result<Option<FileReport>, Failure> {
    if in_program(input) {
        return Ok(None);
    }
    let report = verify_parsed(module, source);
    if refused(&report) {
        let named = under_root(input);
        print_report(&named, &report, false);
        return Err(refusal(&named, &report, consequence));
    }
    Ok(Some(report))
}

/// Compiles the source of `input` to a native executable and returns its
/// path: `output`, or next to the source ([`default_output`]). The text is
/// parsed here; a syntax error is reported as `run` reports it.
///
/// The verification gate comes first, as it does on [`run_file`] (decision
/// D0022): a verified file the gate refuses builds nothing, and the report of
/// its findings goes to the error stream; a file the gate admits is translated
/// with that report, without a second verification. An entry that imports a
/// unit of a file is handed to the driver without a report ([`admitted`]):
/// the driver gates it once, with its units, and a verified entry the gate
/// refuses builds nothing, with the same report and the same refusal.
///
/// The units of the program are lowered one after the other: this is
/// [`build_with_jobs`] with one job.
pub fn build(input: &Path, source: &str, output: Option<&Path>) -> Result<PathBuf, Failure> {
    build_with_jobs(input, source, output, 1)
}

/// [`build`] with at most `jobs` threads lowering the units of the program at
/// a time (AZ-0122): one, the units one after the other; zero, the
/// parallelism available; the same executable in every case
/// (`azro_codegen::program::compile_program_with_jobs`).
pub fn build_with_jobs(
    input: &Path,
    source: &str,
    output: Option<&Path>,
    jobs: usize,
) -> Result<PathBuf, Failure> {
    let module = parse(input, source)?;
    let report = admitted(input, &module, source, NO_ARTIFACT_IS_BUILT)?;
    // The gate ran once, or the driver runs it with the units: the report
    // goes to the translation, which runs none.
    compile(
        input,
        source,
        &module,
        report.as_ref(),
        output,
        NO_ARTIFACT_IS_BUILT,
        jobs,
    )
}

/// The step that needs LLVM, or its refusal without it.
#[cfg(not(feature = "llvm23-1"))]
fn compile(
    _: &Path,
    _: &str,
    _: &Module,
    _: Option<&FileReport>,
    _: Option<&Path>,
    _: &str,
    _: usize,
) -> Result<PathBuf, Failure> {
    Err(not_compiled_in())
}

/// The translation of the parsed file for the native compiler (AZ-0145,
/// slice 1b): its Typed IR, under the name of the source ([`stem`]), and the
/// publication of each `mem explicit` function, the verdict of the ownership
/// analysis with the correspondence the lowering of its releases reads
/// ([`azro_codegen::compile_slice_with_releases`]). One translation for the
/// static answer of [`static_answer`], which needs no codegen; the native
/// entry of [`compile`] translates the program of the entry through the
/// driver over the units, which does the same for the entry.
///
/// `gate` is the answer of the verification gate on `module` when the caller
/// ran it and found the file admitted ([`build`], [`run_file`], `check`,
/// `verify`): a verified file is then erased of its proof evidence here, as
/// [`azro_verify_pipeline::translate_admitted`] erases it, so that the
/// translation runs no gate a second time; without a report, a verified file
/// goes through the gate inside the translation. An ordinary file is
/// translated as it is. A construct outside the subset is
/// [`TranslateError::Outside`]; a `mem explicit` function the ownership
/// analysis refuses is [`TranslateError::Ownership`].
pub fn translate(
    input: &Path,
    module: &Module,
    source: &str,
    gate: Option<&FileReport>,
) -> Result<TranslatedModule, TranslateError> {
    use azro_verify_pipeline::translate_module_with_ownership;
    let erased;
    let module = if gate.is_some() && module.verification().is_verified {
        erased = module.without_proof_evidence();
        &erased
    } else {
        module
    };
    translate_module_with_ownership(module, &stem(input), source)
}

/// The consequence of the refusal of the static answer: `check` permits no
/// artifact for the file, as for a verified file the gate refuses.
pub const NO_ARTIFACT_PERMITTED: &str = "no artifact is permitted";

/// The refusal of the static answer of a file the gate admits: the lines
/// that name the refusal, and the refusal of `run`, ended by
/// [`NO_ARTIFACT_PERMITTED`].
#[derive(Debug)]
pub struct StaticRefusal {
    /// One line per line printed of the translation diagnostics of the
    /// file ([`translation_lines`]), or the report of the verifier of the
    /// Typed IR. Empty for an ownership refusal, whose diagnostics
    /// [`ownership`] prints on the error stream.
    pub lines: Vec<String>,
    /// The refusal of `run`: [`outside`], [`ownership`] or the report of the
    /// Typed IR verifier.
    pub failure: Failure,
}

impl StaticRefusal {
    /// The refusal of the translation of a file: the lines of its
    /// translation diagnostics and the refusal of `run` ended by
    /// [`NO_ARTIFACT_PERMITTED`]. The diagnostics of an ownership refusal go
    /// to the error stream with the refusal, as `run` prints them: no line.
    fn of_translation(input: &Path, error: TranslateError) -> Self {
        // The entry as a diagnostic names it.
        let input = &under_root(input);
        match error {
            TranslateError::Outside(diagnostics) => Self {
                lines: translation_lines(input, &diagnostics),
                failure: outside(input, &diagnostics, NO_ARTIFACT_PERMITTED),
            },
            TranslateError::Ownership(refusal) => Self {
                lines: Vec::new(),
                failure: ownership(input, &refusal, NO_ARTIFACT_PERMITTED),
            },
        }
    }

    /// The lines of the refusal on the output stream, as `check` and `verify`
    /// print the report of the gate.
    pub fn print_lines(&self) {
        print_lines(&self.lines, true);
    }
}

/// The static answer of a file the gate admits, short of codegen and
/// execution (the decision (536)): the Typed IR of its translation for the
/// native entry, once the verifier of the Typed IR admitted it.
///
/// `translated` is the translation of [`translate`], which `run` hands to the
/// lowering. A refusal of the translation or of the verifier is the refusal
/// of `run` ([`outside`], [`ownership`] or the report of the verifier), ended
/// by [`NO_ARTIFACT_PERMITTED`]: `check` fails with it, `verify` prints the
/// lines then fails. The refusal travels boxed: it holds the lines and the
/// failure. Needs no LLVM.
pub fn static_answer(
    input: &Path,
    translated: Result<TranslatedModule, TranslateError>,
) -> Result<TranslatedModule, Box<StaticRefusal>> {
    let translated =
        translated.map_err(|error| Box::new(StaticRefusal::of_translation(input, error)))?;
    // The entry as a diagnostic names it.
    let named = under_root(input);
    azro_verify_pipeline::verify_translated(&translated).map_err(|report| {
        Box::new(StaticRefusal {
            lines: vec![report.to_string()],
            failure: Failure::new(format!(
                "the native compiler refused {}: the Typed IR verifier refused the module: {report}; {}",
                named,
                NO_ARTIFACT_PERMITTED
            )),
        })
    })?;
    Ok(translated)
}

/// The refusal of the driver over the units
/// ([`azro_codegen::program`]), in the form of the commands: the diagnostics
/// of the discovery, or of the translation of a unit, on the error stream in
/// the form of the discovery, then the failure; the report of the gate as
/// `run` and `build` print it, then their refusal; an ownership refusal as
/// [`ownership`] states it, for the file of its unit. The gate refuses the
/// entry `entry` only when the commands handed it over without a report,
/// as an entry that imports a unit of a file ([`admitted`]): its report is
/// printed and its refusal ends by `on_entry`, the consequence of the
/// command, as the refusal of the commands on a verified file does. The
/// refusal of any other unit ends by the consequence of the program. A
/// program the discovery refuses, or the gate of another unit, refuses the
/// program here.
#[cfg(feature = "llvm23-1")]
fn program_refusal(error: &azro_codegen::ProgramError, entry: &Path, on_entry: &str) -> Failure {
    use azro_codegen::ProgramError;
    use azro_codegen::units::shown;
    let consequence = NOTHING_BUILT_NOTHING_RUNS;
    // The entry as every unit is named in an error of the driver: by its path
    // under the root of the program, which a unit is spelled by
    // (`shown`), `/` between its folders on every platform.
    let entry = under_root(entry);
    match error {
        ProgramError::Discovery(diagnostics) => {
            for diagnostic in diagnostics {
                print_discovery_diagnostic(diagnostic);
            }
            Failure::new(format!(
                "the units of the program cannot be discovered ({} error{}); {consequence}",
                diagnostics.len(),
                if diagnostics.len() == 1 { "" } else { "s" }
            ))
            .with_next_step(
                "read the diagnostics above from the first: each names its file, its position and \
                 its message; correct the program, then rerun the command"
                    .to_owned(),
            )
        }
        ProgramError::Source { file, message } => Failure::new(format!(
            "the unit {} cannot be read or parsed: {message}; {consequence}",
            shown(file)
        ))
        .with_next_step("check the file, then rerun the command".to_owned()),
        ProgramError::Gate { file, report } => {
            let file = shown(file);
            print_report(&file, report, false);
            // The entry: the refusal of the command; any other unit: the
            // refusal of the program.
            if file == entry {
                refusal(&file, report, on_entry)
            } else {
                refusal(&file, report, consequence)
            }
        }
        ProgramError::Translate {
            file,
            error: TranslateError::Outside(diagnostics),
        } => {
            let file = shown(file);
            print_lines(&translation_lines(&file, diagnostics), false);
            // The entry: the consequence of the command; any other unit: the
            // consequence of the program.
            let on_file = if file == entry { on_entry } else { consequence };
            outside(&file, diagnostics, on_file)
        }
        ProgramError::Translate {
            file,
            error: TranslateError::Ownership(refusal),
        } => ownership(&shown(file), refusal, consequence),
        ProgramError::Interface { file, message } => Failure::new(format!(
            "the interface of the unit {} cannot be read: {message}; {consequence}",
            shown(file)
        ))
        .with_next_step(
            "an error of the compiler: report it with the file and the program".to_owned(),
        ),
    }
}

/// A diagnostic of the discovery of the units on the error stream: one line
/// at a time, each sanitized as a line of a report is, so that the notes of
/// the diagnostic keep their own lines.
#[cfg(feature = "llvm23-1")]
fn print_discovery_diagnostic(diagnostic: &azro_codegen::units::Diagnostic) {
    for line in diagnostic.to_string().lines() {
        let line = azro_pkg::sanitize_terminal_text(line, 4096);
        eprintln!("{line}");
    }
}

/// Compiles the parsed file `module` to the executable `output` (next to the
/// source when `None`): the program of `input` goes through the driver over
/// the units ([`azro_codegen::program`]), a file without an import of a file
/// as a program of one unit, so that every entry takes the same route: the
/// units discovered, gated once each, translated with the interfaces of
/// their dependencies, lowered each with its role into one object and linked
/// into one executable; `jobs` is the number of threads at most that lower
/// the units at a time, one of them when it is one
/// ([`azro_codegen::program::compile_program_with_jobs`]). `gate` is the
/// answer of the verification gate on `module` when the caller ran it
/// ([`run_file`], [`build`]): the entry takes it and goes through the gate no
/// more. Without it, two routes: an entry that imports a unit of a file
/// ([`in_program`]) is the driver's, as the file `input` is, which reads it
/// and gates it once with the units it imports
/// ([`azro_codegen::program::translate_program`]), so that the gate binds
/// them; any other entry goes as the caller holds it, and the translation of
/// a verified entry runs the gate itself. `on_entry` ends the refusal of the
/// gate on the entry ([`program_refusal`]). The warnings of the discovery go
/// to the error stream: the output stream is the program's.
#[cfg(feature = "llvm23-1")]
fn compile(
    input: &Path,
    source: &str,
    module: &Module,
    gate: Option<&FileReport>,
    output: Option<&Path>,
    on_entry: &str,
    jobs: usize,
) -> Result<PathBuf, Failure> {
    let output = output.map_or_else(|| default_output(input), Path::to_path_buf);
    let translated = if gate.is_none() && in_program(input) {
        azro_codegen::program::translate_program(input)
    } else {
        azro_codegen::program::translate_program_admitted(input, source, module, gate)
    }
    .map_err(|error| program_refusal(&error, input, on_entry))?;
    for warning in &translated.warnings {
        print_discovery_diagnostic(warning);
    }
    let work = temp("build");
    std::fs::create_dir_all(&work)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", work.display())))?;
    let options = azro_codegen::CompileOptions {
        optimization: Default::default(),
        out_dir: work.clone(),
        stem: stem(input),
        target_triple: None,
    };
    // The folder of the work files goes whether the lowering and the link
    // succeed or refuse: a refusal leaves nothing of the command under the
    // temporary folder of the process.
    let built = azro_codegen::link::locate_runtime_staticlib()
        .map_err(|message| {
            Failure::new(format!(
                "the runtime library of the native entry is not found: {message}"
            ))
            .with_next_step(
                "set `AZRO_RUNTIME_STATICLIB` to the path of the static library `libazro_runtime.a`"
                    .to_owned(),
            )
        })
        .and_then(|runtime| {
            azro_codegen::program::compile_program_with_jobs(
                &translated,
                &options,
                &runtime,
                &output,
                jobs,
            )
            .map_err(|error| match error {
                azro_codegen::program::ProgramCodegenError::Codegen { unit, error } => {
                    // The entry as every unit is named in a diagnostic of a build:
                    // by its path under the root of the program, `/` between its
                    // folders on every platform.
                    let named = if translated
                        .units
                        .last()
                        .is_some_and(|last| last.path == unit)
                    {
                        under_root(input)
                    } else {
                        azro_codegen::units::shown(&unit)
                    };
                    Failure::new(format!("the native compiler refused {named}: {error}"))
                }
                azro_codegen::program::ProgramCodegenError::Link(error) => {
                    Failure::new(format!("cannot link {}: {error:?}", output.display()))
                }
            })
        });
    let _ = std::fs::remove_dir_all(&work);
    built?;
    Ok(output)
}

/// Compiles a parsed file to a temporary executable and returns its path;
/// the caller removes its folder. A refusal removes it here: nothing of the
/// command is left under the temporary folder of the process. The caller
/// holds no report of the file: a verified file goes through the gate inside
/// the translation, unless the entry imports a unit of a file, which the
/// driver gates once, with its units ([`compile`]).
#[cfg(feature = "llvm23-1")]
pub fn compile_to_temp(input: &Path, source: &str, module: &Module) -> Result<PathBuf, Failure> {
    compile_to_temp_with(input, source, module, None, NOTHING_BUILT_NOTHING_RUNS)
}

/// [`compile_to_temp`] for a caller that may have verified the entry: `gate`
/// is then the answer of the gate, which the translation takes without
/// running it again. `on_entry` ends the refusal of the gate on the entry
/// when the driver refuses it ([`compile`]).
#[cfg(feature = "llvm23-1")]
fn compile_to_temp_with(
    input: &Path,
    source: &str,
    module: &Module,
    gate: Option<&FileReport>,
    on_entry: &str,
) -> Result<PathBuf, Failure> {
    let dir = temp("run");
    std::fs::create_dir_all(&dir)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", dir.display())))?;
    let program = dir.join("program");
    // `azroc run` lowers the units one after the other. The folder goes back
    // with every refusal, whatever refused the file: nothing of the command
    // is left under the temporary folder of the process.
    if let Err(error) = compile(input, source, module, gate, Some(&program), on_entry, 1) {
        let _ = std::fs::remove_dir_all(&dir);
        return Err(error);
    }
    Ok(program)
}

/// Runs the parsed file `input` natively: compiles it to a temporary
/// executable, which is removed afterwards, runs it with the standard streams
/// of this process and returns its exit status. A file outside the subset
/// is refused and nothing runs. The caller holds no report of the file: a
/// verified file goes through the gate inside the translation, unless the
/// entry imports a unit of a file, which the driver gates once, with its
/// units ([`compile`]).
#[cfg(feature = "llvm23-1")]
pub fn run(input: &Path, source: &str, module: &Module) -> Result<i32, Failure> {
    run_with(input, source, module, None)
}

/// [`run`] for the route of a command that verified the file: `gate` is the
/// answer of the gate, which the translation takes without running it again.
#[cfg(feature = "llvm23-1")]
fn run_with(
    input: &Path,
    source: &str,
    module: &Module,
    gate: Option<&FileReport>,
) -> Result<i32, Failure> {
    let program = compile_to_temp_with(input, source, module, gate, NOT_EXECUTED)?;
    let status = std::process::Command::new(&program)
        .status()
        .map_err(|error| Failure::new(format!("cannot run {}: {error}", program.display())));
    // The executable and its folder go whether the program ran or could not
    // be started.
    if let Some(dir) = program.parent() {
        let _ = std::fs::remove_dir_all(dir);
    }
    let status = status?;
    Ok(status.code().unwrap_or(report::EXIT_FAILURE))
}

/// The run of a file asked of an `azroc` built without LLVM: refused, and
/// nothing runs.
#[cfg(not(feature = "llvm23-1"))]
pub fn run(_: &Path, _: &str, _: &Module) -> Result<i32, Failure> {
    Err(not_compiled_in())
}

/// [`run_with`] without LLVM: refused, and nothing runs.
#[cfg(not(feature = "llvm23-1"))]
fn run_with(_: &Path, _: &str, _: &Module, _: Option<&FileReport>) -> Result<i32, Failure> {
    Err(not_compiled_in())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The static answer runs the verifier of the Typed IR on the translation
    /// of an ordinary file: a Typed IR whose call names a callee that is not
    /// a function of the module is refused with the report of the verifier,
    /// the refusal of `run` ended by the consequence of `check`. No LLVM is
    /// needed for either answer.
    #[test]
    fn the_static_answer_refuses_a_typed_ir_whose_callee_left_the_module() {
        let source = "fn inc(x: int) -> int\n    x + 1\n\n? inc(1)\n";
        let module = azro_parser::parse(source).expect("the file parses");
        let input = Path::new("inc.az");
        let translated =
            translate(input, &module, source, None).expect("an ordinary file translates");
        assert!(static_answer(input, Ok(translated)).is_ok());

        // The function `inc` leaves the Typed IR: the call of the module body
        // names a callee the module no longer holds.
        let mut damaged =
            translate(input, &module, source, None).expect("an ordinary file translates");
        damaged
            .module
            .functions
            .retain(|function| function.name.as_str() != "inc");
        let refusal =
            static_answer(input, Ok(damaged)).expect_err("the verifier refuses the module");
        assert_eq!(refusal.lines.len(), 1, "{:?}", refusal.lines);
        assert!(
            refusal.lines[0].contains("V2 (operand types)")
                && refusal.lines[0]
                    .contains("call names @inc, which is not a function of the module"),
            "{}",
            refusal.lines[0]
        );
        assert_eq!(
            refusal.failure.what,
            format!(
                "the native compiler refused inc.az: the Typed IR verifier refused the module: {}; {}",
                refusal.lines[0], NO_ARTIFACT_PERMITTED
            )
        );
        assert!(refusal.failure.place.is_none(), "{:?}", refusal.failure);
    }
}
