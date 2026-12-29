//! The native entry of `azroc` (slice R1): [`build`] compiles a file to a
//! native executable, and [`run_file`] is the route of `azroc run` and of
//! `azro run`: the file is parsed (a contract clause that requires the
//! directive `@verify` is the error E-VFY-DIRECTIVE, decision D0023), a
//! verified file is verified before anything runs or is built (D0022 and
//! D0026: a file the verification refuses is neither executed nor built, and
//! the report of its findings is printed), then every file the gate admits
//! goes to the native entry with the report of that verification, so that the
//! file is verified once: [`run_file`] compiles it to a temporary executable
//! and runs it, and [`build`] writes the executable. A file outside the subset
//! the native entry translates is refused, with the construct and its
//! position; the interpreter is never a route (slice R5). A function declared
//! `mem explicit` goes through the publication of the ownership analysis
//! (AZ-0145): the native entry translates the file with the analysis, refuses
//! a function the analysis refuses with every diagnostic and its position,
//! and lowers the releases as their plan says. Without the feature `llvm23-1`
//! every build and every run is refused by [`LLVM_NOT_COMPILED_IN`] and
//! nothing runs.

use std::path::{Path, PathBuf};
#[cfg(feature = "llvm23-1")]
use std::time::{SystemTime, UNIX_EPOCH};

use crate::report::{self, Failure};
use azro_ast::Module;
use azro_verify_pipeline::{FileReport, OwnershipRefusal};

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
/// refuses. The report of the pipeline is printed before it.
pub fn refusal(path: &Path, report: &FileReport, consequence: &str) -> Failure {
    report::verification_refused(path, reason(report), consequence)
}

/// The lines of the report of the verification, on the output stream
/// (`check`, `verify`) or on the error stream (`run`, `build`): the output
/// stream is the program's.
pub fn print_report(report: &FileReport, on_stdout: bool) {
    for line in report.describe() {
        let line = azro_pkg::sanitize_terminal_text(&line, 4096);
        if on_stdout {
            println!("{line}");
        } else {
            eprintln!("{line}");
        }
    }
}

/// The route of `azroc run` and of `azro run`, one implementation for the two
/// binaries: `input` is read as written, parsed (E-VFY-DIRECTIVE) and
/// verified; a verified file the verification refuses is not executed; every
/// other file goes to the native entry with the report of that verification
/// (the file is verified once), whose exit status is returned: the exit code
/// of a program that runs is its own. `program` names the program of the next
/// step of a syntax error.
pub fn run_file(input: &Path, program: &str) -> Result<i32, Failure> {
    let src = read_source(input)?;
    // The program is parsed once, here. The error of the lexer or of the parser keeps its own
    // kind (`lex error` or `parse error`), as with `azroc check`: it is not a run-time error.
    let module = parse_for_verification(&src, input, program, "run")?;
    // A verified file is verified before it runs (decision D0022): `run` and
    // `check` agree on it. An ordinary file receives no obligation. The
    // report goes to the error stream: the output stream is the program's.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        print_report(&report, false);
        return Err(refusal(input, &report, "the file is not executed"));
    }
    // The gate ran once: its report goes to the translation, which runs none.
    run_with(input, &src, &module, Some(&report))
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

/// The refusal of a file outside the subset the native entry translates: the
/// first construct, the function that holds it and its position.
pub fn outside(
    input: &Path,
    diagnostics: &[azro_verify_pipeline::TranslationDiagnostic],
) -> Failure {
    let first = &diagnostics[0];
    let function = if first.function == azro_verify_pipeline::MODULE_BODY {
        "the top level of the file".to_owned()
    } else {
        format!("the function `{}`", first.function)
    };
    Failure {
        what: format!(
            "{} in {function}, which is outside the subset the native compiler builds",
            first.message
        ),
        place: Some(format!(
            "{}:{}:{}",
            input.display(),
            first.line,
            first.column
        )),
        excerpt: None,
        cause: None,
        next_step: "remove the construct, then rerun the command".to_owned(),
    }
}

/// The diagnostics of a `mem explicit` function the ownership analysis
/// refused (AZ-0145, A3), on the error stream: every diagnostic in the form
/// of the proposal (its section 7), `error <code> at <file>:<line>:<column>:
/// <message>`, then one line per label that names a second position, as the
/// release that explains a use after it. The output stream is the program's.
pub fn print_ownership_refusal(input: &Path, refusal: &OwnershipRefusal) {
    for line in refusal.render(&input.display().to_string()).lines() {
        let line = azro_pkg::sanitize_terminal_text(line, 4096);
        eprintln!("{line}");
    }
}

/// The error of `run` and `build` on a file of which the ownership analysis
/// refused a `mem explicit` function (AZ-0145, A3): its diagnostics are
/// printed on the error stream before it ([`print_ownership_refusal`]), and
/// the failure names the function, their number and the position of the
/// first. No executable is produced.
pub fn ownership(input: &Path, refusal: &OwnershipRefusal) -> Failure {
    print_ownership_refusal(input, refusal);
    let count = refusal.diagnostics.len();
    let mut failure = Failure::new(format!(
        "the ownership analysis refused the `mem explicit` function `{}` ({count} diagnostic{}); \
         nothing is built and nothing runs",
        refusal.function,
        if count == 1 { "" } else { "s" }
    ))
    .with_next_step(format!(
        "read the diagnostics above from the first: each names its code, its position and its \
         message; correct the function `{}`, then rerun the command",
        refusal.function
    ));
    if let Some(first) = refusal.diagnostics.first() {
        failure = failure.at(format!("{}:{}", input.display(), first.position));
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

/// The base name of the artifacts: the letters, the digits, `_` and `-` of
/// the name of the source.
#[cfg(feature = "llvm23-1")]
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

/// Compiles the source of `input` to a native executable and returns its
/// path: `output`, or next to the source ([`default_output`]). The text is
/// parsed here; a syntax error is reported as `run` reports it.
///
/// The verification gate comes first, as it does on [`run_file`] (decision
/// D0022): a verified file the gate refuses builds nothing, and the report of
/// its findings goes to the error stream; a file the gate admits is translated
/// with that report, without a second verification.
pub fn build(input: &Path, source: &str, output: Option<&Path>) -> Result<PathBuf, Failure> {
    let module = parse(input, source)?;
    let report = verify_parsed(&module, source);
    if refused(&report) {
        print_report(&report, false);
        return Err(refusal(input, &report, "no artifact is built"));
    }
    // The gate ran once: its report goes to the translation, which runs none.
    compile(input, source, &module, Some(&report), output)
}

/// The step that needs LLVM, or its refusal without it.
#[cfg(not(feature = "llvm23-1"))]
fn compile(
    _: &Path,
    _: &str,
    _: &Module,
    _: Option<&FileReport>,
    _: Option<&Path>,
) -> Result<PathBuf, Failure> {
    Err(not_compiled_in())
}

/// The translation of the parsed file for the native compiler (AZ-0145,
/// slice 1b): its Typed IR and the publication of each `mem explicit`
/// function, the verdict of the ownership analysis with the correspondence
/// the lowering of its releases reads
/// ([`azro_codegen::compile_slice_with_releases`]).
///
/// `gate` is the answer of the verification gate on `module` when the caller
/// ran it and found the file admitted ([`build`], [`run_file`]): a verified
/// file is then erased of its proof evidence here, as
/// [`azro_verify_pipeline::translate_admitted`] erases it, so that the
/// translation runs no gate a second time; without a report, a verified file
/// goes through the gate inside the translation. An ordinary file is
/// translated as it is. A construct outside the subset is refused as
/// [`outside`] says; a `mem explicit` function the ownership analysis refuses
/// refuses the file as [`ownership`] says.
#[cfg(feature = "llvm23-1")]
fn translate(
    input: &Path,
    module: &Module,
    name: &str,
    source: &str,
    gate: Option<&FileReport>,
) -> Result<azro_verify_pipeline::TranslatedModule, Failure> {
    use azro_verify_pipeline::{TranslateError, translate_module_with_ownership};
    let erased;
    let module = if gate.is_some() && module.verification().is_verified {
        erased = module.without_proof_evidence();
        &erased
    } else {
        module
    };
    translate_module_with_ownership(module, name, source).map_err(|error| match error {
        TranslateError::Outside(diagnostics) => outside(input, &diagnostics),
        TranslateError::Ownership(refusal) => ownership(input, &refusal),
    })
}

/// Compiles the parsed file `module` to the executable `output` (next to the
/// source when `None`). `gate` is the answer of the verification gate on
/// `module` when the caller ran it ([`run_file`], [`build`]): the translation
/// takes it and runs no gate. Without it the translation runs the gate itself
/// on a verified file.
#[cfg(feature = "llvm23-1")]
fn compile(
    input: &Path,
    source: &str,
    module: &Module,
    gate: Option<&FileReport>,
    output: Option<&Path>,
) -> Result<PathBuf, Failure> {
    let stem = stem(input);
    let output = output.map_or_else(|| default_output(input), Path::to_path_buf);
    let translated = translate(input, module, &stem, source, gate)?;
    let work = temp("build");
    std::fs::create_dir_all(&work)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", work.display())))?;
    let options = azro_codegen::CompileOptions {
        optimization: Default::default(),
        out_dir: work.clone(),
        stem,
        target_triple: None,
    };
    let compiled = azro_codegen::compile_slice_with_releases(
        &translated.module,
        &translated.explicit,
        &options,
    )
    .map_err(|error| {
        Failure::new(format!(
            "the native compiler refused {}: {error}",
            input.display()
        ))
    })?;
    let runtime = azro_codegen::link::locate_runtime_staticlib().map_err(|message| {
        Failure::new(format!(
            "the runtime library of the native entry is not found: {message}"
        ))
        .with_next_step(
            "set `AZRO_RUNTIME_STATICLIB` to the path of the static library `libazro_runtime.a`"
                .to_owned(),
        )
    })?;
    azro_codegen::link::link_executable(&compiled.object_path, &runtime, &output)
        .map_err(|error| Failure::new(format!("cannot link {}: {error:?}", output.display())))?;
    let _ = std::fs::remove_dir_all(&work);
    Ok(output)
}

/// Compiles a parsed file to a temporary executable and returns its path;
/// the caller removes its directory. The caller holds no report of the file:
/// a verified file goes through the gate inside the translation.
#[cfg(feature = "llvm23-1")]
pub fn compile_to_temp(input: &Path, source: &str, module: &Module) -> Result<PathBuf, Failure> {
    compile_to_temp_with(input, source, module, None)
}

/// [`compile_to_temp`] for a caller that may have verified the file: `gate`
/// is then the answer of the gate, which the translation takes without
/// running it again.
#[cfg(feature = "llvm23-1")]
fn compile_to_temp_with(
    input: &Path,
    source: &str,
    module: &Module,
    gate: Option<&FileReport>,
) -> Result<PathBuf, Failure> {
    let dir = temp("run");
    std::fs::create_dir_all(&dir)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", dir.display())))?;
    let program = dir.join("program");
    compile(input, source, module, gate, Some(&program))?;
    Ok(program)
}

/// Runs the parsed file `input` natively: compiles it to a temporary
/// executable, which is removed afterwards, runs it with the standard streams
/// of this process and returns its exit status. A file outside the subset
/// is refused and nothing runs.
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
    let program = compile_to_temp_with(input, source, module, gate)?;
    let status = std::process::Command::new(&program)
        .status()
        .map_err(|error| Failure::new(format!("cannot run {}: {error}", program.display())));
    if let Some(dir) = program.parent() {
        let _ = std::fs::remove_dir_all(dir);
    }
    Ok(status?.code().unwrap_or(report::EXIT_FAILURE))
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
