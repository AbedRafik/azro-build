//! The native entry of `azroc` (card AZ-0137): [`build`] compiles a file to a
//! native executable, and [`run`], when the feature `llvm23-1` is on,
//! compiles an ordinary file to a temporary executable and runs it in place
//! of the interpreter. A file outside the subset the native entry translates
//! is refused, with the construct and its position; the interpreter is never
//! the fallback. Without the feature every build is refused by
//! [`LLVM_NOT_COMPILED_IN`] and `azroc run` keeps the interpreter.

use std::path::{Path, PathBuf};
#[cfg(feature = "llvm23-1")]
use std::time::{SystemTime, UNIX_EPOCH};

use crate::report::{self, Failure};
use azro_ast::Module;

/// The refusal of a build asked of an `azroc` built without LLVM.
pub const LLVM_NOT_COMPILED_IN: &str =
    "LLVM support is not compiled in: rebuild azroc with the cargo feature `llvm23-1`";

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
        place: Some(format!("{}:{}:{}", input.display(), first.line, first.column)),
        excerpt: None,
        cause: None,
        next_step: "remove the construct, or run the file with an `azroc` built without the feature `llvm23-1`"
            .to_owned(),
    }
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
pub fn build(input: &Path, source: &str, output: Option<&Path>) -> Result<PathBuf, Failure> {
    let module = parse(input, source)?;
    compile(input, source, &module, output)
}

/// The step that needs LLVM, or its refusal without it.
#[cfg(not(feature = "llvm23-1"))]
fn compile(_: &Path, _: &str, _: &Module, _: Option<&Path>) -> Result<PathBuf, Failure> {
    Err(Failure::new(LLVM_NOT_COMPILED_IN).with_next_step(
        "rebuild with `--features llvm23-1`, or run the file with `azroc run`".to_owned(),
    ))
}

#[cfg(feature = "llvm23-1")]
fn compile(
    input: &Path,
    source: &str,
    module: &Module,
    output: Option<&Path>,
) -> Result<PathBuf, Failure> {
    let stem = stem(input);
    let output = output.map_or_else(|| default_output(input), Path::to_path_buf);
    let translated = azro_verify_pipeline::translate_module(module, &stem, source)
        .map_err(|diagnostics| outside(input, &diagnostics))?;
    let work = temp("build");
    std::fs::create_dir_all(&work)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", work.display())))?;
    let options = azro_codegen::CompileOptions {
        optimization: Default::default(),
        out_dir: work.clone(),
        stem,
        target_triple: None,
    };
    let compiled = azro_codegen::compile_slice(&translated, &options).map_err(|error| {
        Failure::new(format!(
            "the native compiler refused {}: {error}",
            input.display()
        ))
    })?;
    let runtime =
        azro_codegen::link::locate_runtime_staticlib().map_err(|message| {
            Failure::new(format!("the runtime library of the native entry is not found: {message}"))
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
/// the caller removes its directory.
#[cfg(feature = "llvm23-1")]
pub fn compile_to_temp(input: &Path, source: &str, module: &Module) -> Result<PathBuf, Failure> {
    let dir = temp("run");
    std::fs::create_dir_all(&dir)
        .map_err(|error| Failure::new(format!("cannot create {}: {error}", dir.display())))?;
    let program = dir.join("program");
    compile(input, source, module, Some(&program))?;
    Ok(program)
}

/// Runs the parsed ordinary file `input` natively: compiles it to a
/// temporary executable, which is removed afterwards, runs it with the
/// standard streams of this process and returns its exit status. A file
/// outside the subset is refused and nothing runs.
#[cfg(feature = "llvm23-1")]
pub fn run(input: &Path, source: &str, module: &Module) -> Result<i32, Failure> {
    let program = compile_to_temp(input, source, module)?;
    let status = std::process::Command::new(&program)
        .status()
        .map_err(|error| Failure::new(format!("cannot run {}: {error}", program.display())));
    if let Some(dir) = program.parent() {
        let _ = std::fs::remove_dir_all(dir);
    }
    Ok(status?.code().unwrap_or(report::EXIT_FAILURE))
}
