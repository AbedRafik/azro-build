//! The texts `azroc run` and `azro run` answer for a program, by the build
//! (slice R5: the interpreter is retired and nothing runs outside the native
//! entry). With the feature `llvm23-1` the native entry decides: a file it
//! refuses names the construct and its position; without the feature nothing
//! runs and every file is refused by `LLVM_NOT_COMPILED_IN`.

/// The first lines of the error stream when the native entry refuses
/// `file`: the diagnostic of the translation in the form of the discovery,
/// `construct` at its position, then the note that names `function`
/// (`"the top level of the file"` or `"the function `f`"`). `file` is the
/// entry as the command was given it; a diagnostic names it under the root
/// of its program, its folder, so by its name alone. Without the feature,
/// whatever the program holds, the refusal of the build.
#[cfg(feature = "llvm23-1")]
pub fn outside(function: &str, construct: &str, file: &str, line: u32, column: u32) -> String {
    let name = std::path::Path::new(file)
        .file_name()
        .map_or(file, |name| name.to_str().unwrap_or(file));
    format!("{name}:{line}:{column}: error: {construct}\n  in {function}\n")
}

#[cfg(not(feature = "llvm23-1"))]
pub fn outside(_: &str, _: &str, _: &str, _: u32, _: u32) -> String {
    llvm()
}

/// The first line of the refusal of the build without LLVM: the same for
/// every file, whatever it holds.
pub fn llvm() -> String {
    format!("error: {}\n", azro_cli::native::LLVM_NOT_COMPILED_IN)
}

/// The last line of that refusal: one next step.
#[cfg(feature = "llvm23-1")]
pub const NEXT_STEP: &str = "  → remove the construct, then rerun the command\n";
#[cfg(not(feature = "llvm23-1"))]
pub const NEXT_STEP: &str = "  → rebuild with `--features llvm23-1`\n";
