//! The link step of the first slice (AZ-0023): the generated object(s) of a
//! program and the static library of `azro-runtime` become a native
//! executable with the C compiler of the host (RUNTIME_ABI.md 4.2: the
//! runtime library owns `main`; the object of the entry exports
//! `azro_program_main` and nothing else).
//!
//! [`link_executable`] links one object, the program of one module.
//! [`link_executables`] links the objects of the units of a program of
//! several modules, in the order the build gives them (MULTI_FILE_BUILD.md
//! 10: the entry last).
//!
//! Needs no LLVM and no Inkwell: it runs wherever a C compiler and the
//! runtime's `libazro_runtime.a` exist.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The C compiler the link step uses, from `CC` or `cc`.
#[must_use]
pub fn c_compiler() -> std::ffi::OsString {
    std::env::var_os("CC").unwrap_or_else(|| "cc".into())
}

/// The name of the static library cargo builds for `azro-runtime`.
pub const RUNTIME_STATICLIB_DIR: &str = "build/azro-runtime";
/// The stem of the static library cargo builds for `azro-runtime`.
pub const RUNTIME_STATICLIB_STEM: &str = "libazro_runtime";

/// Locates the static library cargo built for `azro-runtime` when the crate is
/// a dev-dependency of the running test: `AZRO_RUNTIME_STATICLIB` when set,
/// else the newest `libazro_runtime-<hash>.a` under the cargo build directory
/// of the runtime, searched under `<target>/<profile>/` and
/// `<target>/<profile>/build/azro-runtime/*/out/`, relative to the running
/// executable (`azroc build` and `azroc run` find it the same way).
pub fn locate_runtime_staticlib() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("AZRO_RUNTIME_STATICLIB") {
        let path = PathBuf::from(path);
        if path.is_file() {
            return Ok(path);
        }
        return Err(format!(
            "AZRO_RUNTIME_STATICLIB does not name a file: {}",
            path.display()
        ));
    }
    let exe = std::env::current_exe().map_err(|error| format!("current_exe: {error}"))?;
    let mut candidates: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    let mut consider = |path: &std::path::Path| {
        let is_lib = path.extension().is_some_and(|extension| extension == "a")
            && path
                .file_stem()
                .and_then(|stem| stem.to_str())
                .and_then(|stem| stem.strip_prefix(RUNTIME_STATICLIB_STEM))
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('-'));
        if is_lib {
            let modified = std::fs::metadata(path).and_then(|meta| meta.modified());
            candidates.push((
                modified.unwrap_or(std::time::UNIX_EPOCH),
                path.to_path_buf(),
            ));
        }
    };
    // `<target>/<profile>/` and `<target>/<profile>/build/azro-runtime/*/out/`,
    // relative to the running executable: a test of the workspace, or the
    // `azroc` a build produced.
    for profile_dir in exe.ancestors().skip(1).take(6) {
        if let Ok(files) = std::fs::read_dir(profile_dir) {
            for file in files.flatten() {
                consider(&file.path());
            }
        }
        let Ok(entries) = std::fs::read_dir(profile_dir.join(RUNTIME_STATICLIB_DIR)) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(files) = std::fs::read_dir(entry.path().join("out")) else {
                continue;
            };
            for file in files.flatten() {
                consider(&file.path());
            }
        }
    }
    candidates.sort();
    candidates
        .pop()
        .map(|(_, path)| path)
        .ok_or_else(|| format!("no {RUNTIME_STATICLIB_STEM}*.a near {}", exe.display()))
}

/// A failure of [`link_executable`] or [`link_executables`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkError {
    /// An object, the runtime library or the output path is not valid UTF-8
    /// or an object or the library is missing.
    Input(PathBuf),
    /// The link step is implemented for Unix with a C compiler of the GNU or
    /// LLVM family only in this slice.
    UnsupportedPlatform,
    /// The C compiler could not be started; the string is the error.
    Start(String),
    /// The C compiler failed: its command, its status and its output.
    Failed {
        /// The command that failed.
        command: String,
        /// The exit status when it exited.
        status: Option<i32>,
        /// What the compiler wrote to its standard error.
        stderr: String,
    },
}

impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Input(path) => write!(
                f,
                "cannot link: {} is missing or not a valid UTF-8 path",
                path.display()
            ),
            Self::UnsupportedPlatform => write!(
                f,
                "the link step of the first slice needs a Unix host with a GNU or LLVM linker"
            ),
            Self::Start(error) => write!(f, "cannot start the C compiler: {error}"),
            Self::Failed {
                command,
                status,
                stderr,
            } => {
                let status = status.map_or_else(|| String::from("no status"), |s| s.to_string());
                write!(f, "the link step failed ({status}): {command}\n{stderr}")
            }
        }
    }
}

impl std::error::Error for LinkError {}

/// Links `object` and the runtime static library into `output` with the C
/// compiler of the host: `cc <object> <libazro_runtime.a> -o <output>
/// -lpthread -ldl -lm`, plus `-Wl,--undefined=azro_abi_version_1` where the
/// linker understands it (7: generated code cannot link against a runtime of
/// another major version).
pub fn link_executable(
    object: impl AsRef<Path>,
    runtime_staticlib: impl AsRef<Path>,
    output: impl AsRef<Path>,
) -> Result<(), LinkError> {
    link_executables(&[object], runtime_staticlib, output)
}

/// Links the `objects` of a program and the runtime static library into
/// `output` with the C compiler of the host, on one command line:
/// `cc <object>... <libazro_runtime.a> -o <output> -lpthread -ldl -lm`, plus
/// `-Wl,--undefined=azro_abi_version_1` where the linker understands it, as
/// [`link_executable`] does.
///
/// The objects come in the order the build gives them: the units of the
/// program, the entry last. Every object and the library are checked to be
/// files before the C compiler runs; the first one missing is
/// [`LinkError::Input`]. An empty list is not refused here: a caller that
/// links nothing gets the error of the linker ([`LinkError::Failed`]).
pub fn link_executables(
    objects: &[impl AsRef<Path>],
    runtime_staticlib: impl AsRef<Path>,
    output: impl AsRef<Path>,
) -> Result<(), LinkError> {
    #[cfg(unix)]
    {
        link_unix(objects, runtime_staticlib.as_ref(), output.as_ref())
    }
    #[cfg(not(unix))]
    {
        let _ = (objects, runtime_staticlib, output);
        Err(LinkError::UnsupportedPlatform)
    }
}

#[cfg(unix)]
fn link_unix(objects: &[impl AsRef<Path>], runtime: &Path, output: &Path) -> Result<(), LinkError> {
    let objects: Vec<&Path> = objects.iter().map(AsRef::as_ref).collect();
    for path in objects.iter().copied().chain(std::iter::once(runtime)) {
        if !path.is_file() {
            return Err(LinkError::Input(path.to_path_buf()));
        }
    }
    if output.to_str().is_none() {
        return Err(LinkError::Input(output.to_path_buf()));
    }
    if let Some(parent) = output
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        std::fs::create_dir_all(parent).map_err(|_| LinkError::Input(output.to_path_buf()))?;
    }
    let compiler = c_compiler();
    let mut command = Command::new(&compiler);
    command
        .args(objects.iter().copied())
        .arg(runtime)
        .arg("-o")
        .arg(output)
        .arg("-lpthread")
        .arg("-ldl")
        .arg("-lm");
    if cfg!(any(target_env = "gnu", target_env = "musl")) {
        command.arg(format!(
            "-Wl,--undefined={}",
            crate::abi::ABI_VERSION_SYMBOL
        ));
    }
    let result = command
        .output()
        .map_err(|error| LinkError::Start(format!("{}: {error}", compiler.to_string_lossy())))?;
    if result.status.success() {
        return Ok(());
    }
    Err(LinkError::Failed {
        command: command_line(&compiler, &objects, runtime, output),
        status: result.status.code(),
        stderr: String::from_utf8_lossy(&result.stderr).into_owned(),
    })
}

/// The command of a failed link on one line: the compiler, every object in
/// the order given, the runtime library, the output and the libraries.
#[cfg(unix)]
fn command_line(
    compiler: &std::ffi::OsStr,
    objects: &[&Path],
    runtime: &Path,
    output: &Path,
) -> String {
    let mut words: Vec<String> = objects
        .iter()
        .map(|object| object.display().to_string())
        .collect();
    words.extend([
        runtime.display().to_string(),
        String::from("-o"),
        output.display().to_string(),
        String::from("-lpthread"),
        String::from("-ldl"),
        String::from("-lm"),
    ]);
    format!("{} {}", compiler.to_string_lossy(), words.join(" "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg(unix)]
    fn a_missing_object_is_reported_before_the_compiler_runs() {
        let dir = std::env::temp_dir().join(format!("azro-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let error = link_executable(dir.join("a.o"), dir.join("lib.a"), dir.join("prog"));
        assert!(matches!(error, Err(LinkError::Input(_))));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
