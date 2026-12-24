//! Negative tests of the confinement of `Rooted<T>`: the refusals of the
//! compiler, bound by fixtures that this test compiles itself.
//!
//! The two fixtures are the lines of the doctests `compile_fail` of
//! `explicit::thread`, each wrapped in a function: a library that passes a
//! `Rooted<u8>` to `transfer`, and one that shares it through `share_scoped`.
//! Each test writes its fixture into a temporary directory and compiles it as a
//! library with the `rustc` of the `PATH`, against the rlib of the runtime that
//! cargo built for this test executable.
//!
//! The fixtures are libraries so that nothing is linked. An executable whose lines
//! type-check reaches the link step and fails there on the `main` that the rlib
//! exports (`lib.rs`), an error that carries no code: a doctest `compile_fail`
//! passes as soon as its executable fails to build, whatever the reason and
//! whatever its expected code, so the doctests of the crate bind nothing.
//!
//! Each refusal is asserted as E0277 with no other error, `Rooted<u8>` named as
//! neither `Send` nor `Sync`. A control fixture with the same imports and a legal
//! use of the handle must compile with the exit code 0, so that no test passes
//! because nothing compiles.

use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

/// The lines of the doctest of `transfer` (`explicit/thread.rs`): a library that
/// passes a root to the service of transfer.
const TRANSFER_FIXTURE: &str = r#"use azro_runtime::AzroThread;
use azro_runtime::explicit::rooted::{ManagedRef, Rooted};
use azro_runtime::explicit::thread::transfer;

pub fn refuses() {
    let mut ctx = AzroThread::new(1000);
    let rooted = Rooted::<u8>::register(&mut ctx, ManagedRef::from_bits(8));
    let handle = transfer(&mut ctx, rooted, |rooted| rooted.handle());
    let _ = handle;
}
"#;

/// The lines of the doctest of the share (`explicit/thread.rs`): a library that
/// shares a root through `share_scoped`.
const SHARE_FIXTURE: &str = r#"use azro_runtime::AzroThread;
use azro_runtime::explicit::rooted::{ManagedRef, Rooted};
use azro_runtime::explicit::thread::share_scoped;

pub fn refuses() {
    let mut ctx = AzroThread::new(1000);
    let rooted = Rooted::<u8>::register(&mut ctx, ManagedRef::from_bits(8));
    let handle = share_scoped(&rooted, |rooted| rooted.handle());
    let _ = handle;
}
"#;

/// The control: the same imports as the two refusals, and a legal use of the
/// handle, which stays on the thread that registered it. What crosses a transfer
/// is `Send`; what is shared is `Sync`.
const CONTROL_FIXTURE: &str = r#"use azro_runtime::AzroThread;
use azro_runtime::explicit::rooted::{ManagedRef, Rooted};
use azro_runtime::explicit::thread::{share_scoped, transfer};

pub fn legal() {
    let mut ctx = AzroThread::new(1000);
    let rooted = Rooted::<u8>::register(&mut ctx, ManagedRef::from_bits(8));
    let _handle = rooted.handle();
    let _doubled = share_scoped(&7u8, |value| *value * 2);
    let _sent = transfer(&mut ctx, 7u8, |value| value);
    let _status = rooted.remove(&mut ctx);
}
"#;

#[test]
fn a_root_passed_to_transfer_is_refused_as_not_send() {
    let dir = FixtureDir::new("transfer");
    let fixture = dir.fixture("transfer.rs", TRANSFER_FIXTURE);
    let output = compile(&fixture);
    assert_refusal(
        &output,
        "`transfer` accepted a `Rooted<u8>`",
        "sent",
        "Send",
        "transfer",
    );
}

#[test]
fn a_root_shared_through_share_scoped_is_refused_as_not_sync() {
    let dir = FixtureDir::new("share-scoped");
    let fixture = dir.fixture("share_scoped.rs", SHARE_FIXTURE);
    let output = compile(&fixture);
    assert_refusal(
        &output,
        "`share_scoped` accepted a shared `Rooted<u8>`",
        "shared",
        "Sync",
        "share_scoped",
    );
}

#[test]
fn the_control_fixture_with_the_same_imports_compiles_with_the_exit_code_0() {
    let dir = FixtureDir::new("control");
    let fixture = dir.fixture("control.rs", CONTROL_FIXTURE);
    let output = compile(&fixture);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(0),
        "the control fixture must compile with the exit code 0; if it does not, \
         no refusal can be trusted:\n{stderr}"
    );
    assert!(error_codes(&stderr).is_empty(), "{stderr}");
}

/// Asserts that the compiler refused the fixture with E0277 and with no other
/// error, naming `Rooted<u8>` as neither `Send` nor `Sync` (`trait_name`):
/// `accepted` says what the fixture asks for, `what` how the compiler refuses
/// it (`sent` or `shared`), and `service` the function whose bound refuses.
fn assert_refusal(output: &Output, accepted: &str, what: &str, trait_name: &str, service: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_ne!(
        output.status.code(),
        Some(0),
        "the fixture compiled: {accepted}, so the compiler does not confine the root"
    );
    assert_eq!(
        error_codes(&stderr),
        ["E0277"],
        "the compiler must refuse with E0277 and with no other error:\n{stderr}"
    );
    let help = format!("within `Rooted<u8>`, the trait `{trait_name}` is not implemented");
    assert!(
        stderr.contains(&help),
        "`Rooted<u8>` must be named as not `{trait_name}`:\n{stderr}"
    );
    let message = format!("error[E0277]: `*mut u8` cannot be {what} between threads safely");
    assert!(
        stderr.contains(&message),
        "the refusal of the compiler is not the one expected:\n{stderr}"
    );
    let bound = format!("required by a bound in `{service}`");
    assert!(
        stderr.contains(&bound),
        "the refusal must come from `{service}`:\n{stderr}"
    );
}

/// The codes of the errors that the compiler reported, in the order of its output.
fn error_codes(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter_map(|line| line.strip_prefix("error[")?.split(']').next())
        .collect()
}

/// A directory for the fixtures of one test, removed when the test ends, a panic
/// included.
struct FixtureDir(PathBuf);

impl FixtureDir {
    /// A new directory under the directory of the temporary files of the system.
    fn new(tag: &str) -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("the clock is after the UNIX epoch")
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("azro-runtime-{tag}-{}-{nonce}", std::process::id()));
        // Not `create_dir_all`: the directory must be new, or the call fails.
        fs::create_dir(&path).unwrap_or_else(|error| {
            panic!(
                "the directory `{}` of the fixtures cannot be created: {error}",
                path.display()
            )
        });
        Self(path)
    }

    /// Writes `source` into the fixture `name` of the directory.
    fn fixture(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, source).unwrap_or_else(|error| {
            panic!(
                "the fixture `{}` cannot be written: {error}",
                path.display()
            )
        });
        path
    }
}

impl Drop for FixtureDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The artifacts that cargo built for this test executable: the rlib of the
/// runtime, and where to look for the crates that the runtime depends on.
struct BuildDir {
    rlib: PathBuf,
    search_paths: Vec<PathBuf>,
}

impl BuildDir {
    /// Finds them from the path of this test executable; no path is written here.
    ///
    /// Cargo puts its artifacts next to the test executable, in one directory of
    /// all the artifacts (the layout of `deps`), or in `build/<package>/<unit>/out`
    /// (the layout of cargo 1.100.1), where the rlib of the runtime is in a unit
    /// of the same package, and the crates it depends on in units of any package.
    fn of_this_executable() -> Self {
        let exe = std::env::current_exe().unwrap_or_else(|error| {
            panic!("the path of this test executable cannot be read: {error}")
        });
        let own = exe.parent().filter(|dir| dir.is_dir()).unwrap_or_else(|| {
            panic!(
                "this test executable, `{}`, is not in a directory",
                exe.display()
            )
        });
        let mut candidates = rlibs_in(own).unwrap_or_default();
        let mut search_paths = vec![own.to_path_buf()];
        if own.file_name() == Some(OsStr::new("out"))
            && let Some(package) = own.parent().and_then(Path::parent)
        {
            for unit in entries(package).unwrap_or_default() {
                candidates.extend(rlibs_in(&unit.join("out")).unwrap_or_default());
            }
            if let Some(build) = package.parent() {
                search_paths = out_dirs_of(build);
            }
        }
        if candidates.is_empty() {
            panic!(
                "no rlib of the runtime (`libazro_runtime-*.rlib`) was found next to this \
                 test executable, `{}`: `{}` and the units of the same package were \
                 searched. The tests compile their fixtures against the rlib that cargo \
                 built for them: run them through `cargo test`",
                exe.display(),
                own.display()
            );
        }
        Self {
            rlib: newest(candidates),
            search_paths,
        }
    }
}

/// The entries of `dir`, in the order of the file system.
fn entries(dir: &Path) -> io::Result<Vec<PathBuf>> {
    fs::read_dir(dir)?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect()
}

/// The rlibs of the runtime (`libazro_runtime-*.rlib`) that are in `dir`.
fn rlibs_in(dir: &Path) -> io::Result<Vec<PathBuf>> {
    Ok(entries(dir)?
        .into_iter()
        .filter(|path| {
            path.file_name()
                .and_then(OsStr::to_str)
                .is_some_and(|name| name.starts_with("libazro_runtime-") && name.ends_with(".rlib"))
        })
        .collect())
}

/// The `out` directories of the units of every package of `build`.
fn out_dirs_of(build: &Path) -> Vec<PathBuf> {
    entries(build)
        .unwrap_or_default()
        .into_iter()
        .flat_map(|package| entries(&package).unwrap_or_default())
        .map(|unit| unit.join("out"))
        .filter(|dir| dir.is_dir())
        .collect()
}

/// The candidate that cargo wrote last: the rlib of the latest build. The
/// candidates are the units of the package in the directory of one profile (the
/// library of the dev profile and the one of the test profile, for example),
/// and the test executable was built after the rlib it links. A unit built
/// later, by another command that runs at the same time, is a limit: it has
/// the same sources and another profile.
fn newest(candidates: Vec<PathBuf>) -> PathBuf {
    candidates
        .into_iter()
        .max_by_key(|rlib| {
            fs::metadata(rlib)
                .and_then(|metadata| metadata.modified())
                .map_or(0, |time| {
                    time.duration_since(UNIX_EPOCH)
                        .map_or(0, |since| since.as_nanos())
                })
        })
        .expect("one candidate at least")
}

/// Compiles `fixture` as a library against the rlib of the runtime, with the
/// `rustc` of the `PATH`: the exit status and the output of the compiler come
/// back untouched. Nothing is linked.
fn compile(fixture: &Path) -> Output {
    let build = BuildDir::of_this_executable();
    // Shown with the output of a failing test: the rlib the fixture was compiled against.
    eprintln!(
        "the fixture is compiled against the rlib {}",
        build.rlib.display()
    );
    let out_dir = fixture
        .parent()
        .filter(|dir| dir.is_dir())
        .unwrap_or_else(|| panic!("the fixture `{}` is not in a directory", fixture.display()));
    let mut search_args = Vec::new();
    for dir in &build.search_paths {
        search_args.push("-L".to_owned());
        search_args.push(format!("dependency={}", dir.display()));
    }
    let mut command = Command::new("rustc");
    command
        // The edition of the workspace (its root `Cargo.toml`).
        .arg("--edition=2024")
        .arg("--crate-type=lib")
        .arg("--out-dir")
        .arg(out_dir)
        .arg("--extern")
        .arg(format!("azro_runtime={}", build.rlib.display()))
        .args(&search_args)
        .arg(fixture);
    match command.output() {
        Ok(output) => output,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            panic!(
                "`rustc` was not found on the `PATH`, so the fixture `{}` cannot be \
                 compiled: {error}. The tests need the rustc of the toolchain that built \
                 the runtime",
                fixture.display()
            )
        }
        Err(error) => panic!(
            "`rustc` could not be run on `{}`: {error}",
            fixture.display()
        ),
    }
}
