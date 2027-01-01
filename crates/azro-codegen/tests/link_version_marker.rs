//! The guard of the major version of the ABI at the link, without LLVM: an
//! object that references the version marker `azro_abi_version_1`
//! (`RUNTIME_ABI.md` 7) does not link against a runtime that does not define
//! it, the same object links and runs against a runtime that defines it, and
//! an object without the reference links against either. The reference in the
//! generated object is the whole guard and the link step adds nothing to it:
//! the lowering emits the reference in every object, which
//! `abi_version_marker.rs` proves under LLVM; the link step passes no option
//! for the marker.
//!
//! The fixtures are C files compiled with the C compiler of the host (`CC`,
//! else `cc`) in a folder under the temporary folder of the host that leaves
//! with the test, as in `link_objects.rs`. `reference.c` is an object as the
//! lowering emits one: it holds the address of the marker in a static
//! constant that `__attribute__((used))` keeps in the object, which is what
//! `llvm.compiler.used` does for the lowering. `plain.c` is the same program
//! without the reference. Two stand-ins of the runtime library are archives
//! built with `ar`: one defines the marker, the other does not. Without a C
//! compiler or without `ar` the tests are skipped, never failed.

#![cfg(unix)]

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

use azro_codegen::abi;
use azro_codegen::link::{LinkError, c_compiler, link_executable};

/// The program of the two objects: it prints what `runtime_marker` returns.
const MAIN_C: &str = r#"
#include <stdio.h>
int runtime_marker(void);
int main(void) {
    printf("%d\n", runtime_marker());
    return 0;
}
"#;

/// The reference of a generated object to the version marker (ABI 7): the
/// address of the marker in a static constant that the compiler keeps.
const REFERENCE_C: &str = r#"
extern const int azro_abi_version_1;
static const int *const azro_abi_version_ref __attribute__((used)) = &azro_abi_version_1;
"#;

/// A runtime that defines the version marker, with the value 1.4.
const RUNTIME_WITH_MARKER_C: &str = r#"
const int azro_abi_version_1 = (1 << 16) | 4;
int runtime_marker(void) {
    return 7;
}
"#;

/// A runtime that does not define the version marker.
const RUNTIME_WITHOUT_MARKER_C: &str = r#"
int runtime_marker(void) {
    return 7;
}
"#;

/// What the program prints: `runtime_marker()`.
const PRINTED: &[u8] = b"7\n";

/// A folder under the temporary folder of the host, with a name unique to
/// the test, removed when the value leaves the scope.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(test: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "azro-link-version-marker-{}-{test}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("the temporary folder is created");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Whether `program` can be started (it is asked for its version).
fn starts(program: impl AsRef<OsStr>) -> bool {
    Command::new(program).arg("--version").output().is_ok()
}

/// Compiles `source` into `object`; panics with what the compiler wrote when
/// the source does not compile.
fn compile(compiler: &OsStr, source: &Path, object: &Path) {
    let compiled = Command::new(compiler)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(object)
        .output()
        .expect("the C compiler starts");
    assert!(
        compiled.status.success(),
        "{} does not compile: {}",
        source.display(),
        String::from_utf8_lossy(&compiled.stderr)
    );
}

/// Builds the archive `archive` from `object`; panics when `ar` fails.
fn archive(archive: &Path, object: &Path) {
    let archived = Command::new("ar")
        .arg("crs")
        .arg(archive)
        .arg(object)
        .output()
        .expect("ar starts");
    assert!(
        archived.status.success(),
        "{} is not built: {}",
        archive.display(),
        String::from_utf8_lossy(&archived.stderr)
    );
}

/// Runs `program`; panics when it does not end well.
fn run(program: &Path) -> std::process::Output {
    let run = Command::new(program).output().expect("the program starts");
    assert!(
        run.status.success(),
        "{} does not end well: {}",
        program.display(),
        String::from_utf8_lossy(&run.stderr)
    );
    run
}

/// The fixtures of a test: an object with the reference to the marker, the
/// same object without it, the two stand-ins of the runtime library, in a
/// folder under the temporary folder of the host.
struct Fixtures {
    dir: TempDir,
    reference_object: PathBuf,
    plain_object: PathBuf,
    runtime_with_marker: PathBuf,
    runtime_without_marker: PathBuf,
}

impl Fixtures {
    /// Builds the fixtures for the test `test`; `None`, with the reason
    /// printed, when the host has no C compiler or no `ar`.
    fn new(test: &str) -> Option<Self> {
        let compiler = c_compiler();
        if !starts(&compiler) {
            println!(
                "skipped: the C compiler `{}` is not found",
                compiler.to_string_lossy()
            );
            return None;
        }
        if !starts("ar") {
            println!("skipped: `ar` is not found, the stand-ins of the runtime cannot be built");
            return None;
        }
        let dir = TempDir::new(test);
        let (reference_object, plain_object, with_marker, without_marker) = (
            dir.path.join("reference.o"),
            dir.path.join("plain.o"),
            dir.path.join("runtime_with_marker.o"),
            dir.path.join("runtime_without_marker.o"),
        );
        for (name, text, object) in [
            (
                "reference.c",
                format!("{REFERENCE_C}{MAIN_C}"),
                &reference_object,
            ),
            ("plain.c", MAIN_C.to_owned(), &plain_object),
            (
                "runtime_with_marker.c",
                RUNTIME_WITH_MARKER_C.to_owned(),
                &with_marker,
            ),
            (
                "runtime_without_marker.c",
                RUNTIME_WITHOUT_MARKER_C.to_owned(),
                &without_marker,
            ),
        ] {
            let source = dir.path.join(name);
            std::fs::write(&source, text).expect("the source is written");
            compile(&compiler, &source, object);
        }
        let runtime_with_marker = dir.path.join("libazro_runtime_with_marker.a");
        let runtime_without_marker = dir.path.join("libazro_runtime_without_marker.a");
        archive(&runtime_with_marker, &with_marker);
        archive(&runtime_without_marker, &without_marker);
        Some(Self {
            dir,
            reference_object,
            plain_object,
            runtime_with_marker,
            runtime_without_marker,
        })
    }

    fn program(&self, name: &str) -> PathBuf {
        self.dir.path.join(name)
    }
}

/// The linker refused an unresolved symbol and named the marker. Its text
/// differs per linker (`undefined reference to` in GNU ld, `undefined
/// symbol:` in lld and in mold), so the two words every linker writes are
/// checked, without case.
fn assert_marker_unresolved(stderr: &str) {
    let lower = stderr.to_ascii_lowercase();
    assert!(
        lower.contains("undefined"),
        "the linker refuses an unresolved symbol:\n{stderr}"
    );
    assert!(
        lower.contains(abi::ABI_VERSION_SYMBOL),
        "the linker names the version marker:\n{stderr}"
    );
}

#[test]
fn an_object_that_references_the_marker_does_not_link_against_a_runtime_without_it() {
    let Some(fixtures) = Fixtures::new("without") else {
        return;
    };
    let program = fixtures.program("prog");
    let error = link_executable(
        &fixtures.reference_object,
        &fixtures.runtime_without_marker,
        &program,
    )
    .expect_err("a runtime that does not define the marker is refused");
    let LinkError::Failed { stderr, .. } = &error else {
        panic!("the failure is the one of the linker: {error:?}");
    };
    assert_marker_unresolved(stderr);
    assert!(!program.exists(), "no executable is written");
}

#[test]
fn the_same_object_links_and_runs_against_a_runtime_that_defines_the_marker() {
    let Some(fixtures) = Fixtures::new("with") else {
        return;
    };
    let program = fixtures.program("prog");
    link_executable(
        &fixtures.reference_object,
        &fixtures.runtime_with_marker,
        &program,
    )
    .expect("the link");
    assert_eq!(run(&program).stdout, PRINTED);
}

/// The link step alone refuses nothing: an object without the reference
/// links against the runtime that lacks the marker. The reference the
/// lowering puts in every object is the guard.
#[test]
fn an_object_without_the_reference_links_against_a_runtime_without_the_marker() {
    let Some(fixtures) = Fixtures::new("no-reference") else {
        return;
    };
    for runtime in [
        &fixtures.runtime_without_marker,
        &fixtures.runtime_with_marker,
    ] {
        let program = fixtures.program("prog");
        link_executable(&fixtures.plain_object, runtime, &program).expect("the link");
        assert_eq!(run(&program).stdout, PRINTED);
        let _ = std::fs::remove_file(&program);
    }
}
