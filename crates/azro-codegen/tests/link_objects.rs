//! The link of the objects of a program of several units
//! (`link_executables`) with the runtime static library: every object is on
//! the one command line of the C compiler of the host, in the order given and
//! before the runtime library; the executable produced runs; a missing object
//! or a missing library is reported before the compiler runs; the command of
//! a failed link names every object; an empty list reaches the linker; and
//! `link_executable` links one object as before.
//!
//! The fixtures are three C files compiled with the C compiler of the host
//! (`CC`, else `cc`) in a folder under the temporary folder of the host that
//! leaves with the test. `main.c` is the entry: it calls `helper(20)` and
//! prints it, then returns what `runtime_marker` returns. `helper.c` adds 2
//! to its argument. `runtime.c` is the stand-in of the runtime library, an
//! archive built with `ar`. Without a C compiler or without `ar` the tests
//! are skipped, never failed.

#![cfg(unix)]

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;

use azro_codegen::link::{LinkError, c_compiler, link_executable, link_executables};

const MAIN_C: &str = r#"
#include <stdio.h>
int helper(int);
int runtime_marker(void);
int main(void) {
    printf("%d\n", helper(20));
    return runtime_marker();
}
"#;

const HELPER_C: &str = r#"
int helper(int n) {
    return n + 2;
}
"#;

const RUNTIME_C: &str = r#"
int runtime_marker(void) {
    return 0;
}
"#;

/// What the entry prints: `helper(20)`.
const PRINTED: &[u8] = b"22\n";

/// A folder under the temporary folder of the host, with a name unique to
/// the test, removed when the value leaves the scope.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(test: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("azro-link-objects-{}-{test}", std::process::id()));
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

/// The fixtures of a test: the object of the entry, the object of the unit
/// it calls, the stand-in of the runtime library and the C compiler, all in
/// a folder under the temporary folder of the host.
struct Fixtures {
    dir: TempDir,
    compiler: OsString,
    main_object: PathBuf,
    helper_object: PathBuf,
    runtime: PathBuf,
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
            println!("skipped: `ar` is not found, the stand-in of the runtime cannot be built");
            return None;
        }
        let dir = TempDir::new(test);
        let (main_object, helper_object, runtime_object) = (
            dir.path.join("main.o"),
            dir.path.join("helper.o"),
            dir.path.join("runtime.o"),
        );
        for (name, text, object) in [
            ("main.c", MAIN_C, &main_object),
            ("helper.c", HELPER_C, &helper_object),
            ("runtime.c", RUNTIME_C, &runtime_object),
        ] {
            let source = dir.path.join(name);
            std::fs::write(&source, text).expect("the source is written");
            compile(&compiler, &source, object);
        }
        let runtime = dir.path.join("libazro_runtime_stand_in.a");
        let archived = Command::new("ar")
            .arg("crs")
            .arg(&runtime)
            .arg(&runtime_object)
            .output()
            .expect("ar starts");
        assert!(
            archived.status.success(),
            "the stand-in of the runtime is not built: {}",
            String::from_utf8_lossy(&archived.stderr)
        );
        Some(Self {
            dir,
            compiler,
            main_object,
            helper_object,
            runtime,
        })
    }

    fn program(&self, name: &str) -> PathBuf {
        self.dir.path.join(name)
    }

    /// The entry and the unit it calls in one object: the program of one
    /// module, as the one-object link receives it.
    fn one_object(&self) -> PathBuf {
        let source = self.dir.path.join("all.c");
        let object = self.dir.path.join("all.o");
        std::fs::write(&source, format!("{HELPER_C}{MAIN_C}")).expect("the source is written");
        compile(&self.compiler, &source, &object);
        object
    }
}

/// Links `objects` with the runtime into `program` and runs it: it prints
/// [`PRINTED`].
fn links_and_runs(fixtures: &Fixtures, objects: &[PathBuf], program: &Path) {
    link_executables(objects, &fixtures.runtime, program).expect("the link");
    assert_eq!(run(program).stdout, PRINTED);
}

#[test]
fn two_objects_link_in_the_order_given_and_run() {
    let Some(fixtures) = Fixtures::new("two-objects") else {
        return;
    };
    // The folder of the executable does not exist yet: the link creates it.
    let program = fixtures.program("out/prog");
    links_and_runs(
        &fixtures,
        &[fixtures.helper_object.clone(), fixtures.main_object.clone()],
        &program,
    );
}

#[test]
fn two_objects_link_in_the_other_order_and_run() {
    let Some(fixtures) = Fixtures::new("other-order") else {
        return;
    };
    let program = fixtures.program("prog");
    links_and_runs(
        &fixtures,
        &[fixtures.main_object.clone(), fixtures.helper_object.clone()],
        &program,
    );
}

#[test]
fn a_missing_object_is_reported_before_the_compiler_runs() {
    let Some(fixtures) = Fixtures::new("missing-object") else {
        return;
    };
    let missing = fixtures.dir.path.join("missing.o");
    let program = fixtures.program("prog");
    let error = link_executables(
        &[
            fixtures.helper_object.clone(),
            missing.clone(),
            fixtures.main_object.clone(),
        ],
        &fixtures.runtime,
        &program,
    )
    .expect_err("an object is missing");
    assert_eq!(error, LinkError::Input(missing.clone()));
    assert!(
        error.to_string().contains(&missing.display().to_string()),
        "the error names the missing object: {error}"
    );
    assert!(!program.exists(), "no executable is written");
}

#[test]
fn a_missing_runtime_is_reported_before_the_compiler_runs() {
    let Some(fixtures) = Fixtures::new("missing-runtime") else {
        return;
    };
    let missing = fixtures.dir.path.join("lib-missing.a");
    let program = fixtures.program("prog");
    let error = link_executables(
        &[fixtures.helper_object.clone(), fixtures.main_object.clone()],
        &missing,
        &program,
    )
    .expect_err("the runtime library is missing");
    assert_eq!(error, LinkError::Input(missing));
    assert!(!program.exists(), "no executable is written");
}

#[test]
fn a_failed_link_names_every_object_of_its_command() {
    let Some(fixtures) = Fixtures::new("failed-command") else {
        return;
    };
    // A file that is no object: the inputs are in place and the compiler is
    // the one that refuses the link.
    let not_an_object = fixtures.dir.path.join("not-an-object.o");
    std::fs::write(&not_an_object, "not an object\n").expect("the file is written");
    let program = fixtures.program("prog");
    let error = link_executables(
        &[
            fixtures.helper_object.clone(),
            not_an_object.clone(),
            fixtures.main_object.clone(),
        ],
        &fixtures.runtime,
        &program,
    )
    .expect_err("the compiler refuses a file that is no object");
    let LinkError::Failed { command, .. } = error else {
        panic!("the failure is the one of the compiler: {error:?}");
    };
    let compiler = fixtures.compiler.to_string_lossy();
    assert_eq!(
        command,
        format!(
            "{compiler} {} {} {} {} -o {} -lpthread -ldl -lm",
            fixtures.helper_object.display(),
            not_an_object.display(),
            fixtures.main_object.display(),
            fixtures.runtime.display(),
            program.display()
        )
    );
}

#[test]
fn an_empty_list_reaches_the_linker() {
    let Some(fixtures) = Fixtures::new("empty-list") else {
        return;
    };
    let program = fixtures.program("prog");
    let objects: [PathBuf; 0] = [];
    // No object defines `main`: the error is the one of the linker.
    let error = link_executables(&objects, &fixtures.runtime, &program)
        .expect_err("nothing defines the entry");
    assert!(
        matches!(error, LinkError::Failed { .. }),
        "the error is the one of the linker: {error:?}"
    );
    assert!(!program.exists(), "no executable is written");
}

#[test]
fn the_one_object_function_links_as_before() {
    let Some(fixtures) = Fixtures::new("one-object") else {
        return;
    };
    let program = fixtures.program("prog");
    link_executable(fixtures.one_object(), &fixtures.runtime, &program).expect("the link");
    assert_eq!(run(&program).stdout, PRINTED);
}
