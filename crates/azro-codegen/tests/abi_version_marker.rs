//! The guard of the major version of the ABI at the link (`llvm23-1`): every
//! generated object references the version marker `azro_abi_version_1`
//! (`RUNTIME_ABI.md` 7), so a linker refuses to link it against a runtime
//! that does not define the marker, before anything runs. The lowering emits
//! the reference for every module, the entry unit and a unit that is not the
//! entry alike: the declaration of the marker, a private constant that holds
//! its address and `llvm.compiler.used`, which keeps the constant through the
//! default pipeline. The link step passes no option for the marker: the
//! reference in the object is the whole guard, and the check of R1 at run
//! time stands behind it.
//!
//! The stand-in of a runtime without the marker is built at test time with
//! the C compiler of the host (`CC`, else `cc`) and `ar`, in a folder under
//! the temporary folder of the host that leaves with the test: it defines
//! `main` and every service the lowered module declares, as data, and not
//! the marker. It is linked, never run.

#![cfg(feature = "llvm23-1")]

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::link::{LinkError, c_compiler, link_executable, locate_runtime_staticlib};
use azro_codegen::lower::{UnitRole, lower_module, lower_module_with_role};
use azro_codegen::{CompileOptions, CompiledSlice, Optimization, compile_slice};
use common::{PROGRAM_LIMIT_SECONDS, fixtures, recorded_case, run_program};
use inkwell::context::Context;

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The declaration of the marker, as every module holds one.
const MARKER: &str = "@azro_abi_version_1 = external constant i32";
/// The private constant that holds the address of the marker.
const REFERENCE: &str = "@azro.abi.version = private constant ptr @azro_abi_version_1";
/// The list that keeps the constant through the pipeline of optimisation, in
/// the section the code generator emits nothing of.
const USED: &str = "@llvm.compiler.used = appending global [1 x ptr] [ptr @azro.abi.version], \
                    section \"llvm.metadata\"";
/// The name of the archive of the stand-in of the runtime.
const STAND_IN_ARCHIVE: &str = "libazro_runtime_stand_in.a";

/// A folder under the temporary folder of the host, with a name unique to
/// the test, removed when the value leaves the scope.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(test: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "azro-abi-version-marker-{}-{test}",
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

/// The fixture of the tests and the standard output its program records.
fn fixture() -> (azro_ir::Module, &'static [u8]) {
    let name = "print_value_kinds";
    let recorded = recorded_case(name).expect("the recorded output of the fixture");
    let module = fixtures()
        .into_iter()
        .find(|(fixture, _)| *fixture == name)
        .expect("the fixture")
        .1;
    (module, recorded.stdout)
}

/// Compiles `module` at `optimization` into `dir`, named `tag`.
fn compile(
    module: &azro_ir::Module,
    optimization: Optimization,
    dir: &Path,
    tag: &str,
) -> CompiledSlice {
    let options = CompileOptions {
        optimization,
        out_dir: dir.to_path_buf(),
        stem: tag.to_owned(),
        target_triple: None,
    };
    compile_slice(module, &options)
        .unwrap_or_else(|error| panic!("{tag}: the module does not compile: {error}"))
}

/// The text `text` holds the reference to the marker once and exactly: the
/// declaration, the constant and the list, each on one line.
fn assert_reference(text: &str) {
    for line in [MARKER, REFERENCE, USED] {
        let found = text.lines().filter(|other| *other == line).count();
        assert_eq!(found, 1, "`{line}` is in the module once:\n{text}");
    }
    let declarations = text
        .lines()
        .filter(|line| line.starts_with("@azro_abi_version_1 "))
        .count();
    assert_eq!(
        declarations, 1,
        "the module declares the marker once:\n{text}"
    );
}

#[test]
fn every_module_references_the_version_marker() {
    let _guard = lock();
    let (module, _) = fixture();
    let context = Context::create();
    let lowered = lower_module(&context, &module).unwrap_or_else(|error| panic!("{error}"));
    lowered.verify().unwrap_or_else(|message| {
        panic!(
            "the LLVM verifier rejected the lowered module: {}",
            message.to_string()
        )
    });
    assert_reference(&lowered.print_to_string().to_string());
}

#[test]
fn a_unit_that_is_not_the_entry_references_the_version_marker_as_the_entry_does() {
    let _guard = lock();
    let (module, _) = fixture();
    let context = Context::create();
    let role = UnitRole {
        entry: false,
        exports: BTreeSet::new(),
    };
    let lowered = lower_module_with_role(&context, &module, &BTreeMap::new(), &role)
        .unwrap_or_else(|error| panic!("{error}"));
    lowered.verify().unwrap_or_else(|message| {
        panic!(
            "the LLVM verifier rejected the lowered module: {}",
            message.to_string()
        )
    });
    assert_reference(&lowered.print_to_string().to_string());
}

/// The reference survives both levels of optimisation: the text the module
/// has after the pipeline holds it, and the object names the marker.
#[test]
fn the_object_of_both_levels_of_optimisation_names_the_marker() {
    let _guard = lock();
    let (module, _) = fixture();
    let dir = TempDir::new("object");
    for (optimization, tag) in [
        (Optimization::None, "none"),
        (Optimization::Default, "default"),
    ] {
        let compiled = compile(&module, optimization, &dir.path, tag);
        assert_reference(&compiled.ir_before);
        assert_reference(&compiled.ir_after);
        let object = std::fs::read(&compiled.object_path).expect("the object file");
        assert!(
            object
                .windows(abi::ABI_VERSION_SYMBOL.len())
                .any(|window| window == abi::ABI_VERSION_SYMBOL.as_bytes()),
            "{tag}: the object names the marker"
        );
    }
}

/// The stand-in of a runtime that defines every service `text` declares and
/// not the marker: an archive of one C object, built with the C compiler of
/// the host and `ar` in a folder that leaves with it.
struct StandIn {
    dir: TempDir,
}

impl StandIn {
    /// Builds the stand-in of the module whose LLVM IR is `text`. The tests
    /// need the C compiler and `ar`, as every native test does.
    fn new(test: &str, text: &str) -> Self {
        let compiler = c_compiler();
        let started = Command::new(&compiler)
            .arg("--version")
            .output()
            .unwrap_or_else(|error| {
                panic!(
                    "the C compiler `{}` is not started: {error}",
                    compiler.to_string_lossy()
                )
            });
        assert!(
            started.status.success(),
            "`{}` is not a C compiler",
            compiler.to_string_lossy()
        );
        assert!(
            Command::new("ar").arg("--version").output().is_ok(),
            "`ar` is not found: the stand-in of the runtime cannot be built"
        );
        let dir = TempDir::new(test);
        let source = dir.path.join("stand_in.c");
        std::fs::write(&source, stand_in_source(text)).expect("the source is written");
        let object = dir.path.join("stand_in.o");
        let compiled = Command::new(&compiler)
            .arg("-c")
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .expect("the C compiler starts");
        assert!(
            compiled.status.success(),
            "the stand-in does not compile: {}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let archived = Command::new("ar")
            .arg("crs")
            .arg(dir.path.join(STAND_IN_ARCHIVE))
            .arg(&object)
            .output()
            .expect("ar starts");
        assert!(
            archived.status.success(),
            "the stand-in is not archived: {}",
            String::from_utf8_lossy(&archived.stderr)
        );
        Self { dir }
    }

    /// The archive of the runtime stand-in.
    fn archive(&self) -> PathBuf {
        self.dir.path.join(STAND_IN_ARCHIVE)
    }
}

/// The C source of the stand-in of the module whose LLVM IR is `text`: the
/// entry of the runtime and, as data, every service the module declares. A
/// definition of data satisfies the reference the linker resolves; the
/// stand-in is never run. The intrinsics and the functions of the C library
/// are left to the toolchain. The marker is not defined: it is the symbol the
/// stand-in must lack.
fn stand_in_source(text: &str) -> String {
    let mut source = String::from("int main(void) { return 0; }\n");
    for line in text.lines().filter(|line| line.starts_with("declare ")) {
        let start = line.find('@').expect("a declaration names its function");
        let name = line[start + 1..]
            .split(['(', ' '])
            .next()
            .unwrap_or_default();
        if !name.starts_with("azro_") || name == abi::ABI_VERSION_SYMBOL {
            continue;
        }
        source.push_str(&format!("int {name};\n"));
    }
    source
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

/// The principal outcome: the object of each level of optimisation does not
/// link against a runtime that defines everything it references but the
/// marker, and the error of the linker names the marker.
#[test]
fn the_object_does_not_link_against_a_runtime_without_the_marker() {
    let _guard = lock();
    let (module, _) = fixture();
    let dir = TempDir::new("without");
    for (optimization, tag) in [
        (Optimization::None, "none"),
        (Optimization::Default, "default"),
    ] {
        let compiled = compile(&module, optimization, &dir.path, tag);
        let stand_in = StandIn::new(tag, &compiled.ir_after);
        let program = dir.path.join(format!("prog-{tag}"));
        let error = link_executable(&compiled.object_path, stand_in.archive(), &program)
            .expect_err("a runtime without the marker is not linked");
        let LinkError::Failed { stderr, .. } = &error else {
            panic!("{tag}: the failure is the one of the linker: {error:?}");
        };
        println!("{tag}: the linker refuses the runtime without the marker:\n{stderr}");
        assert_marker_unresolved(stderr);
        assert!(!program.exists(), "{tag}: no executable is written");
    }
}

/// The same objects link against the runtime of the workspace and run: the
/// reference resolves to its marker.
#[test]
fn the_same_objects_link_against_the_runtime_and_run() {
    let _guard = lock();
    let (module, stdout) = fixture();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let dir = TempDir::new("with");
    for (optimization, tag) in [
        (Optimization::None, "none"),
        (Optimization::Default, "default"),
    ] {
        let compiled = compile(&module, optimization, &dir.path, tag);
        let program = dir.path.join(format!("prog-{tag}"));
        link_executable(&compiled.object_path, &runtime, &program)
            .unwrap_or_else(|error| panic!("{tag}: the link failed: {error}"));
        let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
        assert!(
            output.status.success(),
            "{tag}: the program ends well: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.stdout, stdout,
            "{tag}: the program prints what it records"
        );
    }
}
