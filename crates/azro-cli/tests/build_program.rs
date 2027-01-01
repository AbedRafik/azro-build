//! `azroc build` and `azroc run` of a program of several files (AZ-0307):
//! three files with two imports build ONE executable, which runs the whole
//! program; `azroc run` of the same entry prints what the program prints;
//! the folder of the objects is gone after the build, the work folder being
//! temporary as for one file; a file alone keeps its output path and its
//! message; a program refused by the discovery or by the translation of one
//! of its units builds nothing and runs nothing, naming the file at fault.
//! The result a unit declares `-> list` or `-> dict` reaches its importers
//! as that collection (AZ-0314): a program whose entry calls
//! `make().append(1)` on an imported function builds and runs.
//! The units are lowered in parallel since AZ-0122: `azroc build -j <n>`
//! with several jobs, more jobs than units, or `-j 0` builds the executable
//! of one job, with the same objects byte for byte; a unit the lowering
//! refuses is named with several jobs as with one, and no executable is
//! written.
//! A VERIFIED entry that imports a unit of its program is gated by the driver
//! once, with its units (AZ-0319): the commands build and run it, and a
//! verified entry the gate refuses keeps the refusal of the commands.

#![cfg(feature = "llvm23-1")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Mutex, MutexGuard};

use azro_codegen::program::{ProgramCodegenError, TranslatedProgram};
use azro_codegen::{CodegenError, LoweringError, OBJECT_EXTENSION};

/// `mathx.az`: `add`, which the unit exports.
const MATHX: &str = "fn add(a: int, b: int) -> int:\n    a + b\n\nexport add\n";

/// `util.az`: it imports `mathx` for `add`, which `greet` calls, and exports
/// `greet`.
const UTIL: &str = "import mathx\n\nfn greet(name: str) -> str:\n    let n = mathx.add(2, 3)\n    \
                    $\"Hello, $name! ${n}\"\n\nexport greet\n";

/// `main.az`: it imports `util` and calls `util.greet("world")`.
const MAIN: &str = "import util\n\n? util.greet(\"world\")\n";

/// What the program of the three files prints.
const LINES: &str = "Hello, world! 5\n";

/// `mathx.az` of the declared collections: `make`, which the unit exports
/// and whose result is declared `-> list`.
const LISTS: &str = "fn make() -> list:\n    [1, 2]\n\nexport make\n";

/// `util.az` of the declared collections: it imports `mathx`, appends to a
/// list `make` gives, and exports `grown` and `settings`, whose result is
/// declared `-> dict`.
const SETTINGS: &str = "import mathx\n\nfn grown() -> int:\n    let xs = mathx.make()\n    \
                        xs.append(3)\n    len(xs)\n\nfn settings() -> dict:\n    {\"a\": 1}\n\n\
                        export grown\nexport settings\n";

/// `main.az` of the declared collections: `make().append(1)` on the function
/// of a `from` import, a list bound then appended to, the function of a unit
/// that appends to the list another unit gives, and a dict read as one.
const DECLARED: &str = "import util\nfrom mathx import make\n\nmake().append(1)\nxs = make()\n\
                        xs.append(5)\n? len(xs)\n? util.grown()\n? len(util.settings())\n\
                        ? util.settings()[\"a\"]\n";

/// What the program of the declared collections prints: the length of the
/// list after its append, the length the unit computes, the length of the
/// dict and the value at its key.
const DECLARED_LINES: &str = "3\n3\n1\n1\n";

/// `util.az` of a unit the lowering refuses: `joined` concatenates a string
/// literal with an element read from a list. On an ordinary file the
/// translation admits the concatenation of a `str` with a box and builds
/// `dyn.binop AZOP_ADD`; the string analysis of the Typed IR does not prove
/// the element a string box on every edge, so the lowering refuses that
/// operation, where the parallel build decides what to answer.
const JOINED: &str = "import mathx\n\nfn joined() -> int:\n    xs = [\"a\"]\n    ? \"x\" + xs[0]\n    \
                      1\n\nexport joined\n";

/// `main.az` that calls `util.joined`: with `JOINED`, the program whose
/// second unit is refused.
const JOINING: &str = "import util\n\n? util.joined()\n";

/// `main.az` whose own body the lowering refuses: the same concatenation.
const JOINING_ENTRY: &str = "import util\n\nxs = [\"a\"]\n? \"x\" + xs[0]\n";
/// `util.az` of the verified entries below: `double`, which the unit exports.
const DOUBLE: &str = "fn double(x: int) -> int:\n    x + x\n\nexport double\n";

/// A verified entry that imports `util` and calls its export. The gate of a
/// file alone refuses its import: inside its program, the gate binds the unit.
const VERIFIED_ENTRY: &str = "@verify contracts\n\nimport util\n\n? util.double(2)\n";

/// What the program of the verified entry prints: `util.double(2)`.
const DOUBLE_LINE: &str = "4\n";

fn temp_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("azroc-build-program-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder");
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace('\r', "")
}

/// Writes the program of three files into `dir`: `mathx.az`, `util.az` and
/// the entry `main.az`, which it returns.
fn three_files(dir: &Path) -> PathBuf {
    fs::write(dir.join("mathx.az"), MATHX).expect("the unit is written");
    fs::write(dir.join("util.az"), UTIL).expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, MAIN).expect("the entry is written");
    entry
}

/// `azroc` with `args`, with piped streams.
fn azroc(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_azroc"))
        .args(args)
        .output()
        .expect("`azroc` runs")
}

/// The names of the entries of `dir`, sorted.
fn entries(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir)
        .expect("the folder is read")
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

/// The names of the folders of the work files a build of this process left
/// in the folder of temporary files: `azroc build` names each after the
/// process that builds.
fn work_folders_left() -> Vec<String> {
    let prefix = format!("azroc-build-{}-", std::process::id());
    fs::read_dir(std::env::temp_dir())
        .map(|entries| {
            entries
                .flatten()
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .filter(|name| name.starts_with(&prefix))
                .collect()
        })
        .unwrap_or_default()
}

/// The lock of the tests that build or run a program in this process: the
/// folder of the work files of a build is named after this process
/// ([`work_folders_left`]) and the gate counts its runs for the whole
/// process, so two such tests at once would read each other's work. The
/// tests the lock covers take it for their whole run.
static IN_PROCESS: Mutex<()> = Mutex::new(());

/// Holds [`IN_PROCESS`] for the test that calls it.
fn in_process() -> MutexGuard<'static, ()> {
    IN_PROCESS
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The stop condition of the multi-file build: `azroc build` of an entry
/// that imports a file which imports another builds ONE executable from the
/// three files, and running it prints the lines of the program, the result
/// of a call that crosses the two imports. The folder of the program holds
/// the three sources and the executable alone.
#[test]
fn build_of_three_files_with_two_imports_writes_one_executable_that_runs() {
    let dir = temp_dir("three");
    let entry = three_files(&dir);
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(stderr.is_empty(), "no diagnostic: {stderr}");
    assert!(output.is_file(), "the executable is written");
    assert_eq!(
        entries(&dir),
        ["main.az", "mathx.az", "program", "util.az"],
        "one executable, and no object beside the sources"
    );
    let outcome = Command::new(&output).output().expect("the executable runs");
    println!(
        "`azroc build {} -o {}` wrote one executable; it prints:\n{}",
        entry.display(),
        output.display(),
        text(&outcome.stdout)
    );
    assert_eq!(text(&outcome.stdout), LINES);
    assert!(outcome.status.success(), "{outcome:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// `azroc run` of the program of three files prints what the program
/// prints, and nothing else.
#[test]
fn run_of_three_files_with_two_imports_prints_what_the_program_prints() {
    let dir = temp_dir("three-run");
    let entry = three_files(&dir);
    let run = azroc(&["run", entry.to_str().expect("a UTF-8 path")]);
    let (stdout, stderr) = (text(&run.stdout), text(&run.stderr));
    println!("`azroc run {}` prints:\n{stdout}", entry.display());
    assert_eq!(stdout, LINES, "{stderr}");
    assert!(stderr.is_empty(), "{stderr}");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// The objects are written in a temporary work folder, as the object of one
/// file is, and the folder is gone after the build. The build runs in this
/// process: the folders of the work files it may leave carry the name of
/// this process.
#[test]
fn the_object_folder_is_gone_after_the_build() {
    let _in_process = in_process();
    let dir = temp_dir("objects");
    let entry = three_files(&dir);
    let source = fs::read_to_string(&entry).expect("the entry is read");
    let output = dir.join("program");
    let built =
        azro_cli::native::build(&entry, &source, Some(&output)).expect("the build succeeds");
    assert_eq!(built, output);
    assert!(output.is_file(), "the executable is written");
    assert!(
        work_folders_left().is_empty(),
        "no work folder of a build of this process remains: {:?}",
        work_folders_left()
    );
    assert_eq!(
        entries(&dir),
        ["main.az", "mathx.az", "program", "util.az"],
        "nothing was written beside the sources but the executable"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// A file without an import of a file is a program of one unit on the same
/// route: `azroc build` keeps its output path (next to the source by default,
/// the path given with `-o` otherwise) and its message, and the executable
/// runs the program.
#[test]
fn build_of_a_single_file_keeps_its_output_path_and_its_message() {
    let dir = temp_dir("single");
    let file = dir.join("single.az");
    fs::write(&file, "fn inc(x: int) -> int:\n    x + 1\n\n? inc(1)\n")
        .expect("the file is written");
    let path = file.to_str().expect("a UTF-8 path");

    let built = azroc(&["build", path]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(built.status.success(), "{stdout}{stderr}");
    assert_eq!(stdout, format!("built {}\n", dir.join("single").display()));
    let default = dir.join("single");
    assert!(default.is_file(), "the executable is next to the source");
    let outcome = Command::new(&default)
        .output()
        .expect("the executable runs");
    assert_eq!(text(&outcome.stdout), "2\n");

    let output = dir.join("out").join("program");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(built.status.success(), "{stdout}{stderr}");
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(output.is_file(), "the executable is where `-o` names it");
    let _ = fs::remove_dir_all(&dir);
}

/// A program the discovery refuses builds nothing and runs nothing: the
/// diagnostic of the discovery names its file, and the failure counts the
/// errors. The entry imports a file: the program has units, and the import
/// that names none is the diagnostic of the discovery.
#[test]
fn a_program_the_discovery_refuses_builds_and_runs_nothing() {
    let dir = temp_dir("unresolved");
    let entry = three_files(&dir);
    fs::write(
        &entry,
        "import util\nimport nope\n\n? util.greet(\"world\")\n",
    )
    .expect("the entry is written");
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        text(&built.stdout).is_empty(),
        "nothing on the output stream"
    );
    assert!(
        stderr.contains("main.az:2:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n  searched nope.az\n  searched nope/lib.az\n")
            && stderr.contains("error: the units of the program cannot be discovered (1 error)"),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");

    let run = azroc(&["run", entry.to_str().expect("a UTF-8 path")]);
    assert_eq!(run.status.code(), Some(1));
    assert!(text(&run.stdout).is_empty(), "nothing runs");
    let _ = fs::remove_dir_all(&dir);
}

/// An import that names no file is the diagnostic of the discovery, for a
/// file alone as for a program: `azroc build` names the file, the position
/// and the two paths searched, then says that nothing is built; nothing is.
#[test]
fn build_of_a_single_file_whose_import_names_no_file_gets_the_diagnostic_of_the_discovery() {
    let dir = temp_dir("unknown-module");
    let file = dir.join("unknown_module.az");
    fs::write(&file, "import json\n").expect("the file is written");
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        file.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.starts_with(
            "unknown_module.az:1:1: error[E-IMPORT-UNRESOLVED]: `json` names no file\n  \
             searched json.az\n  searched json/lib.az\nerror: the units of the program cannot be \
             discovered (1 error); nothing is built and nothing runs\n"
        ),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// A construct outside the subset in a unit that is not the entry refuses
/// the program with the file of that unit and the position of the construct;
/// nothing is built.
#[test]
fn a_construct_outside_the_subset_in_a_unit_refuses_the_program_with_its_file() {
    let dir = temp_dir("outside");
    let entry = three_files(&dir);
    let util = dir.join("util.az");
    fs::write(
        &util,
        "import mathx\n\nfn show():\n    for x in \"a\" + \"b\"\n        ? x\n\nexport show\n",
    )
    .expect("the unit is written");
    fs::write(&entry, "import util\n\n? util.show()\n").expect("the entry is written");
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains(
            "the function `show`, which is outside the subset the native compiler builds"
        ) && stderr.contains(&format!("in {}:", util.display())),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// The result a unit declares reaches its importers (AZ-0314): `azroc build`
/// of a program whose entry calls `make().append(1)` on a function a `from`
/// import binds, whose unit declares it `-> list`, builds ONE executable,
/// and running it prints what the declared list and the declared dict give.
#[test]
fn build_of_a_program_that_appends_to_an_imported_list_runs() {
    let dir = temp_dir("declared");
    fs::write(dir.join("mathx.az"), LISTS).expect("the unit is written");
    fs::write(dir.join("util.az"), SETTINGS).expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, DECLARED).expect("the entry is written");
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(stderr.is_empty(), "no diagnostic: {stderr}");
    assert!(output.is_file(), "the executable is written");
    let outcome = Command::new(&output).output().expect("the executable runs");
    assert_eq!(text(&outcome.stdout), DECLARED_LINES);
    assert!(outcome.status.success(), "{outcome:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// The program of `entry`, translated as `azroc build` translates it.
fn translated(entry: &Path) -> TranslatedProgram {
    azro_codegen::program::translate_program(entry).expect("the program is translated")
}

/// The runtime static library the native entry links.
fn runtime() -> PathBuf {
    azro_codegen::link::locate_runtime_staticlib().expect("the runtime static library is found")
}

/// Compiles `translated` with `jobs` threads lowering its units, as
/// `azroc build -j <jobs>` does: the objects under `<dir>/work/obj/`, the
/// same folder for every number of jobs, and the executable
/// `<dir>/program-<tag>`.
fn compiled(
    translated: &TranslatedProgram,
    runtime: &Path,
    dir: &Path,
    tag: &str,
    jobs: usize,
) -> Result<azro_codegen::program::CompiledProgram, ProgramCodegenError> {
    let options = azro_codegen::CompileOptions {
        optimization: Default::default(),
        out_dir: dir.join("work"),
        stem: String::from("program"),
        target_triple: None,
    };
    azro_codegen::program::compile_program_with_jobs(
        translated,
        &options,
        runtime,
        dir.join(format!("program-{tag}")),
        jobs,
    )
}

/// The bytes of the file `path`.
fn bytes(path: &Path) -> Vec<u8> {
    fs::read(path).expect("the file is read")
}

/// The units are lowered in parallel (AZ-0122): `azroc build` of the program
/// of three files with `-j 3` (as many jobs as units), `-j 8` (more jobs than
/// units), `--jobs 3` and `-j 0` (the parallelism available) writes the
/// executable one job writes: the same message, no diagnostic, and the
/// executable prints the lines of the program.
#[test]
fn build_with_several_jobs_writes_the_executable_of_one_job() {
    let dir = temp_dir("jobs");
    let entry = three_files(&dir);
    let path = entry.to_str().expect("a UTF-8 path");
    let forms = [["-j", "3"], ["-j", "8"], ["--jobs", "3"], ["-j", "0"]];
    for (index, jobs) in forms.iter().enumerate() {
        let output = dir.join(format!("program-{index}"));
        let mut args = vec!["build", path, "-o", output.to_str().expect("a UTF-8 path")];
        args.extend_from_slice(jobs);
        let built = azroc(&args);
        let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
        let jobs = jobs.join(" ");
        assert!(
            built.status.success(),
            "`azroc build {jobs}` exits 0: {stdout}{stderr}"
        );
        assert_eq!(stdout, format!("built {}\n", output.display()));
        assert!(stderr.is_empty(), "`{jobs}`: no diagnostic: {stderr}");
        let outcome = Command::new(&output).output().expect("the executable runs");
        assert_eq!(text(&outcome.stdout), LINES, "`{jobs}`");
        assert!(outcome.status.success(), "`{jobs}`: {outcome:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// The objects of several threads are the objects of one thread: the program
/// of three files compiled with 3 jobs (as many as units), 8 (more than
/// units) and 0 (the parallelism available) gives the objects of one job,
/// under the same three paths, byte for byte, and its executable byte for
/// byte.
#[test]
fn the_units_lowered_by_several_threads_give_the_objects_of_one_thread() {
    let dir = temp_dir("jobs-objects");
    let entry = three_files(&dir);
    let translated = translated(&entry);
    let runtime = runtime();
    let one =
        compiled(&translated, &runtime, &dir, "one", 1).expect("one job compiles the program");
    let objects_dir = dir.join("work").join("obj");
    let object = |stem: &str| objects_dir.join(format!("{stem}.{OBJECT_EXTENSION}"));
    assert_eq!(
        one.objects,
        [object("0-mathx"), object("1-util"), object("2-main")],
        "the three objects under the folder of the objects, in the order of the build"
    );
    let objects: Vec<Vec<u8>> = one.objects.iter().map(|path| bytes(path)).collect();
    let executable = bytes(&one.executable);
    for (tag, jobs) in [("three", 3), ("eight", 8), ("available", 0)] {
        let many = compiled(&translated, &runtime, &dir, tag, jobs)
            .expect("several jobs compile the program");
        assert_eq!(
            many.objects, one.objects,
            "{tag}: the same three object paths"
        );
        for (path, expected) in many.objects.iter().zip(&objects) {
            assert_eq!(
                &bytes(path),
                expected,
                "{}: `{tag}`, the object of one thread",
                path.display()
            );
        }
        assert_eq!(
            bytes(&many.executable),
            executable,
            "{tag}: the executable of one thread, byte for byte"
        );
        let outcome = Command::new(&many.executable)
            .output()
            .expect("the executable runs");
        assert_eq!(text(&outcome.stdout), LINES, "{tag}");
        assert!(outcome.status.success(), "{tag}: {outcome:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// A unit the lowering refuses is named with several jobs as with one: the
/// program of three files whose second unit, `util.az`, concatenates a
/// string with an element of a list (a construct the translation admits on
/// an ordinary file and the lowering refuses) built with `-j 3` exits 1 with
/// the error of that unit, which names it. No executable is written: nothing
/// is linked once a unit is refused, whatever the objects of the units
/// lowered at the same time.
#[test]
fn a_unit_the_lowering_refuses_is_named_with_several_jobs() {
    let dir = temp_dir("jobs-refused");
    let entry = three_files(&dir);
    fs::write(dir.join("util.az"), JOINED).expect("the unit is written");
    fs::write(&entry, JOINING).expect("the entry is written");
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
        "-j",
        "3",
    ]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert_eq!(built.status.code(), Some(1), "{stdout}{stderr}");
    assert!(stdout.is_empty(), "nothing on the output stream: {stdout}");
    let util = dir.join("util.az");
    assert!(
        stderr.contains(&format!("the native compiler refused {}:", util.display()))
            && stderr.contains("cannot lower dyn.binop AZOP_ADD")
            && stderr.contains("is not proved a string box on every edge"),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// With several jobs the refusal of the lowest index is returned: the second
/// unit and the entry are both refused by the lowering, and 3 jobs name the
/// second unit, `util.az`, as one job does.
#[test]
fn with_several_jobs_the_refusal_of_the_lowest_index_is_returned() {
    let dir = temp_dir("jobs-lowest");
    let entry = three_files(&dir);
    fs::write(dir.join("util.az"), JOINED).expect("the unit is written");
    fs::write(&entry, JOINING_ENTRY).expect("the entry is written");
    let translated = translated(&entry);
    let runtime = runtime();
    for jobs in [1, 3] {
        let error = compiled(&translated, &runtime, &dir, "lowest", jobs)
            .expect_err("the lowering refuses two units");
        let ProgramCodegenError::Codegen { unit, error } = error else {
            panic!("{jobs} jobs: a unit is refused, got {error:?}");
        };
        assert_eq!(
            unit,
            Path::new("util.az"),
            "{jobs} jobs: the unit of the lowest index"
        );
        let CodegenError::Lowering(LoweringError::Unsupported { instruction, .. }) = error else {
            panic!("{jobs} jobs: the lowering refuses the concatenation, got {error:?}");
        };
        assert!(
            instruction.starts_with("dyn.binop AZOP_ADD on ")
                && instruction.ends_with(" is not proved a string box on every edge"),
            "{jobs} jobs: {instruction}"
        );
        assert!(
            !dir.join("program-lowest").exists(),
            "{jobs} jobs: no executable is written"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `-j` takes a number: `azroc build -j x` is a usage error (exit 2) and no
/// executable is produced.
#[test]
fn a_jobs_that_is_not_a_number_is_a_usage_error() {
    let dir = temp_dir("jobs-usage");
    let entry = three_files(&dir);
    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
        "-j",
        "x",
    ]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert_eq!(built.status.code(), Some(2), "{stdout}{stderr}");
    assert!(stdout.is_empty(), "nothing on the output stream: {stdout}");
    assert!(
        stderr.contains("invalid value 'x' for '--jobs <N>'"),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// The lines of the report of the gate in the error stream of a command that
/// refuses a verified entry: the lines before its refusal.
fn report_lines(stderr: &str) -> Vec<&str> {
    let end = stderr
        .lines()
        .position(|line| line.starts_with("error:"))
        .unwrap_or(stderr.lines().count());
    stderr.lines().take(end).collect()
}

/// A verified entry that imports a unit of its program is gated by the driver
/// over the units, once, with its units (AZ-0319): the commands no longer
/// gate it as a file alone, whose gate refuses the import. `azroc build`
/// writes ONE executable of the two files, which prints the result of the
/// call that crosses the import; `azroc run` prints it. The counter of the
/// gate is read in this process for the two routes of the library, as
/// `verify_command.rs` counts it: the gate ran once, on the entry (the unit
/// is ordinary).
#[test]
fn build_and_run_of_a_verified_entry_that_imports_a_unit_gate_it_once_with_its_units() {
    let _in_process = in_process();
    let dir = temp_dir("verified-entry");
    fs::write(dir.join("util.az"), DOUBLE).expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, VERIFIED_ENTRY).expect("the entry is written");
    let path = entry.to_str().expect("a UTF-8 path");

    let output = dir.join("program");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(stderr.is_empty(), "no diagnostic: {stderr}");
    assert!(output.is_file(), "the executable is written");
    let outcome = Command::new(&output).output().expect("the executable runs");
    println!(
        "`azroc build {path}` wrote one executable; it prints:\n{}",
        text(&outcome.stdout)
    );
    assert_eq!(text(&outcome.stdout), DOUBLE_LINE);
    assert!(outcome.status.success(), "{outcome:?}");

    let run = azroc(&["run", path]);
    let (stdout, stderr) = (text(&run.stdout), text(&run.stderr));
    println!("`azroc run {path}` prints:\n{stdout}");
    assert_eq!(stdout, DOUBLE_LINE, "{stderr}");
    assert!(stderr.is_empty(), "{stderr}");
    assert_eq!(run.status.code(), Some(0), "{run:?}");

    // The gate ran once on the entry, through the two routes of the library.
    let source = fs::read_to_string(&entry).expect("the entry is read");
    let before = azro_verify_pipeline::gate_runs();
    assert_eq!(
        azro_cli::native::run_file(&entry, "azroc").expect("the program runs"),
        0,
        "the exit code of the program"
    );
    assert_eq!(
        azro_verify_pipeline::gate_runs(),
        before + 1,
        "`run` gates the entry once, with its unit"
    );
    let before = azro_verify_pipeline::gate_runs();
    let built = azro_cli::native::build(&entry, &source, Some(&output)).expect("the build");
    assert_eq!(built, output);
    assert_eq!(
        azro_verify_pipeline::gate_runs(),
        before + 1,
        "`build` gates the entry once, with its unit"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// A verified entry that imports a unit and that the gate refuses keeps the
/// refusal of a verified file alone (AZ-0319): the report of the gate, which
/// the driver now runs with the units, goes to the error stream before the
/// refusal of the command, ended as `build` and `run` end it for a file
/// alone; nothing is built, nothing runs, the exit code is 1. The gate ran
/// once, on the entry.
#[test]
fn a_refused_verified_entry_that_imports_a_unit_keeps_the_refusal_of_the_commands() {
    let _in_process = in_process();
    let dir = temp_dir("verified-refused");
    fs::write(dir.join("util.az"), DOUBLE).expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(
        &entry,
        "@verify contracts\n\nimport util\n\nfn inc(x: int) -> int\n    requires x < 1000\n    \
         ensures result == x + 2\n    x + 1\n\n? util.double(inc(1))\n",
    )
    .expect("the entry is written");
    let path = entry.to_str().expect("a UTF-8 path");
    let output = dir.join("program");

    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(text(&built.stdout).is_empty(), "nothing is built");
    assert!(!output.exists(), "no executable is produced");
    assert!(
        stderr.ends_with(&format!(
            "error: {}: a verified file that the verification refuses (a required obligation is \
             not proved); no artifact is built\n  → read the lines of the report, starting with \
             the first: each names a function and a position\n",
            entry.display()
        )),
        "the refusal of `build`, as for a file alone: {stderr}"
    );
    let report = report_lines(&stderr);
    assert!(
        report
            .iter()
            .any(|line| line.contains("VIOLATION") && line.contains("inc")),
        "the report names the violated clause of `inc`: {stderr}"
    );

    let run = azroc(&["run", path]);
    let run_err = text(&run.stderr);
    assert_eq!(run.status.code(), Some(1), "{run_err}");
    assert!(text(&run.stdout).is_empty(), "nothing runs");
    assert_eq!(
        report_lines(&run_err),
        report,
        "`run` prints the report of `build`"
    );
    assert!(
        run_err.ends_with(
            "the file is not executed\n  → read the lines of the report, starting with the first: \
             each names a function and a position\n"
        ),
        "the refusal of `run`, as for a file alone: {run_err}"
    );

    // The gate ran once, on the entry: the driver refuses it there.
    let source = fs::read_to_string(&entry).expect("the entry is read");
    let before = azro_verify_pipeline::gate_runs();
    let failure =
        azro_cli::native::build(&entry, &source, Some(&output)).expect_err("the build is refused");
    assert!(
        failure.what.ends_with("; no artifact is built"),
        "{:?}",
        failure.what
    );
    assert_eq!(
        azro_verify_pipeline::gate_runs(),
        before + 1,
        "the gate ran once, on the entry"
    );
    let _ = fs::remove_dir_all(&dir);
}
