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
//! of one job, with the same objects byte for byte. A unit the lowering
//! refuses is named with several jobs as with one: the test of that refusal
//! lives with the lowering (`azro-codegen/tests/program_parallel.rs`).
//! A VERIFIED entry that imports a unit of its program is gated by the driver
//! once, with its units (AZ-0319): the commands build and run it, and a
//! verified entry the gate refuses keeps the refusal of the commands.

#![cfg(feature = "llvm23-1")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Mutex, MutexGuard};

use azro_codegen::OBJECT_EXTENSION;
use azro_codegen::program::{ProgramCodegenError, TranslatedProgram};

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

/// One form for every diagnostic of a build: a program the translation
/// refuses opens the error stream with the form of the discovery,
/// `file:line:column: error[CODE]: message`, the notes indented by two
/// spaces and the first naming the function; the refusal that ends the
/// stream says what is built.
#[test]
fn a_program_the_translation_refuses_prints_the_form_of_the_discovery() {
    let dir = temp_dir("translation-form");
    let entry = three_files(&dir);
    fs::write(&entry, "import util\n\n? util.hidden(2)\n").expect("the entry is written");
    let path = entry.to_str().expect("a UTF-8 path");
    let output = dir.join("program");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        text(&built.stdout).is_empty(),
        "nothing on the output stream"
    );
    // The reference `util.hidden(2)` stands on the third line of the entry,
    // at its third column; `util` exports `greet` alone.
    let diagnostic = format!(
        "{}:3:3: error[E-IMPORT-NOT-EXPORTED]: the function `hidden` of the module `util`, \
         which does not export it: a module exports its functions by `export`\n  in the top level \
         of the file\n  the module `util` exports `greet`\n",
        "main.az"
    );
    // `build` ends its refusal by what it refuses; `run` by what it refuses.
    assert!(stderr.starts_with(&diagnostic), "{stderr}");
    assert!(
        stderr.contains(&format!(
            "error: {}: a construct outside the subset the native compiler builds; no artifact is \
             built\n  → remove the construct, then rerun the command\n",
            "main.az"
        )),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");

    let run = azroc(&["run", path]);
    let run_err = text(&run.stderr);
    assert_eq!(run.status.code(), Some(1));
    assert!(text(&run.stdout).is_empty(), "nothing runs");
    assert!(
        run_err.starts_with(&diagnostic)
            && run_err.contains(
                "outside the subset the native compiler builds; the file is not executed\n"
            ),
        "{run_err}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// The other side of the one form: a program the discovery refuses opens
/// the error stream with the same form, the file under the root of the
/// program, and the refusal that ends the stream says what is built.
#[test]
fn a_program_the_discovery_refuses_prints_the_form_of_the_translation() {
    let dir = temp_dir("unresolved-form");
    let entry = three_files(&dir);
    fs::write(
        &entry,
        "import util\nimport nope\n\n? util.greet(\"world\")\n",
    )
    .expect("the entry is written");
    let path = entry.to_str().expect("a UTF-8 path");
    let output = dir.join("program");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        text(&built.stdout).is_empty(),
        "nothing on the output stream"
    );
    assert!(
        stderr.starts_with(
            "main.az:2:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n  searched nope.az\n  \
             searched nope/lib.az\nerror: the units of the program cannot be discovered (1 \
             error); nothing is built and nothing runs\n"
        ),
        "{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");

    let run = azroc(&["run", path]);
    let run_err = text(&run.stderr);
    assert_eq!(run.status.code(), Some(1), "{run_err}");
    assert!(text(&run.stdout).is_empty(), "nothing runs");
    assert!(
        run_err.starts_with("main.az:2:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n"),
        "{run_err}"
    );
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
    // The diagnostic opens the error stream in the form of the discovery,
    // with the file of the unit, and its note names the function; the
    // refusal that follows names the unit again.
    assert!(
        stderr.starts_with("util.az:")
            && stderr.contains("\n  in the function `show`\n")
            && stderr.contains("error: util.az: ")
            && stderr.contains(
                "outside the subset the native compiler builds; nothing is built and nothing runs\n"
            ),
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

/// R-D2 through the command: a program of three files whose imports are read
/// relative to the folder of the unit that writes them. The entry imports
/// `util.text`, a dotted path, which names `util/text.az`; that unit imports
/// `mathx`, which names `util/mathx.az` beside it and not a file of the root
/// (none stands there). `azroc build` writes ONE executable, and running it
/// prints the result of a call that crosses the two imports.
#[test]
fn build_of_three_files_through_a_dotted_import_path_writes_one_executable_that_runs() {
    let dir = temp_dir("dotted");
    fs::create_dir_all(dir.join("util")).expect("the folder of the units is created");
    fs::write(
        dir.join("util").join("mathx.az"),
        "fn add(a: int, b: int) -> int:\n    a + b\n\nexport add\n",
    )
    .expect("the unit is written");
    fs::write(
        dir.join("util").join("text.az"),
        "import mathx\n\nfn shout(word: str) -> str:\n    let n = mathx.add(2, 3)\n    \
         $\"$word! $n\"\n\nexport shout\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, "import util.text\n\n? text.shout(\"hi\")\n").expect("the entry is written");
    let output = dir.join("program");
    let (built, stdout, stderr) = build(&entry, &output, &[]);
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(stderr.is_empty(), "no diagnostic: {stderr}");
    assert!(output.is_file(), "the executable is written");
    assert_eq!(
        entries(&dir),
        ["main.az", "program", "util"],
        "one executable, and the folder of the units as it was"
    );
    println!(
        "`azroc build {} -o {}` wrote one executable; it prints:\n{}",
        entry.display(),
        output.display(),
        run(&output).1
    );
    assert_eq!(run(&output), (Some(0), "hi! 5\n".to_owned()));
    let _ = fs::remove_dir_all(&dir);
}

/// R-D2 through the command, the second candidate: `import util` names
/// `util/lib.az` when `util.az` does not exist. `azroc build` writes ONE
/// executable of the two files, without a diagnostic, and running it prints
/// what the program prints.
#[test]
fn build_of_a_program_whose_import_resolves_to_lib_az_writes_one_executable_that_runs() {
    let dir = temp_dir("lib");
    fs::create_dir_all(dir.join("util")).expect("the folder of the unit is created");
    fs::write(
        dir.join("util").join("lib.az"),
        "fn greet(name: str) -> str:\n    $\"Hello, $name!\"\n\nexport greet\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, "import util\n\n? util.greet(\"world\")\n").expect("the entry is written");
    let output = dir.join("program");
    let (built, stdout, stderr) = build(&entry, &output, &[]);
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(stderr.is_empty(), "no diagnostic: {stderr}");
    assert!(output.is_file(), "the executable is written");
    assert_eq!(run(&output), (Some(0), "Hello, world!\n".to_owned()));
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
            "main.az"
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

/// `azroc build <entry> -o <output> [more args]`: the output of the command
/// with its streams as text.
fn build(entry: &Path, output: &Path, more: &[&str]) -> (std::process::Output, String, String) {
    let mut args = vec!["build", entry.to_str().expect("a UTF-8 path"), "-o"];
    args.push(output.to_str().expect("a UTF-8 path"));
    args.extend_from_slice(more);
    let built = azroc(&args);
    let stdout = text(&built.stdout);
    let stderr = text(&built.stderr);
    (built, stdout, stderr)
}

/// The exit code of `output` and what it printed.
fn run(output: &Path) -> (Option<i32>, String) {
    let outcome = Command::new(output).output().expect("the executable runs");
    (outcome.status.code(), text(&outcome.stdout))
}

/// R-I1 and R-I4 (T-9a): four units with bodies print their names in the
/// order of R-D5, each once, before the statements of the entry: the entry
/// imports `a`, `b` and `c`, and both `a` and `b` import `c`, so `c` is at
/// depth 2 and runs once although two units reach it; then `a` and `b` at
/// depth 1 by their names; then the body of the entry. The order is the same
/// with one job and with several.
#[test]
fn the_bodies_of_the_units_run_in_the_order_of_the_build_each_once() {
    let dir = temp_dir("bodies");
    fs::write(
        dir.join("main.az"),
        "import a\nimport b\nimport c\n\n? \"main\"\n",
    )
    .expect("the entry is written");
    fs::write(
        dir.join("a.az"),
        "import c\n\n? \"a\"\n\nfn fa() -> int:\n    1\n\nexport fa\n",
    )
    .expect("the unit is written");
    fs::write(
        dir.join("b.az"),
        "import c\n\n? \"b\"\n\nfn fb() -> int:\n    2\n\nexport fb\n",
    )
    .expect("the unit is written");
    fs::write(
        dir.join("c.az"),
        "? \"c\"\n\nfn fc() -> int:\n    3\n\nexport fc\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    for (index, jobs) in [1, 4].iter().enumerate() {
        let output = dir.join(format!("program-{index}"));
        let (built, stdout, stderr) = build(&entry, &output, &["-j", &jobs.to_string()]);
        assert!(
            built.status.success(),
            "`azroc build -j {jobs}` exits 0: {stdout}{stderr}"
        );
        assert!(stderr.is_empty(), "`-j {jobs}`: no diagnostic: {stderr}");
        let (code, printed) = run(&output);
        assert_eq!(printed, "c\na\nb\nmain\n", "`-j {jobs}`");
        assert_eq!(code, Some(0), "`-j {jobs}`");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// T-8a, T-8b, T-13a and R-E1: every refusal of the discovery makes
/// `azroc build` exit 1 with its diagnostics on the error stream alone, under
/// the code of the design, and write no executable; `azroc run` of the same
/// entry runs nothing. A dependency cycle, a self-import, two imports binding
/// one name and a function named `module`.
#[test]
fn every_refusal_of_the_discovery_exits_one_prints_its_code_and_builds_nothing() {
    let leaf = "fn f() -> int:\n    1\n";
    for (tag, files, code, line) in [
        (
            "cycle",
            vec![
                ("main.az", "import a\n\n? a.f()\n"),
                (
                    "a.az",
                    "import b\n\nfn f() -> int:\n    b.f()\n\nexport f\n",
                ),
                ("b.az", "import a\n"),
            ],
            "error[E-IMPORT-CYCLE]: `a` closes a dependency cycle\n",
            "a.az:1:1: imports b\n  b.az:1:1: imports a\n  the cycle is a -> b -> a",
        ),
        (
            "self",
            vec![
                ("main.az", "import a\n\n? a.f()\n"),
                ("a.az", "import a\n\nfn f() -> int:\n    1\n\nexport f\n"),
            ],
            "error[E-IMPORT-CYCLE]: `a` closes a dependency cycle\n",
            "a.az:1:1: imports a\n  the cycle is a -> a",
        ),
        (
            "duplicate",
            vec![
                ("main.az", "import a\nimport b as a\n\n? a.f()\n"),
                ("a.az", leaf),
                ("b.az", leaf),
            ],
            "error[E-IMPORT-DUPLICATE]: two imports bind `a`\n",
            "main.az:1:1: import a\n  main.az:2:1: import b as a",
        ),
        (
            "reserved",
            vec![
                ("main.az", "import util\n\n? util.f()\n"),
                (
                    "util.az",
                    "fn module() -> int:\n    1\n\nfn f() -> int:\n    2\n\nexport f\n",
                ),
            ],
            "error[E-RESERVED-NAME]: no function can be named `module`",
            "the name `module`",
        ),
    ] {
        let dir = temp_dir(&format!("refused-{tag}"));
        for (name, source) in &files {
            fs::write(dir.join(name), source).expect("the file is written");
        }
        let entry = dir.join("main.az");
        let output = dir.join("program");
        let (built, stdout, stderr) = build(&entry, &output, &[]);
        assert_eq!(built.status.code(), Some(1), "{tag}: {stdout}{stderr}");
        assert!(
            stdout.is_empty(),
            "{tag}: nothing on the output stream: {stdout}"
        );
        assert!(
            stderr.contains(code) && stderr.contains(line),
            "{tag}: the diagnostic of the design:\n{stderr}"
        );
        assert!(
            stderr.contains("error: the units of the program cannot be discovered (1 error)"),
            "{tag}: {stderr}"
        );
        assert!(!output.exists(), "{tag}: no executable is produced");

        let run = azroc(&["run", entry.to_str().expect("a UTF-8 path")]);
        assert_eq!(run.status.code(), Some(1), "{tag}");
        assert!(text(&run.stdout).is_empty(), "{tag}: nothing runs");
        let _ = fs::remove_dir_all(&dir);
    }
}

/// T-6d (R-INT, choice 15): a unit that exports a binding or a class makes
/// `azroc build` exit 1 with `E-EXPORT-KIND`, naming the unit and the
/// statement; nothing is built.
#[test]
fn an_export_of_a_binding_or_of_a_class_in_a_unit_refuses_the_build() {
    for (tag, unit, name) in [
        ("binding", "let x = 1\nexport x\n", "x"),
        ("class", "class Point:\n    pass\nexport Point\n", "Point"),
    ] {
        let dir = temp_dir(&format!("export-kind-{tag}"));
        let util = dir.join("util.az");
        fs::write(&util, unit).expect("the unit is written");
        let entry = dir.join("main.az");
        fs::write(&entry, "import util\n\n? 1\n").expect("the entry is written");
        let output = dir.join("program");
        let (built, stdout, stderr) = build(&entry, &output, &[]);
        assert_eq!(built.status.code(), Some(1), "{stdout}{stderr}");
        assert!(stdout.is_empty(), "{stdout}");
        assert!(
            stderr.contains("E-EXPORT-KIND")
                && stderr.contains(&format!("`{name}`"))
                && stderr.contains("util.az:"),
            "{stderr}"
        );
        assert!(!output.exists(), "no executable is produced");
        let _ = fs::remove_dir_all(&dir);
    }
}

/// T-7a (R-R2, R-V3): a function a unit does not export, called from the
/// entry through a module binding, makes `azroc build` exit 1 with
/// `E-IMPORT-NOT-EXPORTED`, naming the function and the module; nothing is
/// built.
#[test]
fn a_call_of_a_function_a_unit_does_not_export_refuses_the_build() {
    let dir = temp_dir("not-exported");
    fs::write(
        dir.join("util.az"),
        "fn double(x: int) -> int:\n    x * 2\n\nfn hidden() -> int:\n    7\n\nexport double\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, "import util\n\n? util.hidden()\n").expect("the entry is written");
    let output = dir.join("program");
    let (built, stdout, stderr) = build(&entry, &output, &[]);
    assert_eq!(built.status.code(), Some(1), "{stdout}{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(
        stderr.contains("E-IMPORT-NOT-EXPORTED")
            && stderr.contains("`hidden`")
            && stderr.contains("`util`")
            // The diagnostic opens the error stream at the position of the
            // call, the code in its brackets.
            && stderr.contains("main.az:3:3: error[E-IMPORT-NOT-EXPORTED]: "),
        "the code, the name, the module and the position:\n{stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// T-9c (R-R5, R-I3): a failed build replaces nothing. The program of three
/// files builds once; an import that then names no file makes the next build
/// exit 1, and the executable of the former build stays as it was, byte for
/// byte, and still runs the whole program.
#[test]
fn a_failed_build_leaves_the_executable_of_the_former_build_unchanged() {
    let dir = temp_dir("former");
    let entry = three_files(&dir);
    let output = dir.join("program");
    let (built, stdout, stderr) = build(&entry, &output, &[]);
    assert!(built.status.success(), "{stdout}{stderr}");
    let former = bytes(&output);
    assert_eq!(run(&output), (Some(0), LINES.to_owned()));

    fs::write(
        &entry,
        "import util\nimport nope\n\n? util.greet(\"world\")\n",
    )
    .expect("the entry is written");
    let (built, stdout, stderr) = build(&entry, &output, &[]);
    assert_eq!(built.status.code(), Some(1), "{stdout}{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(
        stderr.contains("error[E-IMPORT-UNRESOLVED]: `nope` names no file"),
        "{stderr}"
    );
    assert_eq!(
        bytes(&output),
        former,
        "the former executable is not replaced"
    );
    assert_eq!(run(&output), (Some(0), LINES.to_owned()));
    let _ = fs::remove_dir_all(&dir);
}

/// The symbols an object defines with external linkage and that belong to the
/// units of the program: the exported declarations (`azro_fn_…`), their
/// dynamic entries (`azro_dy_…`) and `azro_program_main`. `None` when `nm`
/// is not on the host: the test is skipped, never failed.
fn unit_symbols(object: &Path) -> Option<Vec<String>> {
    let listed = Command::new("nm")
        .args([
            "-g",
            "--defined-only",
            object.to_str().expect("a UTF-8 path"),
        ])
        .output()
        .ok()?;
    if !listed.status.success() {
        return None;
    }
    let mut symbols: Vec<String> = String::from_utf8_lossy(&listed.stdout)
        .lines()
        .filter_map(|line| line.split_whitespace().last())
        .filter(|name| {
            name.starts_with("azro_fn_")
                || name.starts_with("azro_dy_")
                || *name == "azro_program_main"
        })
        .map(str::to_owned)
        .collect();
    symbols.sort();
    Some(symbols)
}

/// T-7b, T-5c and T-7c (R-V1, R-V2, R-V5): the objects of a program define
/// exactly the external symbols of their unit, read with `nm`: the exported
/// declarations and the body of each unit that is not the entry, under their
/// mangled names, and `azro_program_main`, which the object of the entry
/// alone defines. Two units that export one function name give two symbols
/// in two objects, and the program links and runs.
#[test]
fn the_objects_define_exactly_the_external_symbols_of_their_unit() {
    let dir = temp_dir("symbols");
    fs::write(
        dir.join("x.az"),
        "fn f() -> int:\n    1\n\nfn own() -> int:\n    10\n\nexport f\n",
    )
    .expect("the unit is written");
    fs::write(
        dir.join("y.az"),
        "fn f() -> int:\n    2\n\nfn own() -> int:\n    20\n\nexport f\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(&entry, "import x\nimport y\n\n? x.f()\n? y.f()\n").expect("the entry is written");
    let translated = translated(&entry);
    let runtime = runtime();
    let one = compiled(&translated, &runtime, &dir, "symbols", 1).expect("the program compiles");

    let Some(first) = unit_symbols(&one.objects[0]) else {
        println!("skipped: `nm` is not found, the symbols of the objects cannot be read");
        let _ = fs::remove_dir_all(&dir);
        return;
    };
    // The objects in the order of the build (R-L1): `x`, `y`, then the entry.
    assert_eq!(
        one.objects,
        [
            dir.join("work")
                .join("obj")
                .join(format!("0-x.{OBJECT_EXTENSION}")),
            dir.join("work")
                .join("obj")
                .join(format!("1-y.{OBJECT_EXTENSION}")),
            dir.join("work")
                .join("obj")
                .join(format!("2-main.{OBJECT_EXTENSION}")),
        ]
    );
    assert_eq!(first, ["azro_fn_1_x_1_f", "azro_fn_1_x_6_module"]);
    assert_eq!(
        unit_symbols(&one.objects[1]).expect("`nm` reads the second object"),
        ["azro_fn_1_y_1_f", "azro_fn_1_y_6_module"]
    );
    assert_eq!(
        unit_symbols(&one.objects[2]).expect("`nm` reads the entry"),
        ["azro_program_main"]
    );
    // `own` is not exported: no object defines it where the linker sees it.
    for object in &one.objects {
        let symbols = unit_symbols(object).expect("`nm` reads the object");
        assert!(
            !symbols.iter().any(|symbol| symbol.ends_with("_own")),
            "{}: {symbols:?}",
            object.display()
        );
    }
    assert_eq!(run(&one.executable), (Some(0), "1\n2\n".to_owned()));
    let _ = fs::remove_dir_all(&dir);
}

/// A local of a function that hides a module binding of its unit is admitted
/// with a warning, once, at the position of the statement that binds it (the
/// choice 19 of the multi-file build): `azroc build` prints it on the error
/// stream, with its note, and writes the executable, which runs; `azroc run`
/// prints it as well, apart from what the program prints.
#[test]
fn build_prints_the_warning_on_a_local_that_hides_a_module_binding_and_builds() {
    let dir = temp_dir("hidden-binding");
    fs::write(
        dir.join("util.az"),
        "fn greet(name: str) -> str:\n    name\n\nexport greet\n",
    )
    .expect("the unit is written");
    let entry = dir.join("main.az");
    fs::write(
        &entry,
        "import util as u\n\nfn f() -> int:\n    let u = 1\n    u\n\n? f()\n? u.greet(\"world\")\n",
    )
    .expect("the entry is written");
    let warning = "main.az:4:5: warning[W-HIDDEN-MODULE-BINDING]: the local `u` of `f`, bound \
                   here, hides the module binding `u` in its scope: `u.f(...)` calls no function \
                   of the unit there\n  `u` is bound to the module `util` by the import statement \
                   at 1:1: `import util as u`\n";

    let output = dir.join("program");
    let built = azroc(&[
        "build",
        entry.to_str().expect("a UTF-8 path"),
        "-o",
        output.to_str().expect("a UTF-8 path"),
    ]);
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    println!(
        "`azroc build {}` prints on the error stream:\n{stderr}",
        entry.display()
    );
    assert!(
        built.status.success(),
        "`azroc build` exits 0: {stdout}{stderr}"
    );
    assert_eq!(stderr, warning);
    assert_eq!(stdout, format!("built {}\n", output.display()));
    assert!(output.is_file(), "the executable is written");
    let outcome = Command::new(&output).output().expect("the executable runs");
    assert_eq!(text(&outcome.stdout), "1\nworld\n");
    assert!(outcome.status.success(), "{outcome:?}");

    let run = azroc(&["run", entry.to_str().expect("a UTF-8 path")]);
    assert_eq!(
        (text(&run.stdout), text(&run.stderr)),
        ("1\nworld\n".to_owned(), warning.to_owned()),
        "{run:?}"
    );
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// One spelling of the file for every diagnostic of a build (B-48): a
/// program the discovery refuses and one the translation refuses name the
/// entry under the root of the program, its folder, so by its name alone,
/// however the command was given the entry; the discovery and the
/// translation spell it the same way.
#[test]
fn a_program_refused_by_the_discovery_and_one_refused_by_the_translation_spell_the_entry_alike() {
    let dir = temp_dir("same-spelling");
    let entry = three_files(&dir);
    let path = entry.to_str().expect("a UTF-8 path");
    let output = dir.join("program");

    fs::write(
        &entry,
        "import util\nimport nope\n\n? util.greet(\"world\")\n",
    )
    .expect("the entry is written");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.starts_with("main.az:2:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n"),
        "the discovery: {stderr}"
    );

    fs::write(&entry, "import util\n\n? util.hidden(2)\n").expect("the entry is written");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.starts_with("main.az:3:3: error[E-IMPORT-NOT-EXPORTED]: "),
        "the translation: {stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}

/// One spelling of the path of a unit in every diagnostic of a build, the
/// discovery's on every platform (AZ-0349): a unit in a folder is
/// `util/text.az`, `/` between its folders, in a refusal of the discovery,
/// of the translation and of the gate alike; the diagnostic of the
/// translation and the refusal that ends the stream name the unit the same
/// way. The Windows job of the CI runs no native test: on Windows the
/// spelling is bound by the tests of `azro-codegen`, which need no LLVM.
#[test]
fn a_unit_in_a_folder_is_spelled_with_a_slash_by_every_diagnostic_of_a_build() {
    let dir = temp_dir("spelled-unit");
    fs::create_dir_all(dir.join("util")).expect("the folder of the unit is created");
    let unit = dir.join("util").join("text.az");
    let entry = dir.join("main.az");
    let path = entry.to_str().expect("a UTF-8 path");
    let output = dir.join("program");

    // The discovery refuses the program: the unit imports a file that is not.
    fs::write(&unit, "import nope\n\nfn f() -> int:\n    1\n\nexport f\n")
        .expect("the unit is written");
    fs::write(&entry, "import util.text\n\n? text.f()\n").expect("the entry is written");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.starts_with("util/text.az:1:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n"),
        "the discovery: {stderr}"
    );

    // The translation refuses the program: a construct outside the subset in
    // the unit, which the entry imports through its dotted path.
    fs::write(
        &unit,
        "fn show():\n    for x in \"a\" + \"b\"\n        ? x\n\nexport show\n",
    )
    .expect("the unit is written");
    fs::write(&entry, "import util.text\n\n? text.show()\n").expect("the entry is written");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    // The unit is not the entry: the refusal ends by the consequence of the
    // program.
    assert!(
        stderr.starts_with("util/text.az:")
            && stderr.contains("\n  in the function `show`\n")
            && stderr.contains(
                "error: util/text.az: a construct outside the subset the native compiler builds; \
                 nothing is built and nothing runs\n",
            ),
        "the translation: {stderr}"
    );

    // The gate refuses the program: a verified unit whose obligation is not
    // proved. Its report goes to the error stream at the unit, and the
    // refusal that ends the stream names the unit again.
    fs::write(
        &unit,
        "@verify contracts\n\nfn double(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    \
         x + 1\n\nexport double\n",
    )
    .expect("the unit is written");
    fs::write(&entry, "import util.text\n\n? text.double(1)\n").expect("the entry is written");
    let built = azroc(&["build", path, "-o", output.to_str().expect("a UTF-8 path")]);
    let stderr = text(&built.stderr);
    assert_eq!(built.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("error: util/text.az: a verified file that the verification refuses (")
            && stderr.contains(
                "; nothing is built and nothing runs\n  → read the lines of the report, starting \
                 with the first: each names a function and a position\n",
            ),
        "the gate: {stderr}"
    );
    assert!(!output.exists(), "no executable is produced");
    let _ = fs::remove_dir_all(&dir);
}
