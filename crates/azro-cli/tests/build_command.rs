//! `azroc build` and the native `azroc run` through the library of the
//! commands (the native entry, slice R1): a build produces a runnable
//! executable with the output the corpus records, a run exits with the
//! recorded status and output, a run of a refused file is a refusal that
//! leaves nothing behind but its diagnostic and nothing runs, a file that
//! holds a `mem explicit` function builds and runs
//! through the ownership analysis and a function the analysis refuses is
//! refused with its diagnostics (AZ-0145), and a build or a run asked of an
//! `azroc` without LLVM is refused.

use std::path::{Path, PathBuf};

#[cfg(feature = "llvm23-1")]
fn temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("azroc-build-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the temporary directory");
    dir
}

fn source(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("compat")
        .join("L0")
        .join(format!("{name}.az"));
    std::fs::read_to_string(&path).expect("the corpus case")
}

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    #[test]
    fn build_refuses_when_llvm_support_is_not_compiled_in() {
        let failure = azro_cli::native::build(Path::new("loop.az"), &source("while_loop"), None)
            .expect_err("the build is refused");
        assert!(
            failure
                .what
                .contains(azro_cli::native::LLVM_NOT_COMPILED_IN)
                && failure.what.contains("LLVM support is not compiled in"),
            "{}",
            failure.what
        );
    }

    #[test]
    fn the_default_output_is_next_to_the_source() {
        assert_eq!(
            azro_cli::native::default_output(Path::new("/tmp/dir/prog.az")),
            PathBuf::from("/tmp/dir/prog")
        );
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    fn text(bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).replace('\r', "")
    }

    #[test]
    fn build_produces_a_runnable_executable_with_the_recorded_output() {
        let dir = temp_dir("build");
        let output = azro_cli::native::build(
            Path::new("loop.az"),
            &source("while_loop"),
            Some(&dir.join("loop")),
        )
        .expect("the build");
        assert_eq!(output, dir.join("loop"));
        let outcome = std::process::Command::new(&output)
            .output()
            .expect("the executable runs");
        assert_eq!(text(&outcome.stdout), "5\n10\n");
        assert!(outcome.status.success(), "{outcome:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_exits_with_the_recorded_status_and_output() {
        // The executable `run` builds, run with captured streams: the
        // status and the output the corpus records.
        let program = azro_cli::native::compile_to_temp(
            Path::new("div.az"),
            &source("int_div_by_zero"),
            &azro_parser::parse(&source("int_div_by_zero")).expect("parses"),
        )
        .expect("the build");
        let outcome = std::process::Command::new(&program)
            .output()
            .expect("the executable runs");
        assert_eq!(outcome.status.code(), Some(1));
        // The line of the retired interpreter, exactly (the decision (266)
        // of the Director): `error: `, the kind of the error, the text, the
        // newline.
        assert_eq!(
            text(&outcome.stderr),
            "error: arithmetic error: division by zero\n"
        );
        let _ = std::fs::remove_dir_all(program.parent().expect("a directory"));
        // Through `run` itself: the status of the program.
        let text = source("while_loop");
        let module = azro_parser::parse(&text).expect("parses");
        assert_eq!(
            azro_cli::native::run(Path::new("loop.az"), &text, &module).expect("the run"),
            0
        );
    }

    /// AZ-0145, slice 1b: the native route of the commands publishes the
    /// explicit functions (`translate_module_with_ownership`, then
    /// `compile_slice_with_releases`), so a file that holds a `mem explicit`
    /// function builds an executable that prints what the program means: the
    /// lowering follows the plan of the releases of the ownership analysis.
    #[test]
    fn build_of_a_file_with_a_mem_explicit_function_produces_a_program_that_runs() {
        let dir = temp_dir("explicit");
        let output = dir.join("explicit");
        let source =
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    return *o\n\n? f()\n";
        let built = azro_cli::native::build(Path::new("explicit.az"), source, Some(&output))
            .expect("the build");
        assert_eq!(built, output);
        let outcome = std::process::Command::new(&output)
            .output()
            .expect("the executable runs");
        assert_eq!(text(&outcome.stdout), "1\n");
        assert!(outcome.status.success(), "{outcome:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// AZ-0145, slice 1b: `run` goes through the same route (the translation
    /// without the report of a gate): an explicit file runs natively and its
    /// exit status is the one of the program.
    #[test]
    fn run_of_a_file_with_a_mem_explicit_function_runs_it_natively() {
        let source =
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    return *o\n\n? f()\n";
        let module = azro_parser::parse(source).expect("parses");
        assert_eq!(
            azro_cli::native::run(Path::new("explicit.az"), source, &module).expect("the run"),
            0
        );
    }

    /// AZ-0145, slice 1b (A3): a program the ownership analysis refuses, a use
    /// after `release(v)`, is refused by `azroc build` with its diagnostic:
    /// the code, the file, the line, the column and the message of every
    /// diagnostic, then the label that names the release; the failure names
    /// the function; no executable is produced.
    #[test]
    fn build_of_a_refused_explicit_file_prints_its_diagnostic_with_its_position() {
        let dir = temp_dir("explicit-refused");
        let file = dir.join("refused.az");
        std::fs::write(
            &file,
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    release(o)\n    \
             let t = *o\n    return t\n\n? f()\n",
        )
        .expect("the source is written");
        let outcome = std::process::Command::new(env!("CARGO_BIN_EXE_azroc"))
            .arg("build")
            .arg(&file)
            .output()
            .expect("`azroc` runs");
        let stderr = text(&outcome.stderr);
        assert_eq!(outcome.status.code(), Some(1), "{stderr}");
        assert!(
            text(&outcome.stdout).is_empty(),
            "nothing on the output stream"
        );
        let file = file.file_name().unwrap().to_string_lossy().into_owned();
        assert!(
            stderr.contains(&format!(
                "error E-MEM-MOVED at {file}:4:14: use of moved value `o`"
            )),
            "{stderr}"
        );
        assert!(
            stderr.contains(&format!("--> {file}:3:5: `o` released here")),
            "{stderr}"
        );
        assert!(
            stderr.contains(
                "error: the ownership analysis refused the `mem explicit` function `f` (1 diagnostic)"
            ) && stderr.contains(&format!("in {file}:4:14")),
            "{stderr}"
        );
        assert!(!dir.join("refused").exists(), "no executable is produced");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The entries under `dir`, at any depth: the files and the folders.
    fn entries_under(dir: &Path) -> Vec<PathBuf> {
        let mut entries = Vec::new();
        for entry in std::fs::read_dir(dir).expect("the folder is read") {
            let path = entry.expect("an entry of the folder").path();
            if path.is_dir() {
                entries.extend(entries_under(&path));
            }
            entries.push(path);
        }
        entries
    }

    /// AZ-0145, slice 3 (R2): `azroc run` of a file whose `mem explicit`
    /// function the ownership analysis refuses is a refusal, like the build:
    /// the exit status is 1, every diagnostic is printed once, with its code,
    /// the file, the line, the column and its message, then the label that
    /// names the release, and the failure names the function; nothing is
    /// executed: no line on the output stream, where the program would print
    /// its result, and nothing is left in the folder of the temporary files
    /// of the command, which is this test's alone: neither an executable nor
    /// a folder of the command.
    #[test]
    fn run_of_a_refused_explicit_file_prints_its_diagnostic_once_and_executes_nothing() {
        let dir = temp_dir("explicit-refused-run");
        let file = dir.join("refused.az");
        std::fs::write(
            &file,
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    release(o)\n    \
             let t = *o\n    return t\n\n? f()\n",
        )
        .expect("the source is written");
        let scratch = dir.join("scratch");
        std::fs::create_dir_all(&scratch).expect("the folder of the temporary files");
        let outcome = std::process::Command::new(env!("CARGO_BIN_EXE_azroc"))
            .arg("run")
            .arg(&file)
            .env("TMPDIR", &scratch)
            .output()
            .expect("`azroc` runs");
        let stderr = text(&outcome.stderr);
        assert_eq!(outcome.status.code(), Some(1), "{stderr}");
        assert!(
            text(&outcome.stdout).is_empty(),
            "nothing on the output stream: {outcome:?}"
        );
        let file = file.file_name().unwrap().to_string_lossy().into_owned();
        let diagnostic = format!("error E-MEM-MOVED at {file}:4:14: use of moved value `o`");
        assert_eq!(
            stderr.matches(&diagnostic).count(),
            1,
            "the diagnostic, once, with its position: {stderr}"
        );
        assert!(
            stderr.contains(&format!("--> {file}:3:5: `o` released here\n")),
            "{stderr}"
        );
        assert!(
            stderr.contains(&format!(
                "error: the ownership analysis refused the `mem explicit` function `f` \
                 (1 diagnostic); nothing is built and nothing runs\n  in {file}:4:14\n"
            )),
            "{stderr}"
        );
        assert_eq!(
            stderr.matches("E-MEM-MOVED").count(),
            1,
            "the analysis refused the function once: {stderr}"
        );
        assert!(
            entries_under(&scratch).is_empty(),
            "nothing is left in the folder of the temporary files of the command: {:?}",
            entries_under(&scratch)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A file outside the subset the native compiler builds refuses the run,
    /// and the refusal leaves nothing behind but its diagnostic: the exit
    /// status is 1, nothing is executed, and the folder of the temporary
    /// files of the command, which is this test's alone, holds neither an
    /// executable nor a folder of the command: the folder that receives the
    /// executable goes with the refusal. The form of the diagnostic is not
    /// read here.
    #[test]
    fn run_of_a_file_outside_the_subset_leaves_no_folder_of_the_command_behind() {
        let dir = temp_dir("outside-subset-run");
        let file = dir.join("refused.az");
        std::fs::write(&file, "for x in \"a\" + \"b\"\n    ? x\n").expect("the source is written");
        let scratch = dir.join("scratch");
        std::fs::create_dir_all(&scratch).expect("the folder of the temporary files");
        let outcome = std::process::Command::new(env!("CARGO_BIN_EXE_azroc"))
            .arg("run")
            .arg(&file)
            .env("TMPDIR", &scratch)
            .output()
            .expect("`azroc` runs");
        assert_eq!(outcome.status.code(), Some(1), "{outcome:?}");
        assert!(
            text(&outcome.stdout).is_empty(),
            "nothing on the output stream: {outcome:?}"
        );
        assert!(
            !text(&outcome.stderr).is_empty(),
            "the refusal is printed on the error stream: {outcome:?}"
        );
        assert!(
            entries_under(&scratch).is_empty(),
            "nothing is left in the folder of the temporary files of the command: {:?}",
            entries_under(&scratch)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A file outside the subset is a refusal from the native entry: the
    /// diagnostics of the translation, with the construct and its position,
    /// go to the error stream in the form of the discovery, and the refusal
    /// that follows names the file and what the command refuses. The gate of
    /// the top level refuses a `for` over a concatenation, a string that is
    /// not a literal (over a string literal the loop translates since
    /// AZ-0178); nothing runs. The refusal counts the diagnostics it follows.
    #[test]
    fn run_of_a_refused_file_is_a_refusal_and_never_runs_the_interpreter() {
        let text = "for x in \"a\" + \"b\"\n    ? x\n";
        let module = azro_parser::parse(text).expect("parses");
        let failure = azro_cli::native::run(Path::new("for.az"), text, &module)
            .expect_err("the file is refused");
        assert!(
            // The loop and the print of its body: two constructs.
            failure.what
                == "for.az: 2 constructs outside the subset the native compiler builds; the file \
                   is not executed"
                && failure.place.is_none()
                && failure.next_step == "remove the construct, then rerun the command",
            "{} {:?}",
            failure.what,
            failure.place
        );
        let _ = std::fs::remove_dir_all(temp_dir("run"));
    }
}
