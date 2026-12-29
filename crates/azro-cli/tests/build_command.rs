//! `azroc build` and the native `azroc run` through the library of the
//! commands (the native entry, slice R1): a build produces a runnable
//! executable with the output the corpus records, a run exits with the
//! recorded status and output, a run of a refused file is a refusal and
//! nothing runs, and a build or a run asked of an `azroc` without LLVM is
//! refused.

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
        assert!(text(&outcome.stderr).contains("arithmetic error: division by zero"));
        let _ = std::fs::remove_dir_all(program.parent().expect("a directory"));
        // Through `run` itself: the status of the program.
        let text = source("while_loop");
        let module = azro_parser::parse(&text).expect("parses");
        assert_eq!(
            azro_cli::native::run(Path::new("loop.az"), &text, &module).expect("the run"),
            0
        );
    }

    /// AZ-0145 (VERIFY-24, F4.1): the native route of the commands publishes
    /// no explicit function, so a file that holds a `mem explicit` function
    /// is refused by name, by the lowering, and produces no executable.
    #[test]
    fn build_of_a_file_with_a_mem_explicit_function_is_refused_by_name() {
        let dir = temp_dir("explicit");
        let output = dir.join("explicit");
        let text =
            "fn f() mem explicit -> int:\n    own o = alloc int(1)\n    return *o\n\n? f()\n";
        let failure = azro_cli::native::build(Path::new("explicit.az"), text, Some(&output))
            .expect_err("the build is refused");
        assert!(
            failure
                .what
                .contains("a form of the explicit memory domain in f")
                && failure
                    .what
                    .contains("the ownership analysis does not cover"),
            "{}",
            failure.what
        );
        assert!(!output.exists(), "no executable is produced");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn run_of_a_refused_file_is_a_refusal_and_never_runs_the_interpreter() {
        let text = "for x in [1, 2]\n    ? x\n";
        let module = azro_parser::parse(text).expect("parses");
        let failure = azro_cli::native::run(Path::new("for.az"), text, &module)
            .expect_err("the file is refused");
        assert!(
            failure.what.contains("`for` loop") && failure.place.as_deref() == Some("for.az:1:1"),
            "{} {:?}",
            failure.what,
            failure.place
        );
        let _ = std::fs::remove_dir_all(temp_dir("run"));
    }
}
