//! `azroc run` and `azro run`: one route for the two binaries, through the
//! library (slice R5: the interpreter is retired). With the feature
//! `llvm23-1` every file the verification gate admits goes through the native
//! entry: a file of the subset runs and its exit code is its own, a file
//! outside the subset is refused with its construct and its position and
//! nothing runs. Without the feature nothing runs: the refusal
//! `LLVM_NOT_COMPILED_IN`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// The text of the output stream, with the line ends of Windows read as
/// those of the mirror.
fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace('\r', "")
}

fn temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("azro-run-command-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary directory is created");
    dir
}

fn source(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("compat")
        .join("L0")
        .join(format!("{name}.az"));
    fs::read_to_string(&path).expect("the corpus case")
}

/// `azroc run <file>` and `azro run <file>`, each with piped streams.
fn both_run(file: &Path) -> [Output; 2] {
    [env!("CARGO_BIN_EXE_azroc"), env!("CARGO_BIN_EXE_azro")].map(|program| {
        Command::new(program)
            .arg("run")
            .arg(file)
            .stdin(Stdio::null())
            .output()
            .expect("the program runs")
    })
}

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    /// Nothing runs without LLVM, from either binary: the refusal names the
    /// feature to rebuild with, and no hint proposes an `azroc` built without
    /// it.
    #[test]
    fn run_refuses_without_llvm_support_from_both_binaries() {
        let dir = temp_dir("without-llvm");
        let program = dir.join("while_loop.az");
        fs::write(&program, source("while_loop")).expect("the program is written");
        for output in both_run(&program) {
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            let stderr = text(&output.stderr);
            assert!(
                stderr.contains("error: LLVM support is not compiled in"),
                "{stderr}"
            );
            assert!(
                stderr.ends_with("→ rebuild with `--features llvm23-1`\n"),
                "{stderr}"
            );
            assert!(!stderr.contains("built without"), "{stderr}");
            assert!(!stderr.contains('\x1b'), "{stderr:?}");
        }
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    fn native_run(name: &str, expected_stdout: &str, expected_code: i32) {
        let dir = temp_dir(name);
        let program = dir.join(format!("{name}.az"));
        fs::write(&program, source(name)).expect("the program is written");
        for output in both_run(&program) {
            assert_eq!(text(&output.stdout), expected_stdout, "{output:?}");
            assert_eq!(output.status.code(), Some(expected_code), "{output:?}");
        }
        let _ = fs::remove_dir_all(&dir);
    }

    /// A file of the subset runs natively from either binary: the recorded
    /// output of the corpus, the exit code 0.
    #[test]
    fn a_file_of_the_subset_runs_natively_from_both_binaries() {
        native_run("while_loop", "5\n10\n", 0);
    }

    /// The exit code of a program that runs natively is its own: the recorded
    /// error of the corpus, exit 1, nothing on the output stream.
    #[test]
    fn the_exit_code_of_a_failing_program_is_its_own() {
        let dir = temp_dir("div");
        let program = dir.join("int_div_by_zero.az");
        fs::write(&program, source("int_div_by_zero")).expect("the program is written");
        for output in both_run(&program) {
            assert!(output.stdout.is_empty(), "{output:?}");
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            // The program's line on stderr, forwarded as it is and exactly:
            // the line of the retired interpreter (the decision (266) of the
            // Director).
            assert_eq!(
                text(&output.stderr),
                "error: arithmetic error: division by zero\n",
                "{output:?}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    /// A construct on a tuple the translation knows is refused by name at
    /// compile time (AZ-0159): an item assignment, a slice, the method
    /// `append` of a list on a tuple (refused as on any receiver that is no
    /// list; a method call alone raises the error 19 at run time since
    /// AZ-0362) and a tuple as a key of a dict. Nothing runs, from either
    /// binary.
    #[test]
    fn a_construct_on_a_tuple_is_refused_by_name() {
        for (name, source, expected) in [
            (
                "tuple_store",
                "t = (1, 2)\nt[0] = 3\n",
                "an item assignment to a tuple: a tuple is immutable",
            ),
            (
                "tuple_slice",
                "t = (1, 2)\n? t[0:1]\n",
                "a slice of a tuple",
            ),
            (
                "tuple_append",
                "t = (1, 2)\nt.append(3)\n",
                "a call of `append` on a value the translation does not know to be a list",
            ),
            (
                "tuple_key",
                "d = {\"a\": 1}\nd[(1, 2)] = 3\n",
                "a tuple as a key of a dict: a tuple is unhashable",
            ),
            (
                "tuple_literal_key",
                "d = {(1, 2): 3}\n",
                "a tuple as a key of a dict: a tuple is unhashable",
            ),
        ] {
            let dir = temp_dir(name);
            let program = dir.join("main.az");
            fs::write(&program, source).expect("the program is written");
            for output in both_run(&program) {
                assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
                assert!(output.stdout.is_empty(), "{name}: {output:?}");
                let stderr = text(&output.stderr);
                assert!(stderr.contains(expected), "{name}: {stderr}");
            }
            let _ = fs::remove_dir_all(&dir);
        }
    }

    /// The statements of the error text are refused by name (AZ-0157): a
    /// `try` and a `raise` inside a `mem explicit` function, an assignment
    /// inside the body of a `try` to a local of the enclosing function, and a
    /// `return` that crosses a `try`. Nothing runs, from either binary.
    #[test]
    fn the_statements_of_the_error_text_are_refused_by_name() {
        for (name, source, expected) in [
            (
                "try_explicit",
                "fn f() mem explicit\n    try\n        ? 1\n    catch e\n        ? e\nf()\n",
                "a `try` statement inside a `mem explicit` function",
            ),
            (
                "raise_explicit",
                "fn f() mem explicit\n    raise \"negative\"\nf()\n",
                "a `raise` statement inside a `mem explicit` function",
            ),
            (
                "try_assignment",
                "x = 1\ntry\n    x = 2\ncatch e\n    ? e\n",
                "an assignment to `x` inside the body of a `try`",
            ),
            (
                "try_return",
                "fn f()\n    try\n        return 1\n    catch e\n        ? e\nf()\n",
                "a `return` inside the body of a `try`",
            ),
            (
                "finally_raise",
                "? \"a\"\ntry\n    ? 1 // 0\ncatch e\n    ? \"caught\"\nfinally\n    raise \"in \
                 finally\"\n",
                "a `raise` inside the body of a `finally`",
            ),
            (
                "finally_return",
                "fn f()\n    try\n        ? 1 // 0\n    finally\n        return 7\nf()\n",
                "a `return` inside the body of a `finally`",
            ),
            (
                "finally_break",
                "while 1\n    try\n        ? \"a\"\n    finally\n        break\n",
                "a `break` inside the body of a `finally`, outside a loop of the block",
            ),
            (
                "finally_continue",
                "while 1\n    try\n        ? \"a\"\n    finally\n        continue\n",
                "a `continue` inside the body of a `finally`, outside a loop of the block",
            ),
        ] {
            let dir = temp_dir(name);
            let program = dir.join("main.az");
            fs::write(&program, source).expect("the program is written");
            for output in both_run(&program) {
                assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
                assert!(output.stdout.is_empty(), "{name}: {output:?}");
                assert!(text(&output.stderr).contains(expected), "{name}");
            }
            let _ = fs::remove_dir_all(&dir);
        }
    }

    /// A file outside the subset is refused with the construct and its
    /// position, from either binary: nothing runs. The gate of the top level
    /// refuses a `for` over a concatenation, a string that is not a literal;
    /// over a string literal the loop runs since AZ-0178.
    #[test]
    fn a_file_outside_the_subset_is_refused_with_its_construct() {
        let dir = temp_dir("for");
        let program = dir.join("for.az");
        fs::write(&program, "for x in \"a\" + \"b\"\n    ? x\n").expect("the program is written");
        for output in both_run(&program) {
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            let stderr = text(&output.stderr);
            // The diagnostic takes the form of the discovery: the construct
            // at its position, then the note that names the top level of the
            // file.
            assert!(
                stderr.contains(": error: a `for` loop\n  in the top level of the file\n"),
                "{stderr}"
            );
            // The diagnostic names the file under the root of the program.
            assert!(
                stderr.contains(&format!(
                    "{}:1:1: error: a `for` loop\n",
                    program.file_name().unwrap().to_string_lossy()
                )),
                "{stderr}"
            );
            assert_eq!(stderr.matches('→').count(), 1, "{stderr}");
            assert!(
                stderr.ends_with("→ remove the construct, then rerun the command\n"),
                "{stderr}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    /// A verified file the gate refuses is not executed, by either binary:
    /// the two commands share the gate.
    #[test]
    fn a_verified_file_the_verification_refuses_is_not_executed_by_either_binary() {
        let dir = temp_dir("refused");
        let program = dir.join("false.az");
        fs::write(
            &program,
            "@verify contracts\n\nfn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n\n? inc(1)\n",
        )
        .expect("the program is written");
        for output in both_run(&program) {
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            let stderr = text(&output.stderr);
            assert!(stderr.contains("VIOLATION"), "{stderr}");
            assert!(stderr.contains("the file is not executed"), "{stderr}");
        }
        let _ = fs::remove_dir_all(&dir);
    }
}
