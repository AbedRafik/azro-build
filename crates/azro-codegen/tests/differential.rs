//! The differential comparison of the first slice (`llvm23-1`): each fixture
//! lowers, compiles with the default LLVM pipeline, links with the runtime
//! static library and runs; its stdout and its error are compared with the
//! interpreter's recorded behaviour on the same program (the `.out` and
//! `.status` files of the corpus, which `azro-cli`'s `compat_corpus.rs`
//! checks against the live `azroc run`), and, for a failing program, with
//! the live interpreter's error text raised in this process.
//!
//! Artifacts stay under `<profile dir>/azro-slice0/<case>/` (`<case>.o`,
//! `<case>.before.ll`, `<case>.after.ll`, `program`) so that the run on the
//! build mirror can hash them.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use azro_codegen::link::{self, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use azro_interpreter::ProgramError;
use common::{Expectation, fixtures, read_case};

/// The interpreter's recorded result of `fn r(n) { r(n + 1) }; r(0)`
/// (SEMANTICS_SLICE0 RET-6; RUNTIME_ABI 10.3, X18): no corpus case exists.
const STACK_OVERFLOW_ERROR: &str = "stack overflow: max depth 1000";

/// `<profile dir>/azro-slice0`: four levels above the test executable.
fn artifacts_dir() -> PathBuf {
    let exe = std::env::current_exe().expect("the test executable");
    exe.ancestors()
        .nth(4)
        .expect("the profile directory")
        .join("azro-slice0")
}

fn run(program: &Path) -> std::io::Result<std::process::Output> {
    Command::new(program)
        .env("NO_COLOR", "1")
        .env_remove("CLICOLOR_FORCE")
        .output()
}

/// The stack of the thread the live interpreter runs on: the 64 MiB that
/// `azroc run` gives the interpreter thread (RET-8). A libtest thread has
/// 2 MiB by default, and at recursion depth 200 the interpreter overflows
/// 8 MiB and succeeds on 16 MiB, so `fn_recursion_depth_200` aborted the
/// test thread while the same program passes through `azroc run`.
const INTERPRETER_STACK_BYTES: usize = 64 * 1024 * 1024;

/// The live interpreter's error on `source`: the text `azroc run` prints
/// after `error:`, or `None` when the program succeeds. The interpreter runs
/// on a thread of the stack the CLI gives it; only the error text leaves the
/// thread.
fn interpreter_error(source: &str) -> Option<String> {
    let source = source.to_owned();
    std::thread::Builder::new()
        .stack_size(INTERPRETER_STACK_BYTES)
        .spawn(move || match azro_interpreter::run(&source) {
            Err(ProgramError::Runtime(error)) => Some(error.to_string()),
            Err(ProgramError::Syntax(error)) => Some(format!("type error: {error}")),
            Ok(_) => None,
        })
        .expect("the interpreter thread")
        .join()
        .expect("the interpreter does not panic")
}

#[test]
fn the_compiled_programs_match_the_interpreter_on_the_corpus_subset() {
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let corpus = common::corpus_dir();
    let artifacts = artifacts_dir();
    let _ = std::fs::remove_dir_all(&artifacts);
    let (major, minor, patch) = inkwell::support::get_llvm_version();
    println!(
        "LLVM {major}.{minor}.{patch}; runtime static library {}; artifacts {}",
        runtime.display(),
        artifacts.display()
    );
    let mut failures: Vec<String> = Vec::new();
    let mut ran = 0;

    for (name, fixture) in fixtures() {
        let out_dir = artifacts.join(name);
        let options = CompileOptions {
            optimization: Optimization::Default,
            out_dir: out_dir.clone(),
            stem: name.to_owned(),
            target_triple: None,
        };
        let compiled = match compile_slice(&fixture, &options) {
            Ok(compiled) => compiled,
            Err(error) => {
                failures.push(format!("{name}: does not compile: {error}"));
                continue;
            }
        };
        let program = out_dir.join("program");
        if let Err(error) = link::link_executable(&compiled.object_path, &runtime, &program) {
            failures.push(format!("{name}: {error}"));
            continue;
        }
        let output = match run(&program) {
            Ok(output) => output,
            Err(error) => {
                failures.push(format!("{name}: cannot run {}: {error}", program.display()));
                continue;
            }
        };
        ran += 1;
        let status = output.status.code();
        let stdout = output.stdout.clone();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();

        // The interpreter's expectation: the corpus files, RET-6 for the
        // program without a corpus case, or, for a case recorded in `common`
        // (the corpus is not written by this crate), the output the
        // interpreter gave. The live interpreter runs the same source in this
        // process, on the 64 MiB thread `azroc run` gives it (RET-8); the
        // stack overflow alone is not run live, since its expected error is
        // the recorded RET-6 text.
        let (expected_stdout, expected_error, live_error) = if name == "stack_overflow" {
            (Vec::new(), Some(STACK_OVERFLOW_ERROR.to_owned()), None)
        } else if let Some(recorded) = common::recorded_case(name) {
            (
                recorded.stdout.to_vec(),
                None,
                interpreter_error(recorded.program),
            )
        } else {
            let case = match read_case(&corpus, name) {
                Ok(case) => case,
                Err(error) => {
                    failures.push(format!("{name}: {error}"));
                    continue;
                }
            };
            let source = match std::fs::read_to_string(&case.program) {
                Ok(source) => source,
                Err(error) => {
                    failures.push(format!("{name}: {}: {error}", case.program.display()));
                    continue;
                }
            };
            let expected_error = match &case.expectation {
                Expectation::Ok => None,
                Expectation::Error(text) => Some(text.clone()),
            };
            (case.stdout, expected_error, interpreter_error(&source))
        };

        let mut mismatches: Vec<String> = Vec::new();
        if stdout != expected_stdout {
            mismatches.push(format!(
                "stdout differs: compiled {:?}, interpreter {:?}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&expected_stdout)
            ));
        }
        match (&expected_error, &live_error) {
            (None, None) if status == Some(0) => {}
            (None, live) => mismatches.push(format!(
                "expected success (status 0), got status {status:?}, stderr {stderr:?}, interpreter error {live:?}"
            )),
            (Some(text), live) => {
                if status != Some(1) {
                    mismatches.push(format!("expected exit status 1, got {status:?}"));
                }
                // The rule of the corpus (`compat_corpus.rs` of `azro-cli`):
                // the standard error contains the text of the `.status` file,
                // which leaves out the kind of the diagnostic (`arithmetic
                // error: integer division overflow`).
                if !stderr.contains(text) {
                    mismatches.push(format!("stderr {stderr:?} does not contain {text:?}"));
                }
                if let Some(live) = live {
                    // `azroc run` prints `error: ` and the error of the
                    // interpreter; the compiled program prints the same line.
                    let line = format!("error: {live}");
                    if !stderr.contains(&line) {
                        mismatches.push(format!(
                            "stderr {stderr:?} does not contain {line:?}"
                        ));
                    }
                    if !live.contains(text) {
                        mismatches.push(format!(
                            "the corpus records {text:?}, the live interpreter raises {live:?}"
                        ));
                    }
                }
            }
        }
        println!(
            "case {name}: exit {status:?}, stdout {} bytes{}, stderr {stderr:?}, object {} bytes, {}",
            stdout.len(),
            if mismatches.is_empty() {
                " (match)"
            } else {
                " (MISMATCH)"
            },
            std::fs::metadata(&compiled.object_path).map_or(0, |meta| meta.len()),
            program.display()
        );
        for mismatch in mismatches {
            failures.push(format!(
                "{name}: {mismatch}\n--- lowered IR ---\n{}",
                compiled.ir_before
            ));
        }
        if std::env::var_os("AZRO_SLICE0_DUMP_IR").is_some() {
            println!(
                "=== {name}: Typed IR\n{}\n=== LLVM IR before\n{}\n=== LLVM IR after\n{}",
                azro_ir::printer::print_module(&fixture),
                compiled.ir_before,
                compiled.ir_after
            );
        }
    }

    assert_eq!(
        ran,
        fixtures().len(),
        "every fixture must compile, link and run"
    );
    assert!(
        failures.is_empty(),
        "{} differential failures:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
