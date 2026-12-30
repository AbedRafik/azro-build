//! The differential comparison of the first slice (`llvm23-1`): each fixture
//! lowers, compiles with the default LLVM pipeline, links with the runtime
//! static library and runs; its stdout, its exit status and its error are
//! compared with the recorded run of the same program: the `.out` and
//! `.status` files of the corpus, or the recording of [`common::recorded_case`]
//! for a fixture without a file in the corpus. A failing program prints on
//! stderr the complete text of its error after `error: `, as the runtime
//! composes it ([`common::runtime_error_text`]); the `.status` file records
//! that same text, the kind of the error included: the line of the retired
//! interpreter.
//!
//! Artifacts stay under `<profile dir>/azro-slice0/<case>/` (`<case>.o`,
//! `<case>.before.ll`, `<case>.after.ll`, `program`) so that the run on the
//! build mirror can hash them.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::PathBuf;

use azro_codegen::link::{self, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use common::{
    Expectation, PROGRAM_LIMIT_SECONDS, STACK_OVERFLOW_ERROR, fixtures, read_case, recorded_case,
    run_program, runtime_error_text,
};

/// `<profile dir>/azro-slice0`: four levels above the test executable.
fn artifacts_dir() -> PathBuf {
    let exe = std::env::current_exe().expect("the test executable");
    exe.ancestors()
        .nth(4)
        .expect("the profile directory")
        .join("azro-slice0")
}

#[test]
fn the_compiled_programs_reproduce_the_recorded_runs_on_the_corpus_subset() {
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
        let output = match run_program(&program, PROGRAM_LIMIT_SECONDS) {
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

        // The recorded run: the corpus files, RET-6 for the program without
        // a corpus case, or the recording of `common` for a case the corpus
        // does not hold (the recorded program ends with status 0).
        let (expected_stdout, expected_error) = if name == "stack_overflow" {
            (Vec::new(), Some(STACK_OVERFLOW_ERROR.to_owned()))
        } else if let Some(recorded) = recorded_case(name) {
            (recorded.stdout.to_vec(), None)
        } else {
            let case = match read_case(&corpus, name) {
                Ok(case) => case,
                Err(error) => {
                    failures.push(format!("{name}: {error}"));
                    continue;
                }
            };
            let expected_error = match &case.expectation {
                Expectation::Ok => None,
                Expectation::Error(text) => Some(text.clone()),
            };
            (case.stdout, expected_error)
        };

        let mut mismatches: Vec<String> = Vec::new();
        if stdout != expected_stdout {
            mismatches.push(format!(
                "stdout differs: compiled {:?}, recorded {:?}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&expected_stdout)
            ));
        }
        match &expected_error {
            None if status == Some(0) => {}
            None => mismatches.push(format!(
                "expected success (status 0), got status {status:?}, stderr {stderr:?}"
            )),
            Some(text) => {
                if status != Some(1) {
                    mismatches.push(format!("expected exit status 1, got {status:?}"));
                }
                // The rule of the corpus, as the tests `run_command` and
                // `build_command` of `azro-cli` pin it: the standard error is
                // the text of the `.status` file after `error: `, the kind of
                // the error included (`arithmetic error: division by zero`).
                if !stderr.contains(text) {
                    mismatches.push(format!("stderr {stderr:?} does not contain {text:?}"));
                }
                // The compiled program prints `error: ` and the complete
                // text of the error, as the runtime composes it.
                let line = format!("error: {}", runtime_error_text(text));
                if !stderr.contains(&line) {
                    mismatches.push(format!("stderr {stderr:?} does not contain {line:?}"));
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
