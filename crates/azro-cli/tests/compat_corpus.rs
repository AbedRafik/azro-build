//! Compatibility corpus for the Azro interpreter.
//!
//! Every case under `tests/compat/<layer>/` is three files with the same base name:
//!
//! * `<name>.az` is the program.
//! * `<name>.out` is the exact standard output the program must produce; it is empty when the
//!   program prints nothing.
//! * `<name>.status` is `ok`, or `error <text>`: the program must then exit with status 1 and
//!   its standard error must contain `<text>`.
//!
//! The test starts the real `azroc run <program>` binary for every case, with `NO_COLOR=1`, and
//! compares the result with the recorded expectation. The corpus files are read when the test
//! runs; nothing from the corpus is embedded in the test binary.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// Layers of the corpus. Each one is a directory below `tests/compat/`.
const LAYERS: [&str; 2] = ["L0", "L1"];

const PROGRAM_EXTENSION: &str = "az";
const OUTPUT_EXTENSION: &str = "out";
const STATUS_EXTENSION: &str = "status";

/// What a case expects from its program, read from `<name>.status`.
enum Expectation {
    /// The program succeeds and prints exactly the content of `<name>.out`.
    Ok,
    /// The program fails and its standard error contains the text.
    Error(String),
}

/// The files of one case that are present in its layer directory.
#[derive(Default)]
struct CaseFiles {
    program: bool,
    output: bool,
    status: bool,
}

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("compat")
}

/// Lists the base names found in a layer directory, with the files present for each.
fn list_layer(dir: &Path) -> Result<BTreeMap<String, CaseFiles>, String> {
    let entries =
        fs::read_dir(dir).map_err(|error| format!("cannot read {}: {error}", dir.display()))?;
    let mut files = BTreeMap::new();
    for entry in entries {
        let path = entry
            .map_err(|error| format!("cannot read {}: {error}", dir.display()))?
            .path();
        let extension = path.extension().and_then(|value| value.to_str());
        let stem = path.file_stem().and_then(|value| value.to_str());
        let (Some(stem), Some(extension)) = (stem, extension) else {
            continue;
        };
        // Files with other extensions (editor backups, notes) are not part of the corpus.
        let known = matches!(
            extension,
            PROGRAM_EXTENSION | OUTPUT_EXTENSION | STATUS_EXTENSION
        );
        if !known {
            continue;
        }
        let case: &mut CaseFiles = files.entry(stem.to_string()).or_default();
        match extension {
            PROGRAM_EXTENSION => case.program = true,
            OUTPUT_EXTENSION => case.output = true,
            STATUS_EXTENSION => case.status = true,
            _ => {}
        }
    }
    Ok(files)
}

fn read_expectation(path: &Path) -> Result<Expectation, String> {
    let text = fs::read_to_string(path)
        .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let first_line = text.lines().next().unwrap_or_default();
    if first_line == "ok" {
        return Ok(Expectation::Ok);
    }
    match first_line
        .strip_prefix("error ")
        .filter(|text| !text.is_empty())
    {
        Some(text) => Ok(Expectation::Error(text.to_string())),
        None => Err(format!(
            "{}: the first line must be `ok` or `error <text>`, found {first_line:?}",
            path.display()
        )),
    }
}

fn read_bytes(path: &Path) -> Result<Vec<u8>, String> {
    let bytes =
        fs::read(path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    // A checkout on Windows can turn each line feed into a carriage return and a line feed,
    // while the interpreter always prints a line feed. The expectation is compared without
    // carriage returns, so the same corpus passes on every platform.
    let mut normalized = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'\r' && bytes.get(index + 1) == Some(&b'\n') {
            index += 1;
            continue;
        }
        normalized.push(bytes[index]);
        index += 1;
    }
    Ok(normalized)
}

/// Starts `azroc run` for the program and waits for it to finish.
fn run_program(program: &Path) -> Result<Output, String> {
    Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(program)
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot start azroc for {}: {error}", program.display()))
}

/// Describes where two outputs differ, for the failure message.
fn describe_difference(expected: &[u8], actual: &[u8]) -> String {
    let expected_lines = expected.split(|byte| *byte == b'\n');
    let actual_lines = actual.split(|byte| *byte == b'\n');
    for (index, (want, got)) in expected_lines.zip(actual_lines).enumerate() {
        if want != got {
            return format!(
                "first difference at output line {}: expected {:?}, got {:?}",
                index + 1,
                String::from_utf8_lossy(want),
                String::from_utf8_lossy(got)
            );
        }
    }
    let count = |bytes: &[u8]| bytes.split(|byte| *byte == b'\n').count();
    format!(
        "the first lines are equal, but the outputs differ in length: expected {} line(s), got {}",
        count(expected),
        count(actual)
    )
}

/// Runs one case and returns a description of the failure, or `None` when it matches.
fn check_case(program: &Path, expectation: &Expectation, expected_stdout: &[u8]) -> Option<String> {
    let output = match run_program(program) {
        Ok(output) => output,
        Err(message) => return Some(message),
    };
    let stderr = String::from_utf8_lossy(&output.stderr);
    let compare_stdout = || {
        (output.stdout != expected_stdout)
            .then(|| describe_difference(expected_stdout, &output.stdout))
    };

    match expectation {
        Expectation::Ok => {
            if !output.status.success() {
                return Some(format!(
                    "expected success, but the program failed ({}) with standard error:\n{stderr}",
                    output.status
                ));
            }
            compare_stdout()
        }
        Expectation::Error(text) => {
            if output.status.success() {
                return Some(format!(
                    "expected an error containing {text:?}, but the program succeeded"
                ));
            }
            // A language, parse or limit error exits with status 1. Another status (a host
            // abort ends with 101) is not the recorded behaviour.
            if output.status.code() != Some(1) {
                return Some(format!(
                    "expected exit status 1 with an error containing {text:?}, but the program exited with {}",
                    output.status
                ));
            }
            if !stderr.contains(text.as_str()) {
                return Some(format!(
                    "expected standard error to contain {text:?}, but it was:\n{stderr}"
                ));
            }
            compare_stdout()
        }
    }
}

#[test]
fn compat_corpus_matches_interpreter() {
    let root = corpus_dir();
    let mut failures = Vec::new();
    let mut checked = 0;

    for layer in LAYERS {
        let dir = root.join(layer);
        let files = match list_layer(&dir) {
            Ok(files) => files,
            Err(message) => {
                failures.push(format!("{layer}: {message}"));
                continue;
            }
        };
        if files.is_empty() {
            failures.push(format!("{layer}: the layer has no case"));
        }
        for (name, present) in files {
            let case = format!("{layer}/{name}");
            let program = dir.join(format!("{name}.{PROGRAM_EXTENSION}"));
            let output = dir.join(format!("{name}.{OUTPUT_EXTENSION}"));
            let status = dir.join(format!("{name}.{STATUS_EXTENSION}"));

            let mut complete = true;
            for (file, is_present) in [
                (&program, present.program),
                (&output, present.output),
                (&status, present.status),
            ] {
                if !is_present {
                    failures.push(format!(
                        "{case}: missing {}",
                        file.file_name().unwrap().to_string_lossy()
                    ));
                    complete = false;
                }
            }
            if !complete {
                continue;
            }

            let expectation = match read_expectation(&status) {
                Ok(expectation) => expectation,
                Err(message) => {
                    failures.push(format!("{case}: {message}"));
                    continue;
                }
            };
            let expected_stdout = match read_bytes(&output) {
                Ok(bytes) => bytes,
                Err(message) => {
                    failures.push(format!("{case}: {message}"));
                    continue;
                }
            };

            checked += 1;
            if let Some(message) = check_case(&program, &expectation, &expected_stdout) {
                failures.push(format!("{case}: {message}"));
            }
        }
    }

    if !failures.is_empty() {
        panic!(
            "{} compat corpus failure(s); {} case(s) were run:\n  {}",
            failures.len(),
            checked,
            failures.join("\n  ")
        );
    }
}
