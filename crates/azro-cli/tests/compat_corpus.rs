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
//! runs; nothing from the corpus is embedded in the test binary. The cases in [`MODULE_CASES`]
//! are the exception: their files stay, but they are not run.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// Layers of the corpus. Each one is a directory below `tests/compat/`.
const LAYERS: [&str; 2] = ["L0", "L1"];

const PROGRAM_EXTENSION: &str = "az";
const OUTPUT_EXTENSION: &str = "out";
const STATUS_EXTENSION: &str = "status";

/// The cases whose program imports a module of the standard library of the
/// interpreter. The library is retired (decision D0032, slice R4): its crate
/// is gone and `import <module>` fails as an unknown module, so these cases
/// can no longer run here. Their files stay in the corpus, where the native
/// suite of `azro-codegen` inventories them and refuses an import.
const MODULE_CASES: [&str; 8] = [
    "L0/syntax_import",
    "L0/syntax_pipeline",
    "L1/list_filter",
    "L1/list_filter_predicate_error",
    "L1/list_map",
    "L1/list_map_callee_error",
    "L1/list_map_not_callable",
    "L1/syntax_list_append",
];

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
    let mut skipped = 0;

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
            if MODULE_CASES.contains(&case.as_str()) {
                skipped += 1;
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

    // Every excluded case is still in the corpus: a list that names a case
    // which is gone or was renamed would exclude nothing and hide it.
    if skipped != MODULE_CASES.len() {
        failures.push(format!(
            "{} case(s) of MODULE_CASES were skipped, but the list names {}",
            skipped,
            MODULE_CASES.len()
        ));
    }

    if !failures.is_empty() {
        panic!(
            "{} compat corpus failure(s); {} case(s) were run, {} skipped:\n  {}",
            failures.len(),
            checked,
            skipped,
            failures.join("\n  ")
        );
    }
}

/// The cases of L1 whose program does not parse. Before card AZ-0033, `azroc run` printed
/// `error: type error: parse error: ...` for them: the error of the parser was wrapped in a
/// type error. Their `.status` file holds the text after `error: parse error: `, which the old
/// diagnostic also contained, so the kind of the diagnostic is checked here.
/// The spellings that left the language (card AZ-0049) are rejected by the parser:
/// `def`, a header without its parentheses, `True`, `False`, `none` and `None`.
const PARSE_ERROR_CASES: [&str; 10] = [
    "parse_chained_comparison",
    "parse_adjacent_literals",
    "parse_type_before_name",
    "removed_def",
    "removed_params_without_parens",
    "removed_fn_without_parens",
    "removed_true",
    "removed_false",
    "removed_none",
    "removed_none_capitalised",
];

#[test]
fn a_parse_error_and_a_type_error_keep_their_kind() {
    let l1 = corpus_dir().join("L1");
    for name in PARSE_ERROR_CASES {
        let program = l1.join(format!("{name}.{PROGRAM_EXTENSION}"));
        let output = run_program(&program).expect("azroc starts for the program of the corpus");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(1),
            "{name}: the program must exit with status 1"
        );
        assert!(
            stderr.starts_with("error: parse error: "),
            "{name}: standard error was:\n{stderr}"
        );
        assert!(
            !stderr.contains("type error"),
            "{name}: standard error was:\n{stderr}"
        );
        assert!(
            output.stdout.is_empty(),
            "{name}: the program printed its output"
        );
    }

    // A type error at run time keeps its kind and its text: the case L0 `int_add_type_error`.
    let program = corpus_dir()
        .join("L0")
        .join(format!("int_add_type_error.{PROGRAM_EXTENSION}"));
    let output = run_program(&program).expect("azroc starts for the program of the corpus");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(1),
        "standard error was:\n{stderr}"
    );
    assert!(
        stderr.starts_with("error: type error: unsupported operator on int and str: Add"),
        "standard error was:\n{stderr}"
    );
}
