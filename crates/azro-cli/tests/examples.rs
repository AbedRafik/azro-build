// Integration test: verify that all examples/*.az files run without errors.
//
// This test runs the `azroc` binary (built automatically by Cargo for the
// test invocation) as a subprocess against each .az file in examples/ and
// checks that the exit code is 0.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// Locate the `azroc` binary that Cargo built for this test.
///
/// Cargo automatically sets `CARGO_BIN_EXE_<name>` to the absolute path of
/// the binary when running integration tests. This works regardless of whether
/// the build is in debug or release mode, so the test no longer requires a
/// separate `cargo build --release` step.
///
/// As a fallback (e.g. when the test is invoked outside of `cargo test`), we
/// also probe the well-known release/debug target directories.
fn azroc_binary() -> PathBuf {
    // Preferred path: cargo injects this env var automatically for tests
    // declared inside the `azro-cli` package.
    if let Ok(path) = std::env::var("CARGO_BIN_EXE_azroc") {
        let p = PathBuf::from(path);
        if p.exists() {
            return p;
        }
    }

    // Fallbacks: look for release then debug binaries at the usual locations.
    let candidates = [
        PathBuf::from("target/release/azroc"),
        PathBuf::from("target/debug/azroc"),
        PathBuf::from("../target/release/azroc"),
        PathBuf::from("../target/debug/azroc"),
        PathBuf::from("../../target/release/azroc"),
        PathBuf::from("../../target/debug/azroc"),
    ];
    for p in &candidates {
        if p.exists() {
            return p.clone();
        }
    }
    panic!(
        "azroc binary not found. Run `cargo build` (or `cargo build --release`) \
         before invoking this test outside of `cargo test`."
    );
}

fn collect_examples() -> Vec<PathBuf> {
    let mut files = Vec::new();
    // Search a few likely locations for the examples/ directory, since the
    // integration test's CWD can be either the workspace root, the crate
    // directory, or somewhere else entirely.
    let candidates = [
        PathBuf::from("examples"),
        PathBuf::from("../../examples"),
        PathBuf::from("../../../examples"),
    ];
    let examples_dir = match candidates.iter().find(|p| p.is_dir()) {
        Some(p) => p.clone(),
        None => return files,
    };
    for entry in std::fs::read_dir(&examples_dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_file() && path.extension().is_some_and(|e| e == "az") {
            files.push(path);
        }
    }
    files.sort();
    files
}

/// Provide canned stdin input for examples that call `input()`.
///
/// Examples that don't read stdin will simply ignore the piped input.
/// Examples that do read stdin will receive these lines in order.
///
/// The examples interpret these raw lines themselves, including any optional
/// conversions and validation they choose to perform.
fn canned_stdin(path: &std::path::Path) -> &'static [u8] {
    match path.file_name().and_then(|n| n.to_str()) {
        // calculator_interactive.az: op, then two floats
        Some("calculator_interactive.az") => b"+\n10\n5\n",
        // form.az: name, email, age, role, newsletter, country
        Some("form.az") => b"Alice\nalice@example.com\n25\ndeveloper\nyes\nUnknown\n",
        // input_demo.az: name, age, color, city, email
        Some("input_demo.az") => b"Alice\n25\nblue\n\nalice@example.com\n",
        _ => &[],
    }
}

#[test]
fn test_all_examples_run() {
    let azroc = azroc_binary();
    let examples = collect_examples();

    if examples.is_empty() {
        eprintln!("warning: no examples found in examples/");
        return;
    }

    let mut failures = Vec::new();
    for file in &examples {
        // Skip examples that require live network access — they are
        // inherently flaky in CI / offline environments and we don't
        // want a network glitch to fail the build.
        let requires_network = matches!(file.file_name().and_then(|n| n.to_str()), Some("http.az"));
        if requires_network && std::env::var("AZRO_TEST_NETWORK").is_err() {
            eprintln!(
                "warning: skipping {} (requires network; set AZRO_TEST_NETWORK=1 to enable)",
                file.display()
            );
            continue;
        }

        let stdin_input = canned_stdin(file);

        let mut cmd = Command::new(&azroc);
        cmd.arg("run").arg(file);

        if stdin_input.is_empty() {
            // No stdin required — inherit nothing (close stdin).
            cmd.stdin(Stdio::null());
        } else {
            // Feed canned input through a pipe.
            cmd.stdin(Stdio::piped());
            cmd.stdout(Stdio::piped());
            cmd.stderr(Stdio::piped());
        }

        let result = if stdin_input.is_empty() {
            cmd.output()
        } else {
            let mut child = match cmd.spawn() {
                Ok(c) => c,
                Err(e) => {
                    failures.push((
                        file.display().to_string(),
                        format!("failed to spawn: {}", e),
                    ));
                    continue;
                }
            };
            if let Some(mut child_stdin) = child.stdin.take() {
                let _ = child_stdin.write_all(stdin_input);
                // Drop stdin to signal EOF.
            }
            child.wait_with_output()
        };

        match result {
            Ok(output) => {
                if !output.status.success() {
                    let stderr = String::from_utf8_lossy(&output.stderr);
                    let stdout = String::from_utf8_lossy(&output.stdout);
                    let mut msg = stderr.to_string();
                    if !stdout.is_empty() {
                        msg.push_str("\n--- stdout ---\n");
                        msg.push_str(&stdout);
                    }
                    failures.push((file.display().to_string(), msg));
                }
            }
            Err(e) => {
                failures.push((
                    file.display().to_string(),
                    format!("failed to spawn: {}", e),
                ));
            }
        }
    }

    if !failures.is_empty() {
        let mut msg = format!("{} example(s) failed:\n\n", failures.len());
        for (file, err) in &failures {
            msg.push_str(&format!("--- {} ---\n{}\n\n", file, err));
        }
        panic!("{}", msg);
    }
}

#[test]
fn input_rule_pipeline_preserves_text_and_supports_custom_validation() {
    use std::time::{SystemTime, UNIX_EPOCH};

    let azroc = azroc_binary();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock should be after UNIX epoch")
        .as_nanos();
    let script =
        std::env::temp_dir().join(format!("azro-input-{}-{}.az", std::process::id(), nonce));

    std::fs::write(
        &script,
        r#"fn validate_age(value)
    if value < 13 or value > 100
        "Age must be between 13 and 100"
    else
        null

simple = input()
if simple != "plain text"
    raise "input() without rules or a prompt should return plain text"

raw = input("Raw: ")
if raw != "  keep spaces  "
    raise "input changed raw text"
blank = input("Blank: ")
if blank != ""
    raise "input did not accept a blank line"

age = input("Age: ", {
    "trim": true,
    "convert": int,
    "validate": validate_age,
    "attempts": 3
})
if age != 22
    raise "input did not return the validated converted value"

default_age = input("Default age: ", {
    "default": 18,
    "convert": int,
    "validate": validate_age
})
if default_age != 18
    raise "typed defaults must skip text conversion but still be validated"

unlimited = input("Unlimited: ", {"convert": int, "attempts": 0})
if unlimited != 7
    raise "zero attempts should allow retries until input is valid"
? "INPUT_RULES_OK"
"#,
    )
    .expect("input rule script should be written");

    let mut child = Command::new(&azroc)
        .arg("run")
        .arg(&script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("azroc should start");
    child
        .stdin
        .take()
        .expect("stdin should be piped")
        .write_all(b"plain text\n  keep spaces  \r\n\nnot-a-number\n9\n 22 \n\nnot-a-number\n7\n")
        .expect("test input should be written");
    let output = child.wait_with_output().expect("azroc should finish");

    assert!(
        output.status.success(),
        "input rule script failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("INPUT_RULES_OK"),
        "the rule script should reach its success marker: {}",
        stdout
    );
    assert!(
        stdout.contains("invalid literal for int"),
        "conversion errors should be displayed before retrying"
    );
    assert!(
        stdout.contains("Age must be between 13 and 100"),
        "custom validator messages should be displayed before retrying"
    );

    // A broken normalizer is a program error, not bad user input. Do not retry it.
    std::fs::write(
        &script,
        r#"fn invalid_normalizer(value)
    123

answer = input("Contract: ", {
    "normalize": invalid_normalizer,
    "attempts": 3
})
"#,
    )
    .expect("invalid normalizer script should be written");
    let mut contract_child = Command::new(&azroc)
        .arg("run")
        .arg(&script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("azroc should start for invalid normalizer test");
    contract_child
        .stdin
        .take()
        .expect("stdin should be piped")
        .write_all(b"text\n")
        .expect("contract test input should be written");
    let contract_output = contract_child
        .wait_with_output()
        .expect("invalid normalizer run should finish");
    assert!(
        !contract_output.status.success(),
        "a normalizer returning a non-string must fail"
    );
    let contract_stdout = String::from_utf8_lossy(&contract_output.stdout);
    assert_eq!(
        contract_stdout.matches("Contract: ").count(),
        1,
        "an invalid normalizer return must not be retried: {}",
        contract_stdout
    );
    assert!(
        String::from_utf8_lossy(&contract_output.stderr).contains("normalize' must return text"),
        "the invalid normalizer contract should be reported"
    );

    std::fs::write(&script, "import input\n")
        .expect("removed input-module test script should be written");
    let removed_module = Command::new(&azroc)
        .arg("run")
        .arg(&script)
        .stdin(Stdio::null())
        .output()
        .expect("azroc should reject the removed input module");
    assert!(
        !removed_module.status.success(),
        "input must be a language builtin, not an importable module"
    );

    std::fs::remove_file(&script).expect("temporary input script should be removed");
}
