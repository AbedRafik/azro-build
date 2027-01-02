//! The corpus case `L1/builtin_chr_hex` through `azroc run` (AZ-0342): with
//! the feature `llvm23-1` the two built-ins `chr(n)` and `hex(n)` run natively
//! and the program prints its recording, written from the contract. Without
//! the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

// This binary reads `NEXT_STEP` and `llvm` alone; `outside` stays unused.
#[allow(dead_code)]
mod common;

use std::path::PathBuf;
use std::process::{Command, Stdio};

/// The source of the case, beside its recording and its status.
fn source() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/compat/L1/builtin_chr_hex.az")
}

/// `azroc run` of the case: its output, its error and whether it succeeded.
fn run() -> (String, String, bool) {
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(source())
        .stdin(Stdio::null())
        .output()
        .expect("`azroc` runs");
    (
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        String::from_utf8_lossy(&output.stderr).replace('\r', ""),
        output.status.success(),
    )
}

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    /// Without LLVM nothing runs: a failure, nothing on the output stream,
    /// and the refusal of the build with its next step.
    #[test]
    fn nothing_runs_without_llvm_support() {
        let (out, err, ok) = run();
        assert!(!ok, "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.starts_with(&common::llvm()), "{err}");
        assert!(err.ends_with(common::NEXT_STEP), "{err}");
    }
}

/// The case runs natively: `print(chr(65))` prints `A`, `print(hex(255))`
/// prints `0xff`, and every other line is the recording of the contract; a
/// success, no error.
#[cfg(feature = "llvm23-1")]
#[test]
fn chr_and_hex_print_the_recording_of_the_contract_natively() {
    let (out, err, ok) = run();
    assert!(ok, "{err}");
    assert!(err.is_empty(), "{err}");
    let recording = std::fs::read_to_string(source().with_extension("out"))
        .expect("the recording of the case")
        .replace('\r', "");
    assert_eq!(out, recording);
    assert!(out.starts_with("A\n0xff\n"), "{out}");
}
