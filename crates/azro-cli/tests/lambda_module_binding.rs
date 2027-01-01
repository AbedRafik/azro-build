//! A lambda of the module body that reads a module-level binding through
//! `azroc run` (AZ-0344; the decision B-52): the lifted function reads the
//! slot of the binding at its call, as a lambda inside a function does, so a
//! rebinding of the module body between the creation of the lambda and its
//! call is seen. With the feature `llvm23-1` the program runs natively and
//! prints the rebound value; without the feature nothing runs:
//! `LLVM_NOT_COMPILED_IN`.

// With the feature `llvm23-1` this binary never reads the refusal of the
// build (`common::llvm`), which the clippy of the native commands would
// refuse as dead code; without the feature the attribute is inert.
#[cfg_attr(feature = "llvm23-1", allow(dead_code))]
mod common;

use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// `azroc run` of `source`: the file, its output, its error and whether it
/// succeeded. The file is a new one at each call: the tests of this binary
/// run in parallel, and one source must not overwrite another before its
/// command is spawned.
fn run(source: &str) -> (PathBuf, String, String, bool) {
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let file = std::env::temp_dir().join(format!(
        "azro_lambda_module_binding_{}_{}.az",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&file, source).expect("the source is written");
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&file)
        .stdin(Stdio::null())
        .output()
        .expect("`azroc` runs");
    let _ = std::fs::remove_file(&file);
    (
        file,
        String::from_utf8_lossy(&output.stdout).to_string(),
        String::from_utf8_lossy(&output.stderr).to_string(),
        output.status.success(),
    )
}

/// The lambda reads the binding where it is created, the module body
/// rebinds it, and the call prints the value of the rebinding.
const REBOUND: &str = "n = 1\nlet f = () => n\nn = 2\n? f()\n";

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;
    use common::{NEXT_STEP, outside};

    /// Without LLVM nothing runs: the refusal of the build, a failure,
    /// nothing on the output stream.
    #[test]
    fn nothing_runs_without_llvm_support() {
        let (file, out, err, ok) = run(REBOUND);
        assert!(!ok, "{REBOUND}\n{err}");
        assert!(out.is_empty(), "{REBOUND}\n{out}");
        let refusal = outside("", "", &file.display().to_string(), 0, 0);
        assert!(err.starts_with(&refusal), "{REBOUND}\n{err}");
        assert!(err.ends_with(NEXT_STEP), "{REBOUND}\n{err}");
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    /// The binding is read at the call of the lambda: the call follows the
    /// rebinding and prints `2`, with a success and no error.
    #[test]
    fn test_a_lambda_of_the_module_body_prints_the_value_after_a_rebinding() {
        let (_, out, err, ok) = run(REBOUND);
        assert!(ok, "{REBOUND}\nstderr: {err}");
        assert_eq!(out, "2\n", "{REBOUND}");
    }
}
