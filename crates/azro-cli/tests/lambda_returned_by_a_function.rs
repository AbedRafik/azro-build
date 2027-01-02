//! A lambda of the module body reached through a value, and the default value
//! of a lambda of the module body, through `azroc run` (AZ-0348; the decision
//! (B-57)): the module body calls through a value the lambda a function
//! returns (`let h = g()` then `? h()`), and a lambda whose default reads a
//! module-level binding is called without the argument. The lifted function
//! and the helper of the default read the slot of the binding at each call,
//! so a rebinding of the module body is seen. With the feature `llvm23-1` the
//! programs run natively and print their values; without the feature nothing
//! runs: `LLVM_NOT_COMPILED_IN`.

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
        "azro_lambda_returned_by_a_function_{}_{}.az",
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

/// The function returns a lambda that reads the binding; the body holds the
/// lambda in a value, rebinds the binding and calls the value: the call
/// prints the value of the rebinding.
const RETURNED: &str = "n = 1\nfn g()\n    return () => n\nlet h = g()\nn = 2\n? h()\n";

/// The default of the lambda reads the binding: each call that omits the
/// argument evaluates the default, which reads the slot of the binding.
const DEFAULT: &str = "n = 1\nlet f = (a, b = n) => a + b\n? f(1)\nn = 5\n? f(1)\n";

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;
    use common::{NEXT_STEP, outside};

    /// Without LLVM nothing runs, whatever the program holds: the refusal of
    /// the build (whatever the arguments of `outside` are here), a failure,
    /// nothing on the output stream.
    #[test]
    fn nothing_runs_without_llvm_support() {
        for source in [RETURNED, DEFAULT] {
            let (file, out, err, ok) = run(source);
            assert!(!ok, "{source}\n{err}");
            assert!(out.is_empty(), "{source}\n{out}");
            let refusal = outside("", "", &file.display().to_string(), 0, 0);
            assert!(err.starts_with(&refusal), "{source}\n{err}");
            assert!(err.ends_with(NEXT_STEP), "{source}\n{err}");
        }
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    /// The call through the value reaches the lifted lambda, which reads the
    /// slot of the binding at its call: `2`, the value of the rebinding.
    #[test]
    fn test_a_lambda_a_function_returns_reads_the_binding_through_a_value() {
        let (_, out, err, ok) = run(RETURNED);
        assert!(ok, "{RETURNED}\nstderr: {err}");
        assert_eq!(out, "2\n", "{RETURNED}");
    }

    /// The default is evaluated at each call and reads the slot of the
    /// binding: `1 + 1`, then `1 + 5` after the rebinding.
    #[test]
    fn test_the_default_of_a_lambda_reads_the_binding_at_each_call() {
        let (_, out, err, ok) = run(DEFAULT);
        assert!(ok, "{DEFAULT}\nstderr: {err}");
        assert_eq!(out, "2\n6\n", "{DEFAULT}");
    }
}
