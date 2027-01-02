//! A call through the result of a call through `azroc run` (AZ-0351; the
//! decision (B-61)): the module body calls the lambda a function returns
//! where the function returns it (`? g()()`), without binding it first, as
//! `let h = g()` then `? h()` does (`lambda_returned_by_a_function.rs`). The
//! function value `g()` gives is called through the form a `let` binding
//! uses, and the lifted lambda reads the slot of the binding at its call, so
//! a rebinding of the module body is seen. With the feature `llvm23-1` the
//! program runs natively and prints its value; without the feature nothing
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
        "azro_call_through_the_result_of_a_call_{}_{}.az",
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

/// The function returns a lambda that reads the binding; the body rebinds
/// the binding and calls the lambda through the result of the call, without
/// binding it: the call prints the value of the rebinding.
const RETURNED: &str = "n = 1\nfn g()\n    return () => n\nn = 2\n? g()()\n";

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;
    use common::{NEXT_STEP, outside};

    /// Without LLVM nothing runs, whatever the program holds: the refusal of
    /// the build (whatever the arguments of `outside` are here), a failure,
    /// nothing on the output stream.
    #[test]
    fn nothing_runs_without_llvm_support() {
        let (file, out, err, ok) = run(RETURNED);
        assert!(!ok, "{RETURNED}\n{err}");
        assert!(out.is_empty(), "{RETURNED}\n{out}");
        let refusal = outside("", "", &file.display().to_string(), 0, 0);
        assert!(err.starts_with(&refusal), "{RETURNED}\n{err}");
        assert!(err.ends_with(NEXT_STEP), "{RETURNED}\n{err}");
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    /// The call through the result of `g()` reaches the lifted lambda, which
    /// reads the slot of the binding at its call: `2`, the value of the
    /// rebinding, as the two-step form prints it.
    #[test]
    fn test_a_call_through_the_result_of_a_call_reaches_the_lambda_a_function_returns() {
        let (_, out, err, ok) = run(RETURNED);
        assert!(ok, "{RETURNED}\nstderr: {err}");
        assert_eq!(out, "2\n", "{RETURNED}");
    }
}
