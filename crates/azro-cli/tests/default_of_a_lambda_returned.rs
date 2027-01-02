//! The default of a lambda a function returns, through `azroc run` (AZ-0363;
//! the decision (B-57)): the module body calls, through a value naming it, a
//! lambda defined inside a function whose default reads a module-level
//! binding (`let h = g()` then `? h(1)`). The call binds the default by the
//! signature of the lambda, and the helper of the default reads the slot of
//! the binding at each call, as the helper of a lambda of the module body
//! does, so the call prints `1 + n` and a rebinding of the module body is
//! seen. A default that reads a name no binding defines stays refused, with
//! the cause, at the statement of the module body that needs it. With the
//! feature `llvm23-1` the programs run natively and print their values;
//! without the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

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
        "azro_default_of_a_lambda_returned_{}_{}.az",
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

/// The function returns a lambda whose default reads the binding; the body
/// holds the lambda in a value and calls it without the argument: `1 + 2`.
const THROUGH_VALUE: &str = "n = 2\nfn g()\n    return (a, b = n) => a + b\nlet h = g()\n? h(1)\n";

/// The one-step form: `1 + 2`.
const DIRECT: &str = "n = 2\nfn g()\n    return (a, b = n) => a + b\n? g()(1)\n";

/// The default is evaluated at each call that needs it and reads the slot of
/// the binding then: `1 + 2`, then after a rebinding `1 + 5`; a call that
/// gives the argument does not evaluate the default: `1 + 10`.
const REBOUND: &str = "n = 2\nfn g()\n    return (a, b = n) => a + b\nlet h = g()\n? h(1)\nn = \
                       5\n? h(1)\n? h(1, 10)\n";

/// The programs that run, which the module without LLVM refuses as a build
/// without LLVM does.
#[cfg(not(feature = "llvm23-1"))]
const PROGRAMS: [&str; 3] = [THROUGH_VALUE, DIRECT, REBOUND];

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;
    use common::{NEXT_STEP, outside};

    /// Without LLVM nothing runs, whatever the program holds: the refusal of
    /// the build (whatever the arguments of `outside` are here), a failure,
    /// nothing on the output stream.
    #[test]
    fn nothing_runs_without_llvm_support() {
        for source in PROGRAMS {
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
    use common::{NEXT_STEP, outside};

    /// The call through the value the body holds evaluates the default,
    /// which reads the binding: `3`.
    #[test]
    fn test_the_default_of_a_lambda_returned_reads_a_module_level_binding() {
        let (_, out, err, ok) = run(THROUGH_VALUE);
        assert!(ok, "{THROUGH_VALUE}\nstderr: {err}");
        assert_eq!(out, "3\n", "{THROUGH_VALUE}");
    }

    /// The one-step form binds the default the same way: `3`.
    #[test]
    fn test_the_default_of_a_lambda_returned_binds_at_a_call_through_the_result_of_a_call() {
        let (_, out, err, ok) = run(DIRECT);
        assert!(ok, "{DIRECT}\nstderr: {err}");
        assert_eq!(out, "3\n", "{DIRECT}");
    }

    /// The default reads the binding at each call: `3`, then `6` after the
    /// rebinding; an argument given is used as it is: `11`.
    #[test]
    fn test_the_default_of_a_lambda_returned_is_evaluated_at_each_call() {
        let (_, out, err, ok) = run(REBOUND);
        assert!(ok, "{REBOUND}\nstderr: {err}");
        assert_eq!(out, "3\n6\n11\n", "{REBOUND}");
    }

    /// A default that reads a name no binding defines is refused with the
    /// cause, at the statement of the module body that needs it (the call).
    #[test]
    fn test_a_default_of_a_lambda_returned_that_reads_an_unknown_name_is_refused_at_the_call() {
        let source = "n = 2\nfn g()\n    return (a, b = q) => a + b\nlet h = g()\n? h(1)\n";
        let (file, out, err, ok) = run(source);
        assert!(!ok, "{source}\n{out}");
        assert!(out.is_empty(), "{source}\n{out}");
        let refusal = outside(
            "the top level of the file",
            "`q`, which is neither a parameter nor a local of the function",
            &file.display().to_string(),
            5,
            1,
        );
        assert!(err.starts_with(&refusal), "{source}\n{err}");
        assert!(err.ends_with(NEXT_STEP), "{source}\n{err}");
    }
}
