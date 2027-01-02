//! The signature of the result of a call through `azroc run` (AZ-0357; the
//! decision (B-71)): a function whose every `return` is one lambda or one
//! named function of the file publishes that function as the signature of
//! its result, so a call through `g()` binds its keyword arguments and its
//! defaults by that signature, and a named function is called directly. A
//! function whose returns differ keeps the call through its result dynamic,
//! as before. With the feature `llvm23-1` the programs run natively and
//! print their values; without the feature nothing runs:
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
        "azro_signature_of_a_call_result_{}_{}.az",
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

/// The function returns a lambda; the keyword argument of the call through
/// its result binds the parameter by name: `3 + 2`.
const KEYWORD: &str = "n = 2\nfn g()\n    return (a) => a + n\n? g()(a = 3)\n";

/// The lambda has a default: a call that omits the argument evaluates it,
/// and one that gives both by name binds them: `1 + 10`, then `1 + 5`.
const DEFAULT: &str = "fn g()\n    return (a, b = 10) => a + b\n? g()(1)\n? g()(b = 5, a = 1)\n";

/// The function returns a named function of the file: the call through its
/// result is the direct call of that function, by position and by name.
const DIRECT: &str = "fn f(a)\n    return a + 1\nfn g()\n    return f\n? g()(2)\n? g()(a = 2)\n";

/// The function returns one of two named functions: the call through its
/// result stays dynamic, and R13 calls the one it receives.
const DYNAMIC: &str = "fn f(a)\n    return a + 1\nfn h(a)\n    return a * 2\nfn g(c)\n    if c > \
                       0\n        return f\n    return h\n? g(1)(3)\n? g(0)(3)\n";

/// The programs that run, which the module without LLVM refuses as a build
/// without LLVM does.
#[cfg(not(feature = "llvm23-1"))]
const PROGRAMS: [&str; 4] = [KEYWORD, DEFAULT, DIRECT, DYNAMIC];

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

    /// The keyword argument binds the parameter of the lambda by its name:
    /// `5`.
    #[test]
    fn test_a_keyword_argument_binds_at_a_call_through_the_result_of_a_call() {
        let (_, out, err, ok) = run(KEYWORD);
        assert!(ok, "{KEYWORD}\nstderr: {err}");
        assert_eq!(out, "5\n", "{KEYWORD}");
    }

    /// The default of the lambda is evaluated at the call that needs it:
    /// `11`, then `6`.
    #[test]
    fn test_a_default_binds_at_a_call_through_the_result_of_a_call() {
        let (_, out, err, ok) = run(DEFAULT);
        assert!(ok, "{DEFAULT}\nstderr: {err}");
        assert_eq!(out, "11\n6\n", "{DEFAULT}");
    }

    /// The named function is called directly, by position and by name: `3`
    /// twice.
    #[test]
    fn test_a_named_function_returned_is_called_directly() {
        let (_, out, err, ok) = run(DIRECT);
        assert!(ok, "{DIRECT}\nstderr: {err}");
        assert_eq!(out, "3\n3\n", "{DIRECT}");
    }

    /// Two named functions returned keep the call dynamic: R13 calls `f`
    /// then `h`: `4`, then `6`.
    #[test]
    fn test_two_named_functions_returned_keep_the_call_dynamic() {
        let (_, out, err, ok) = run(DYNAMIC);
        assert!(ok, "{DYNAMIC}\nstderr: {err}");
        assert_eq!(out, "4\n6\n", "{DYNAMIC}");
    }

    /// The direct call is refused by the signature of the named function,
    /// which the refusal names, as a call of `f` written directly is.
    #[test]
    fn test_a_direct_call_through_the_result_of_a_call_is_refused_by_its_signature() {
        let source = "fn f(a)\n    return a\nfn g()\n    return f\n? g()(1, 2)\n";
        let (file, out, err, ok) = run(source);
        assert!(!ok, "{source}\n{out}");
        assert!(out.is_empty(), "{source}\n{out}");
        let refusal = outside(
            "the top level of the file",
            "a call of `f` with 2 arguments, which takes 1",
            &file.display().to_string(),
            5,
            3,
        );
        assert!(err.starts_with(&refusal), "{source}\n{err}");
        assert!(err.ends_with(NEXT_STEP), "{source}\n{err}");
    }
}
