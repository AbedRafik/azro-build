//! The default value of a parameter and the keyword argument at a call
//! through `azroc run` (AZ-0167; the decision (527)). With the feature
//! `llvm23-1` a program of the subset runs natively and prints what the
//! retired interpreter printed, and a refusal, of the parser or of the
//! translation, names the construct and its position, with nothing on the
//! output stream. Without the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

// With the feature `llvm23-1` this binary never reads the refusal of the
// build (`common::llvm`), which the clippy of the native commands would
// refuse as dead code; without the feature the attribute is inert.
#[cfg_attr(feature = "llvm23-1", allow(dead_code))]
mod common;

use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use common::NEXT_STEP;

/// `azroc run` of `source`: the file, its output, its error and whether it
/// succeeded. The file is a new one at each call: the tests of this binary
/// run in parallel, and one source must not overwrite another before its
/// command is spawned.
fn run(source: &str) -> (PathBuf, String, String, bool) {
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let file = std::env::temp_dir().join(format!(
        "azro_default_arguments_{}_{}.az",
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

/// The programs every module below runs: `fn f(a, b = 2)` called as `f(1)`
/// and as `f(b = 3, a = 1)`, and a lambda with a default.
const PRINCIPAL: &str = "fn f(a, b = 2)\n    return a + b\n? f(1)\n? f(b = 3, a = 1)\n";
const LAMBDA: &str = "let f = (a, b = 10) => a + b\n? f(1)\n? f(1, 2)\n? f(b = 5, a = 1)\n";

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;
    use common::outside;

    /// Without LLVM nothing runs, whatever the program holds: the refusal of
    /// the build (whatever the arguments of `outside` are here), a failure,
    /// nothing on the output stream.
    #[test]
    fn nothing_runs_without_llvm_support() {
        for source in [
            PRINCIPAL,
            LAMBDA,
            "fn f(a, b)\n    return a\n? f(1, c = 2)\n",
        ] {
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
    use common::outside;

    /// The program runs natively: its output, a success, no error.
    fn runs(source: &str, expected: &str) {
        let (_, out, err, ok) = run(source);
        assert!(ok, "{source}\nstderr: {err}");
        assert_eq!(out, expected, "{source}");
    }

    /// The translation refuses the program: nothing runs, and the refusal
    /// names the construct in `function` at its position.
    fn refused(source: &str, function: &str, construct: &str, line: u32, column: u32) {
        let (file, out, err, ok) = run(source);
        assert!(!ok, "{source}\n{err}");
        assert!(out.is_empty(), "{source}\n{out}");
        let expected = outside(
            function,
            construct,
            &file.display().to_string(),
            line,
            column,
        );
        assert!(err.starts_with(&expected), "{source}\n{err}");
        assert!(err.ends_with(NEXT_STEP), "{source}\n{err}");
    }

    /// The parser refuses the program, before any translation: the refusal
    /// names the construct at its position.
    fn refused_by_the_parser(source: &str, construct: &str, line: u32, column: u32) {
        let (file, out, err, ok) = run(source);
        assert!(!ok, "{source}\n{err}");
        assert!(out.is_empty(), "{source}\n{out}");
        assert!(err.contains(construct), "{source}\n{err}");
        assert!(
            err.contains(&format!("{}:{line}:{column}", file.display())),
            "{source}\n{err}"
        );
        let next_step = format!(
            "  → correct the file under the caret, then rerun `azroc run {}`\n",
            file.display()
        );
        assert!(err.ends_with(&next_step), "{source}\n{err}");
    }

    /// `f(1)` gives `b` its default, `f(b = 3, a = 1)` binds each parameter
    /// by its name: what the interpreter printed.
    #[test]
    fn test_a_missing_argument_takes_its_default_and_a_keyword_argument_its_name() {
        runs(PRINCIPAL, "3\n4\n");
    }

    #[test]
    fn test_a_lambda_with_a_default() {
        runs(LAMBDA, "11\n3\n6\n");
    }

    /// The interpreter evaluated each argument expression in the caller,
    /// the positional ones in order then the keyword ones in source order,
    /// then each default the call needs, in the order of the parameters.
    #[test]
    fn test_the_order_of_evaluation() {
        runs(
            "fn side(x)\n    ? x\n    return x\nfn f(a, b = side(2), c = side(3))\n    \
             return a + b + c\n? f(side(1))\n? f(side(1), c = side(9))\n",
            "1\n2\n3\n6\n1\n9\n2\n12\n",
        );
    }

    /// A default that builds a list gives a new list at each call that needs
    /// it, as the interpreter evaluated the expression at each call.
    #[test]
    fn test_a_new_list_at_each_call() {
        runs(
            "fn f(a, xs: list = [a])\n    xs.append(a)\n    return len(xs)\n? f(1)\n? f(1)\n",
            "2\n2\n",
        );
    }

    /// A default of an earlier parameter, a lambda with a default held by a
    /// module-level binding and called from a function (the names of the
    /// binding and of the function are distinct).
    #[test]
    fn test_a_default_reads_the_parameter_before_it_and_a_binding_holds_a_lambda() {
        runs(
            "fn f(a, b = a + 1, c = b * 2)\n    return c\n? f(1)\n? f(1, 5)\n\
             add = (a, b = 10) => a + b\nfn g()\n    return add(1)\n? g()\n",
            "4\n10\n11\n",
        );
    }

    /// A constructor and a method bind their arguments by their signature.
    #[test]
    fn test_a_constructor_and_a_method() {
        runs(
            "class Point\n    fn __init__(self, x, y = 1)\n        self.x = x\n        \
             self.y = y\nlet p = Point(1)\n? p.x + p.y\n? Point(y = 5, x = 2).y\n\
             class K\n    fn m(self, a, b = 2)\n        return a + b\nlet k = K()\n\
             ? k.m(1)\n? k.m(b = 3, a = 1)\n? K.m(k, 5)\n",
            "2\n5\n3\n4\n7\n",
        );
    }

    #[test]
    fn test_an_unknown_keyword_argument_is_refused_by_name() {
        refused(
            "fn f(a, b)\n    return a\n? f(1, c = 2)\n",
            "the top level of the file",
            "a call of `f` whose keyword argument `c` names no parameter: f() got an \
             unexpected keyword argument 'c'",
            3,
            12,
        );
    }

    #[test]
    fn test_a_parameter_given_twice_is_refused_by_name() {
        refused(
            "fn f(a, b)\n    return a\n? f(1, a = 2)\n",
            "the top level of the file",
            "a call of `f` that gives `a` twice, by position and by name: f() got multiple \
             values for argument 'a'",
            3,
            12,
        );
    }

    #[test]
    fn test_a_wrong_number_of_arguments_is_refused_by_name() {
        refused(
            "fn f(a, b)\n    return a\n? f(1, 2, 3)\n",
            "the top level of the file",
            "a call of `f` with 3 arguments, which takes 2",
            3,
            3,
        );
        refused(
            "fn f(a, b, c)\n    return a\nfn g()\n    return f(1, c = 3)\n? g()\n",
            "the function `g`",
            "a call of `f` with 2 arguments, which takes 3",
            4,
            12,
        );
    }

    /// A parameter without annotation is an integer (D0025): a `str` given
    /// to it, as an argument or as a default, is refused by name at the call.
    #[test]
    fn test_a_str_for_an_unannotated_parameter_is_refused_by_name() {
        refused(
            "fn f(a, b = \"x\")\n    return a + b\n? f(1)\n",
            "the top level of the file",
            "the default value of the parameter `b` of `f`, a str for a parameter of type int: \
             expected int, got str",
            3,
            3,
        );
        refused(
            "fn greet(name)\n    return name\n? greet(\"Ann\")\n",
            "the top level of the file",
            "argument 1 of `greet`, a str for a parameter of type int: expected int, got str",
            3,
            9,
        );
    }

    /// The rules the parser keeps: a positional argument after a keyword
    /// one, a keyword given twice, and a parameter without a default after
    /// one with a default.
    #[test]
    fn test_the_parser_refuses_what_the_interpreter_never_saw() {
        refused_by_the_parser(
            "fn f(a, b)\n    return a\n? f(1, a = 2, 3)\n",
            "positional arguments cannot follow keyword arguments",
            3,
            15,
        );
        refused_by_the_parser(
            "? f(a = 1, a = 2)\n",
            "keyword 'a' is supplied more than once",
            1,
            16,
        );
        refused_by_the_parser(
            "fn f(a = 1, b)\n    return a\n",
            "required parameter 'b' cannot follow a parameter with a default",
            1,
            15,
        );
    }

    /// A lambda called where it is written with a keyword argument that
    /// names no parameter: refused by name, where the value was dropped
    /// silently before.
    #[test]
    fn test_a_lambda_called_where_it_is_written_is_checked() {
        refused(
            "? (() => 42)(x = 1)\n",
            "the top level of the file",
            "a call of the lambda whose keyword argument `x` names no parameter: <lambda>() \
             got an unexpected keyword argument 'x'",
            1,
            18,
        );
    }
}
