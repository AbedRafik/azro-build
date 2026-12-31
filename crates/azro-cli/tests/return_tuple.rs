//! `return a, b` through `azroc` (AZ-0174, the decision (519)): a comma
//! without its value is refused by the parser, by name at the comma, before
//! anything runs. A tuple returned where the result is annotated `list` or
//! `dict` is refused by name at its first value and nothing runs: by the
//! translation with the feature `llvm23-1`, by the build without it. With the
//! feature the tuple of `return 1, 2` prints as the retired interpreter
//! printed it, and the caller destructures it.

mod common;

use common::{NEXT_STEP, outside};
use std::path::PathBuf;
use std::process::Command;

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

/// Writes `source` to `name.az` under a temporary folder and runs it with
/// `azroc run`: the file, its output, its error and whether it succeeded.
fn run(name: &str, source: &str) -> (PathBuf, String, String, bool) {
    let dir =
        std::env::temp_dir().join(format!("azroc-return-tuple-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the temporary folder is created");
    let file = dir.join(format!("{name}.az"));
    std::fs::write(&file, source).expect("the program is written");
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&file)
        .output()
        .expect("failed to spawn azroc");
    let _ = std::fs::remove_dir_all(&dir);
    (
        file,
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        output.status.success(),
    )
}

const NO_VALUE_BEFORE: &str = concat!(
    "expected a value before the comma after `return` (`return a, b` returns `(a, b)`), ",
    "got Comma"
);
const NO_VALUE_BETWEEN: &str = concat!(
    "expected a value between two commas after `return` (`return a, b` returns `(a, b)`), ",
    "got Comma"
);

/// The program is refused by the parser: nothing runs, and the error is the
/// diagnostic at its position, the line of the source under it with a caret
/// at `column`, and the next step. The parser comes first: the error is the
/// same with the feature and without it.
fn refused_by_parser(name: &str, source: &str, line: usize, column: usize, message: &str) {
    let (file, out, err, ok) = run(name, source);
    assert!(!ok, "{err}");
    assert!(out.is_empty(), "{out}");
    let at = file.display();
    let source_line = source.lines().nth(line - 1).expect("the line of the error");
    assert_eq!(
        err,
        format!(
            "error: parse error: {line}:{column}: {message}\n  \
             in {at}:{line}:{column}\n  \
             {source_line}\n{}^\n  \
             → correct the file under the caret, then rerun `azroc run {at}`\n",
            " ".repeat(2 + column - 1)
        ),
        "{source:?}"
    );
}

/// The program is refused by the translation and nothing runs: `construct`
/// in `function` at its position (with the feature), or the refusal of the
/// build (without it).
fn refused(name: &str, source: &str, function: &str, construct: &str, line: u32, column: u32) {
    let (file, out, err, ok) = run(name, source);
    assert!(!ok, "{source}\n{err}");
    assert!(out.is_empty(), "{source}\n{out}");
    let at = file.display().to_string();
    let expected = if NATIVE {
        outside(function, construct, &at, line, column)
    } else {
        common::llvm()
    };
    assert!(err.starts_with(&expected), "{source}\n{err}");
    assert!(err.ends_with(NEXT_STEP), "{source}\n{err}");
    assert_eq!(err.matches('→').count(), 1, "{source}\n{err}");
}

/// A comma without its value is refused by name at the comma: before anything
/// runs, with the line under a caret at the comma.
#[test]
fn a_comma_without_its_value_is_refused_by_name_at_the_comma() {
    refused_by_parser(
        "comma",
        "fn f()\n    return , 1\nf()\n",
        2,
        12,
        NO_VALUE_BEFORE,
    );
    // The other comma without a value: the one written right after another,
    // in a block.
    refused_by_parser(
        "commas",
        "fn f(a, b)\n    if a\n        return a,, b\n    return 0\nf(1, 2)\n",
        3,
        18,
        NO_VALUE_BETWEEN,
    );
}

/// A tuple returned where the result is annotated `list` or `dict` is
/// refused by name, in its function, at its first value: nothing runs.
#[test]
fn a_tuple_for_an_annotated_result_is_refused_by_name() {
    for (annotation, kind) in [("list", "list"), ("dict", "dict")] {
        refused(
            annotation,
            &format!("fn two() -> {annotation}:\n    return 1, 2\n? two()\n"),
            "the function `two`",
            &format!(
                "a tuple returned in a function whose result is annotated `{kind}`: \
                 `return a, b` returns a tuple, which is no {kind}"
            ),
            2,
            12,
        );
    }
}

#[cfg(feature = "llvm23-1")]
mod native {
    use super::*;

    /// The program runs natively: its output, exit 0, no error.
    fn runs(name: &str, source: &str, expected: &str) {
        let (_, out, err, ok) = run(name, source);
        assert!(ok, "{source}\n{err}");
        assert_eq!(out, expected, "{source}");
    }

    /// `return a, b` returns the tuple the parentheses build: the one the
    /// retired interpreter printed, with the forms the parentheses admit.
    #[test]
    fn test_a_return_with_commas_prints_the_tuple() {
        runs(
            "tuple",
            "fn f()\n    return 1, 2\nx = f()\n? x\n",
            "(1, 2)\n",
        );
        // One value and a trailing comma, a nested tuple.
        runs("one", "fn f(a)\n    return a,\n? f(1)\n", "(1,)\n");
        runs(
            "nested",
            "fn f(a, b)\n    return (a, b), a + b\n? f(1, 2)\n",
            "((1, 2), 3)\n",
        );
    }

    /// The caller destructures the tuple as a list (`let [a, b]` is the form
    /// the language admits; `let a, b` is refused by the parser).
    #[test]
    fn test_the_caller_destructures_the_tuple() {
        runs(
            "destructured",
            "fn f()\n    return 1, 2\nlet [a, b] = f()\n? a + b\n",
            "3\n",
        );
    }
}
