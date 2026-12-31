//! The syntax features of the language through `azroc run` (slice R5: the
//! interpreter is retired). With the feature `llvm23-1` a program of the
//! subset the native entry translates runs natively; a program outside the
//! subset is refused with the construct and its position, and nothing runs.
//! Without the feature nothing runs: `LLVM_NOT_COMPILED_IN`.

mod common;

use common::{NEXT_STEP, outside};
use std::path::PathBuf;

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

/// Dedent a multi-line string: find the minimum indentation of non-empty
/// lines and remove it from all lines. This lets test source strings be
/// written with natural indentation inside `run_src(r#"
///     code here
/// "#)`.
fn dedent(src: &str) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let min_indent = lines
        .iter()
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.len() - line.trim_start().len())
        .min()
        .unwrap_or(0);
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        if line.len() >= min_indent {
            out.push_str(&line[min_indent..]);
        } else {
            out.push_str(line);
        }
    }
    out.trim().to_string()
}

/// Writes `src` dedented to a temporary `.az` file and runs it with
/// `azroc run`: the file, its output, its error and whether it succeeded.
fn run_src(src: &str) -> (PathBuf, String, String, bool) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let id = COUNTER.fetch_add(1, Ordering::SeqCst);
    let tmp = std::env::temp_dir().join(format!("azro_test_{}_{}.az", std::process::id(), id));
    std::fs::write(&tmp, dedent(src)).unwrap();

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&tmp)
        .output()
        .expect("failed to spawn azroc");

    let _ = std::fs::remove_file(&tmp);

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    (tmp, stdout, stderr, output.status.success())
}

/// The program is outside the subset: `azroc run` exits 1, nothing runs, and
/// the refusal names `construct` in `function` at its position (with the
/// feature) or the build (without).
fn refused(src: &str, function: &str, construct: &str, line: u32, column: u32) {
    let (file, out, err, ok) = run_src(src);
    assert!(!ok, "{src}\n{err}");
    assert!(out.is_empty(), "{src}\n{out}");
    let name = file.display().to_string();
    let expected = if NATIVE {
        outside(function, construct, &name, line, column)
    } else {
        common::llvm()
    };
    assert!(err.starts_with(&expected), "{src}\n{err}");
    assert!(err.ends_with(NEXT_STEP), "{src}\n{err}");
    assert_eq!(err.matches('→').count(), 1, "{src}\n{err}");
}

#[cfg(feature = "llvm23-1")]
mod in_the_subset {
    use super::*;

    /// The program of the subset runs natively: its output, exit 0, no
    /// error.
    fn runs(src: &str, expected: &str) {
        let (_, out, err, ok) = run_src(src);
        assert!(ok, "stderr: {err}");
        assert_eq!(out, expected);
    }

    /// A class of the top level (AZ-0158): its constructor, a read of a
    /// field, a method call, a store made outside the class and the call that
    /// sees it.
    #[test]
    fn test_class() {
        runs(
            r#"
            class Point
                fn __init__(self, x, y)
                    self.x = x
                    self.y = y
                fn sum(self)
                    return self.x + self.y
            let p = Point(1, 2)
            ? p.x
            ? p.sum()
            p.x = 10
            ? p.sum()
        "#,
            "1\n3\n12\n",
        );
    }

    #[test]
    fn test_print_shorthand() {
        runs("? \"hello\"", "hello\n");
    }

    #[test]
    fn test_implicit_return() {
        runs(
            r#"
            fn square(n)
                n * n
            ? square(5)
        "#,
            "25\n",
        );
    }

    #[test]
    fn test_optional_colons() {
        runs(
            r#"
            if true
                ? "no colon needed"
        "#,
            "no colon needed\n",
        );
    }
}

mod outside_the_subset {
    use super::*;

    #[test]
    fn test_pipeline_operator() {
        // A bare right side of the pipeline stays outside the subset; the
        // form `x |> f(args)` is translated (AZ-0121).
        let src = r#"
            fn double(x)
                x * 2
            fn add_one(x)
                x + 1
            let result = 5 |> double |> add_one
            ? result
        "#;
        let (_file, out, err, ok) = run_src(src);
        assert!(!ok, "{src}\n{err}");
        assert!(out.is_empty(), "{src}\n{out}");
        if NATIVE {
            assert!(
                err.starts_with("error: a pipeline whose right side is not a call"),
                "{src}\n{err}"
            );
        } else {
            assert!(err.starts_with(&common::llvm()), "{src}\n{err}");
        }
        assert!(err.ends_with(NEXT_STEP), "{src}\n{err}");
        assert_eq!(err.matches('→').count(), 1, "{src}\n{err}");
    }

    #[test]
    fn test_null_coalesce() {
        refused(
            r#"
            let x = null
            let y = x ?? "default"
            ? y
        "#,
            "the top level of the file",
            "the value `none`",
            1,
            9,
        );
    }

    #[test]
    fn test_list_destructuring_then_an_interpolated_string_is_refused() {
        refused(
            r#"
            let [a, b, c] = [10, 20, 30]
            ? $"$a $b $c"
        "#,
            "the top level of the file",
            "an interpolated string",
            2,
            3,
        );
    }

    #[test]
    fn test_dict_destructuring_then_an_interpolated_string_is_refused() {
        refused(
            r#"
            let {name, age} = {"name": "Alice", "age": 30}
            ? $"$name is $age"
        "#,
            "the top level of the file",
            "an interpolated string",
            2,
            3,
        );
    }

    #[test]
    fn test_string_interpolation() {
        refused(
            r#"
            let name = "world"
            let x = 42
            ? $"Hello, $name! x = $x"
        "#,
            "the top level of the file",
            "an interpolated string",
            3,
            3,
        );
    }

    #[test]
    fn test_expr_interpolation() {
        refused(
            r#"
            let nums = [1, 2, 3]
            ? $"sum: ${1 + 2 + 3}, len: ${len(nums)}"
        "#,
            "the top level of the file",
            // The list and its `len` are admitted since AZ-0099 (slice 4b):
            // the interpolated string is the first refusal (run 52617625646).
            "an interpolated string",
            2,
            3,
        );
    }

    /// The parameters of a function go between parentheses, also when there is
    /// none (card AZ-0049): the spellings `fn greet name` and `fn greet` left the
    /// language; their rejection is frozen by `removed_spellings.rs`. The
    /// function body holds an interpolated string: the refusal names it, in
    /// the function, at its position.
    #[test]
    fn test_parameters_between_parentheses() {
        refused(
            r#"
            fn greet(name)
                $"Hello, $name!"
            ? greet("World")
        "#,
            "the function `greet`",
            "an interpolated string",
            2,
            5,
        );
    }

    #[test]
    fn test_match_statement() {
        refused(
            r#"
            let status = 200
            match status
                200
                    ? "OK"
                404
                    ? "Not Found"
                else
                    ? "Unknown"
        "#,
            "the top level of the file",
            "a `match` statement",
            2,
            1,
        );
    }

    /// The interpolated string of the `until` loop is the first construct the
    /// native entry refuses (the `unless` before it translates).
    #[test]
    fn test_unless_until_repeat() {
        refused(
            r#"
            let x = 5
            unless x > 100
                ? "small"

            let i = 0
            until i >= 3
                ? $"i=$i"
                i += 1

            repeat 2
                ? "rep"
        "#,
            "the top level of the file",
            "an interpolated string",
            7,
            7,
        );
    }
}

/// The constructs of a class outside the slice (AZ-0158): a class declared
/// at the top level of the file translates; every refusal of the design is
/// named where it stands, through the command as through the translation.
mod the_class {
    use super::*;

    #[test]
    fn test_base_class_outside_the_file() {
        refused(
            "class Dog(Animal)\n    pass\n",
            "the top level of the file",
            "a base class `Animal`, which is not a class of the file",
            1,
            1,
        );
    }

    #[test]
    fn test_base_class_declared_later() {
        refused(
            "class Dog(Animal)\n    pass\nclass Animal\n    pass\n",
            "the top level of the file",
            "a base class `Animal`, which is not a class of the file",
            1,
            1,
        );
    }

    #[test]
    fn test_class_attribute() {
        refused(
            "class Point\n    x = 1\n",
            "the top level of the file",
            "a statement of the body of a class other than a method definition or `pass`: a class \
             attribute waits for a later slice",
            2,
            5,
        );
    }

    #[test]
    fn test_static_method() {
        refused(
            "class Point\n    fn make(x)\n        return x\n",
            "the top level of the file",
            "the method `make` of the class `Point`, whose first parameter is not `self`: a static \
             method waits for a later slice",
            2,
            5,
        );
    }

    #[test]
    fn test_class_inside_a_block_of_the_top_level() {
        refused(
            "let c = 1\nif c != 0:\n    class Point:\n        pass\n",
            "the top level of the file",
            "a class definition inside a block of the top level: a class is declared at the top \
             level of the file alone",
            3,
            5,
        );
    }

    #[test]
    fn test_class_inside_a_function() {
        refused(
            "fn f()\n    class Point:\n        pass\n",
            "the function `f`",
            "a class definition inside a function",
            2,
            5,
        );
    }

    #[test]
    fn test_store_outside_the_shape() {
        refused(
            "class Point\n    fn __init__(self)\n        pass\nlet p = Point()\np.x = 1\n",
            "the top level of the file",
            "a store of an attribute into a value whose class is not known: an instance holds the \
             attributes its methods assign through `self`",
            5,
            1,
        );
    }

    #[test]
    fn test_attribute_of_a_value_of_another_kind() {
        refused(
            "let x = 1\n? x.y\n",
            "the top level of the file",
            "a field access",
            2,
            3,
        );
        refused(
            "? \"abc\".upper()\n",
            "the top level of the file",
            "a call whose callee is not a name",
            1,
            3,
        );
    }

    #[test]
    fn test_keyword_argument_of_a_constructor() {
        refused(
            "class Point\n    pass\nlet p = Point(x = 1)\n",
            "the top level of the file",
            "a call with keyword arguments",
            3,
            9,
        );
    }
}

/// AZ-0161: the interpolated string through `azroc run`: a program of the
/// subset prints its strings, and each refusal by name names the construct
/// and its position, with nothing on the standard output.
#[cfg(feature = "llvm23-1")]
mod interpolation {
    use super::*;

    #[test]
    fn test_an_interpolated_string_runs_natively() {
        let (_, out, err, ok) = run_src(
            r#"
            name = "world"
            ? $"Hello, $name!"
            ? $"1 + 2 = ${1 + 2}"
            ? $"cost: $5"
            "#,
        );
        assert!(ok, "{err}");
        assert_eq!(out, "Hello, world!\n1 + 2 = 3\ncost: $5\n");
    }

    /// The program is refused: nothing runs, and the error names the
    /// construct at its position.
    fn refused_with(src: &str, construct: &str, line: u32, column: u32) {
        let (file, out, err, ok) = run_src(src);
        assert!(!ok, "{src}\n{err}");
        assert!(out.is_empty(), "{src}\n{out}");
        assert!(err.contains(construct), "{src}\n{err}");
        assert!(
            err.contains(&format!("{}:{line}:{column}", file.display())),
            "{src}\n{err}"
        );
        assert!(err.ends_with(NEXT_STEP), "{src}\n{err}");
    }

    #[test]
    fn test_an_interpolated_string_inside_mem_explicit_is_refused() {
        refused_with(
            "fn f() mem explicit\n    ? $\"a $\"\nf()\n",
            "an interpolated string",
            2,
            7,
        );
    }

    #[test]
    fn test_a_part_the_parser_refuses_is_refused_by_name() {
        refused_with(
            "? $\"${1 +}\"\n",
            "an interpolation expression the parser refuses: '1 +'",
            1,
            3,
        );
    }

    #[test]
    fn test_a_condition_that_is_an_interpolated_string_is_refused() {
        refused_with("if $\"a $\"\n    ? 1\n", "a condition", 1, 4);
    }

    #[test]
    fn test_an_index_of_an_interpolated_string_is_refused() {
        refused_with("?$\"a $\"[0]\n", "an index", 1, 2);
    }

    #[test]
    fn test_a_slice_of_an_interpolated_string_is_refused() {
        refused_with("? $\"a $\"[0:1]\n", "a slice", 1, 3);
    }

    #[test]
    fn test_a_for_over_an_interpolated_string_is_refused() {
        refused_with("for c in $\"a $\"\n    ? c\n", "`for` loop", 1, 1);
    }
}
