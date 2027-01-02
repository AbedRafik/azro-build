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
    /// error. The modules of the features appended beside this one share it.
    pub(super) fn runs(src: &str, expected: &str) {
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

    /// AZ-0170: the null value, `??` and `is null` run natively, as the
    /// recordings of the corpus cases `syntax_null_coalesce` and `null_value`.
    #[test]
    fn test_null_coalesce() {
        runs("let x = null\nlet y = x ?? \"default\"\n? y\n", "default\n");
        runs(
            "let x = null\n? x is null\n? x is not null\n? [null]\n",
            "true\nfalse\n[null]\n",
        );
    }

    /// A `??` on a value read from a dict: with the key in the dict, the
    /// read answers the entry and `??` gives it. A key missing from the
    /// dict is not the null but a run-time error, raised by the read before
    /// `??` is asked: the program stops with its line on the error stream
    /// and prints nothing.
    #[test]
    fn test_a_null_coalesce_on_a_dict_read() {
        runs(
            r#"
            let real_config = {"timeout": 60}
            let real_timeout = real_config["timeout"] ?? 30
            ? real_timeout
        "#,
            "60\n",
        );
        let (_, out, err, ok) = run_src(
            r#"
            let config = {"retries": 3}
            let timeout = config["timeout"] ?? 30
            ? timeout
        "#,
        );
        assert!(!ok, "{err}");
        assert!(out.is_empty(), "{out}");
        assert!(err.contains("key not found: `timeout`"), "{err}");
    }

    /// A `try` whose body binds a local with a `let`: the error of the body
    /// reaches the `catch`, which binds the name of its clause to the text
    /// of the error, and the `finally` runs after the `catch`. That text
    /// prints (`? e`) and is a string box: the interpolation `$"Error: $e"`
    /// and the concatenation `"x" + e` join it as it is and run natively
    /// (AZ-0338). The first two programs are the program of section 9 of the
    /// getting-started page, with `? e` then with its interpolated string.
    #[test]
    fn test_a_try_with_a_let_in_its_body() {
        runs(
            r#"
            try
                let result = 10 / 0
            catch e
                ? e
            finally
                ? "Cleanup always runs"
        "#,
            "arithmetic error: division by zero\nCleanup always runs\n",
        );
        runs(
            r#"
            try
                let result = 10 / 0
            catch e
                ? $"Error: $e"
            finally
                ? "Cleanup always runs"
        "#,
            "Error: arithmetic error: division by zero\nCleanup always runs\n",
        );
        runs(
            r#"
            try
                let result = 10 / 0
            catch e
                ? "x" + e
                ? e + "x"
        "#,
            "xarithmetic error: division by zero\narithmetic error: division by zerox\n",
        );
    }

    /// AZ-0171: the five methods of a string value run natively, as the
    /// recording of the corpus case `syntax_string_methods`; on a binding
    /// typed `str`, with a non-ASCII string counted in scalar values and the
    /// parts read as a list.
    #[test]
    fn test_the_methods_of_a_string() {
        runs(
            "? \"abc\".upper()\n? \"a,b,c\".split(\",\")\n? \"abc\".contains(\"b\")\n? \"abc\".find(\"b\")\n? \"ab\".repeat(3)\n",
            "ABC\n['a', 'b', 'c']\ntrue\n1\nababab\n",
        );
        runs(
            "s = \"héllo\"\n? s.upper()\n? s.find(\"l\")\n? s.contains(\"llo\")\n? s.split(\"l\")[2]\n",
            "HÉLLO\n2\ntrue\no\n",
        );
    }

    /// AZ-0209: `==` and `!=` on two `bool`s run natively, as the language
    /// compares them (the decision (566)(3)).
    #[test]
    fn test_the_equality_of_two_bools() {
        runs(
            "? true == true\n? true != false\n? (1 < 2) == true\n",
            "true\ntrue\ntrue\n",
        );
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

    /// A `match` inside a function (AZ-0169): the first arm whose pattern
    /// equals the subject runs, `else` when none does — the corpus case.
    #[test]
    fn test_match_in_a_function() {
        runs(
            r#"
            fn name(n)
                match n
                    1
                        return "one"
                    2
                        return "two"
                    else
                        return "many"
            ? name(1)
            ? name(2)
            ? name(9)
        "#,
            "one\ntwo\nmany\n",
        );
    }

    /// A guard on an arm of a `match` (AZ-0217): the first arm whose pattern
    /// equals the subject and whose guard is true runs — the corpus case.
    #[test]
    fn test_match_guard() {
        runs(
            r#"
            fn f(a, b)
                match a
                    1 if b > 0
                        return "guarded"
                    1
                        return "plain"
                    else
                        return "other"
            ? f(1, 1)
            ? f(1, -1)
            ? f(2, 5)
        "#,
            "guarded\nplain\nother\n",
        );
    }

    /// Several patterns in an arm of a `match` (AZ-0217): `1 | 2` runs for
    /// either of them — the corpus case.
    #[test]
    fn test_match_or_pattern() {
        runs(
            r#"
            fn f(n)
                match n
                    1 | 2
                        return "one or two"
                    3 | -4
                        return "three or minus four"
                    else
                        return "other"
            ? f(1)
            ? f(2)
            ? f(-4)
            ? f(9)
        "#,
            "one or two\none or two\nthree or minus four\nother\n",
        );
    }

    /// The wildcard of a `match` (AZ-0217): `_` matches anything and is the
    /// last arm — the corpus case.
    #[test]
    fn test_match_wildcard() {
        runs(
            r#"
            fn f(n)
                match n
                    1
                        return "one"
                    _
                        return "anything"
            ? f(1)
            ? f(9)
        "#,
            "one\nanything\n",
        );
    }

    /// The wildcard with a guard (AZ-0217): any subject when the guard is
    /// true, the arms after it otherwise — the corpus case.
    #[test]
    fn test_match_wildcard_guard() {
        runs(
            r#"
            fn f(a, b)
                match a
                    _ if b < 0
                        return "negative b"
                    1
                        return "one"
                    _
                        return "anything"
            ? f(1, -1)
            ? f(2, 1)
            ? f(5, -1)
        "#,
            "negative b\nanything\nnegative b\n",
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
        // The bare right side of a pipeline translates as the call of that
        // name: the corpus case `syntax_pipeline` runs `5 |> double` and
        // `[1, 2, 3] |> list.sum |> double`. The right side `3` of this
        // program is a literal, neither a name nor a call: the rule of the
        // call refuses it.
        let src = r#"
            fn double(x)
                x * 2
            fn add_one(x)
                x + 1
            let result = 5 |> 3 |> add_one
            ? result
        "#;
        let (file, out, err, ok) = run_src(src);
        assert!(!ok, "{src}\n{err}");
        assert!(out.is_empty(), "{src}\n{out}");
        if NATIVE {
            // The diagnostic opens the error stream, at the file of the program.
            assert!(
                err.starts_with(&format!("{}:", file.file_name().unwrap().to_string_lossy()))
                    && err.contains(": error: a call whose callee is not a name\n"),
                "{src}\n{err}"
            );
        } else {
            assert!(err.starts_with(&common::llvm()), "{src}\n{err}");
        }
        assert!(err.ends_with(NEXT_STEP), "{src}\n{err}");
        assert_eq!(err.matches('→').count(), 1, "{src}\n{err}");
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
            "an instance of `Point` holds the attributes its methods assign through `self`: `x` \
             is not one",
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
        // A method a string does not have builds and raises the error 19 at
        // run time (AZ-0353); `upper` runs natively.
        let (_file, out, err, ok) = run_src("? \"abc\".lower()\n");
        assert!(!ok, "{err}");
        assert!(out.is_empty(), "{out}");
        let expected = if NATIVE {
            "error: attribute `lower` not found on `str`".to_owned()
        } else {
            common::llvm()
        };
        assert!(err.contains(&expected), "{err}");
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
            err.contains(&format!(
                "{}:{line}:{column}",
                file.file_name().unwrap().to_string_lossy()
            )),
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

    /// AZ-0213: an interpolation without parts is a `str` literal, and the
    /// truthiness of a `str` is in the native subset: a non-empty one is
    /// true (an empty one is false).
    #[test]
    fn test_a_condition_that_is_an_interpolated_string_runs() {
        let (_, out, err, ok) =
            run_src("if $\"a $\"\n    ? 1\nelse\n    ? 2\nif $\"\"\n    ? 3\nelse\n    ? 4\n");
        assert!(ok, "{err}");
        assert_eq!(out, "1\n4\n");
    }

    #[test]
    fn test_a_for_over_an_interpolated_string_is_refused() {
        refused_with("for c in $\"a $\"\n    ? c\n", "`for` loop", 1, 1);
    }
}

/// AZ-0161: programs with an interpolated string that the native entry
/// refused for it now run: their output is the one the retired interpreter
/// printed.
#[cfg(feature = "llvm23-1")]
mod interpolated_strings_run {
    use super::*;

    /// The program runs natively: its output, exit 0, no error.
    fn runs(src: &str, expected: &str) {
        let (_, out, err, ok) = run_src(src);
        assert!(ok, "{src}\n{err}");
        assert_eq!(out, expected, "{src}");
    }

    /// AZ-0164: the index and the slice of an interpolated string are the
    /// services of a string, `str.get` and `str.slice`.
    #[test]
    fn test_an_index_of_an_interpolated_string_runs() {
        runs("?$\"a $\"[0]\n", "a\n");
    }

    #[test]
    fn test_a_slice_of_an_interpolated_string_runs() {
        runs("? $\"a $\"[0:1]\n", "a\n");
    }

    #[test]
    fn test_a_list_destructuring_then_an_interpolated_string() {
        runs(
            r#"
            let [a, b, c] = [10, 20, 30]
            ? $"$a $b $c"
        "#,
            "10 20 30\n",
        );
    }

    #[test]
    fn test_a_dict_destructuring_then_an_interpolated_string() {
        runs(
            r#"
            let {name, age} = {"name": "Alice", "age": 30}
            ? $"$name is $age"
        "#,
            "Alice is 30\n",
        );
    }

    #[test]
    fn test_an_interpolated_string_with_a_name_and_an_int() {
        runs(
            r#"
            let name = "world"
            let x = 42
            ? $"Hello, $name! x = $x"
        "#,
            "Hello, world! x = 42\n",
        );
    }

    #[test]
    fn test_an_interpolated_string_with_expressions() {
        runs(
            r#"
            let nums = [1, 2, 3]
            ? $"sum: ${1 + 2 + 3}, len: ${len(nums)}"
        "#,
            "sum: 6, len: 3\n",
        );
    }

    /// The parameters of a function go between parentheses (card AZ-0049);
    /// an interpolated string in its body runs with an `int` argument.
    #[test]
    fn test_an_interpolated_string_in_a_function_body() {
        runs(
            r#"
            fn greet(n)
                $"n = $n"
            ? greet(7)
        "#,
            "n = 7\n",
        );
    }

    /// The `unless` loop translates, the `until` loop spells its counter,
    /// and `repeat` runs its body twice.
    #[test]
    fn test_an_interpolated_string_in_an_until_loop() {
        runs(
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
            "small\ni=0\ni=1\ni=2\nrep\nrep\n",
        );
    }
}

/// The conversions of the built-ins (AZ-0165): the refusals by name.
mod the_conversions {
    use super::*;

    /// `int` with two arguments: the conversion takes one.
    #[test]
    fn test_int_with_two_arguments() {
        refused(
            "? int(1, 2)\n",
            "the top level of the file",
            "a call of `int` with 2 arguments, where the conversion takes one",
            1,
            3,
        );
    }

    /// `int` of the null value: the conversion of the null is refused by name.
    #[test]
    fn test_int_of_null() {
        refused(
            "? int(null)\n",
            "the top level of the file",
            "the conversion by `int` of the null value",
            1,
            3,
        );
    }

    /// `type` with two arguments: it takes one.
    #[test]
    fn test_type_with_two_arguments() {
        refused(
            "? type(1, 2)\n",
            "the top level of the file",
            "a call of `type` with 2 arguments, where it takes one",
            1,
            3,
        );
    }
}

/// AZ-0213: the truthiness of a `str` is in the native subset: an empty
/// string is false and a non-empty one is true (the decision (571)).
#[cfg(feature = "llvm23-1")]
mod the_str_condition {
    use super::in_the_subset::runs;

    /// `not ""` prints `true`, the recording of the corpus case
    /// `syntax_logical_operator_values`; `and` and `or` on a `str` return one
    /// of their operands; an `if` on a `str` and a `str` parameter of a
    /// function take its truthiness.
    #[test]
    fn test_str_condition() {
        runs("? not \"\"\n? not \"a\"\n", "true\nfalse\n");
        runs(
            "? \"\" or \"x\"\n? \"a\" and \"b\"\n? \"\" and 1\n",
            "x\nb\n\n",
        );
        runs("s = \"\"\nif s\n    ? 1\nelse\n    ? 2\n", "2\n");
        runs(
            "fn f(s: str)\n    return not s\n? f(\"\")\n? f(\"ab\")\n",
            "true\nfalse\n",
        );
    }
}
