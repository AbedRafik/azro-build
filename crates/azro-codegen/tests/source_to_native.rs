//! The native entry on Azro source text (slice R1, `llvm23-1`): each
//! accepted case of the corpus (L0, and the float cases of L1 since slice
//! R1d) is compiled from its source text, linked with the runtime static
//! library and run, under the limit every native program has; its stdout,
//! its exit status and the whole of its stderr are compared with the `.out`
//! and the `.status` the corpus records, exactly: a failing program prints
//! `error: ` and the text of the golden line of its error, and nothing else
//! (the line of the retired interpreter; the decision (266) of the Director).
//! A refused case is refused by the translation, with the construct and its
//! position, and nothing is compiled.

#![cfg(feature = "llvm23-1")]
mod common;

use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use common::source::{self, ACCEPTED};
use common::{PROGRAM_LIMIT_SECONDS, run_program, run_program_with_env};

/// Compiles `case` from its source text, links it and runs it.
fn native(case: &str) -> std::process::Output {
    let options = source::options(case);
    let program = options.out_dir.join("program");
    let compiled = compile_source(&source::source_of(case), case, &options)
        .unwrap_or_else(|error| panic!("{case}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{case}: the link failed: {error:?}"));
    run_program(&program, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{case}: the program does not run: {error}"))
}

/// Compiles `source` (the text of a program with no corpus case, named
/// `tag`), links it and runs it.
fn native_source(source: &str, tag: &str) -> std::process::Output {
    let options = source::options(tag);
    let program = options.out_dir.join("program");
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    run_program(&program, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"))
}

/// Slice R1d: `a ** n` on an int that is not a constant (a parameter) is
/// the wrapping power by squaring, run natively: `2 ** 10`, `2 ** 0`,
/// `-(2 ** 3)`, the overflow of `2 ** 63` and of `2 ** 64`, `2 ** -1` as a
/// float, and `(-2) ** 3`.
#[test]
fn the_power_of_an_int_by_a_constant_exponent_runs_natively() {
    let output = native_source(
        "fn powers(a)\n    ? a ** 10\n    ? a ** 0\n    ? -a ** 3\n    ? a ** 63\n    ? a ** 64\n    ? a ** -1\n    ? (-a) ** 3\npowers(2)\n",
        "power_loop",
    );
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        stdout,
        "1024\n1\n-8\n-9223372036854775808\n0\n0.5\n-8\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// Slice R1d: the conversion `float(x)`, the unary minus and the augmented
/// assignments on a float run natively: `float(3)`, `float("1.5")`,
/// `float("inf")`, then `x += 1`, `x *= 2`, `x = -(x // 3)`, `x = x ** 2`
/// and `x -= 0.5`.
#[test]
fn the_conversion_and_the_augmented_assignments_on_a_float_run_natively() {
    let output = native_source(
        "? float(3)\n? float(\"1.5\")\n? float(\"inf\")\nx = 10 / 4\nx += 1\n? x\nx *= 2\n? x\nx = -(x // 3)\n? x\nx = x ** 2\n? x\nx -= 0.5\n? x\n",
        "float_conversion",
    );
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        stdout,
        "3.0\n1.5\ninf\n3.5\n7.0\n-2.0\n4.0\n3.5\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// Slice R1e: the comparisons of two `str` values run natively: two
/// bindings, a literal against a binding, a prefix, the empty string, a value
/// a branch chooses (a block parameter, its box), a returned value (its
/// box) and two calls with a literal and a binding: `==`, `!=`, `<`, `<=`,
/// `>` and `>=` follow the lexicographic order of the bytes.
#[test]
fn the_comparisons_of_two_str_values_run_natively() {
    let output = native_source(
        "a = \"abc\"\nb = \"abd\"\nc = \"ab\"\ne = \"\"\nd = \"ab\" if 1 == 1 else \"x\"\n\
         ? a == \"abc\"\n? a == b\n? a != b\n? a < b\n? a <= \"abc\"\n? b > a\n? a >= b\n\
         ? c < a\n? a > c\n? d == \"ab\"\n? e == \"\"\n? e < a\n\
         ? a != \"abc\"\n? c <= \"ab\"\n",
        "str_comparisons",
    );
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        stdout,
        "true\nfalse\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// Slice R1e: a returned `str` (a box that crosses a function boundary) and
/// a binding compare with a literal and with each other, inside a function
/// and at the top level.
#[test]
fn a_returned_str_compares_natively() {
    let output = native_source(
        "fn pick(n)\n    if n\n        return \"zed\"\n    return \"abc\"\n? pick(0) == \"abc\"\n\
         ? pick(1) > \"abc\"\n? pick(0) < pick(1)\n? pick(0) != pick(1)\n",
        "str_returned",
    );
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        stdout,
        "true\ntrue\ntrue\ntrue\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

fn stderr_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stderr).replace('\r', "")
}

fn stdout_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

/// AZ-0099, TYPES-19: the two texts of R37, those of the retired interpreter
/// for a subscript on a value of a kind the language does not index
/// (`do_index`, `interp:2955`; the store, `interp:1604`, at `41a2eb2`).
#[test]
fn a_subscript_on_a_scalar_value_of_a_dict_stops_with_the_interpreter_texts() {
    let read = native_source("d = {\"a\": 1}\n? d[\"a\"][0]\n", "not_indexable_read");
    assert_eq!(stdout_of(&read), "", "{read:?}");
    assert_eq!(
        stderr_of(&read),
        "error: type error: int does not support indexing\n"
    );
    assert_eq!(read.status.code(), Some(1));
    let store = native_source("d = {\"a\": 1}\nd[\"a\"][0] = 2\n", "not_indexable_store");
    assert_eq!(stdout_of(&store), "", "{store:?}");
    assert_eq!(
        stderr_of(&store),
        "error: type error: int does not support item assignment\n"
    );
    assert_eq!(store.status.code(), Some(1));
}

/// AZ-0099, TYPES-19: a value of a dict is indexed and stored as a dict (a
/// store through it is R31, a missing key the error 18 of R30), and a list
/// that reaches a `dict` parameter unseen is read as the interpreter reads it.
#[test]
fn a_dict_value_and_a_list_for_a_dict_parameter_follow_the_interpreter() {
    let stored = native_source(
        "d = {\"a\": {\"b\": 1}}\nd[\"a\"][\"c\"] = 2\n? d[\"a\"][\"c\"]\n",
        "dict_value_store",
    );
    assert_eq!(stdout_of(&stored), "2\n", "{stored:?}");
    assert_eq!(stored.status.code(), Some(0));
    assert_eq!(stderr_of(&stored), "");
    let missing = native_source("d = {\"a\": {\"b\": 1}}\n? d[\"a\"][0]\n", "dict_value_key");
    assert_eq!(stderr_of(&missing), "error: key not found: `0`\n");
    assert_eq!(missing.status.code(), Some(1));
    let list = native_source(
        "fn pick(d: dict)\n    ? d[0]\n\nxs = {\"a\": [7, 8]}\npick(xs[\"a\"])\n",
        "list_for_dict_parameter",
    );
    assert_eq!(stdout_of(&list), "7\n", "{list:?}");
    assert_eq!(list.status.code(), Some(0));
}

/// AZ-0099, TYPES-19: a `bool` index of a list is read as 0 or 1, as the
/// `as_int` of the retired interpreter reads it (`interp:754-762`).
#[test]
fn a_bool_index_of_a_list_reads_0_or_1() {
    let output = native_source("xs = [5, 6]\n? xs[true]\n? xs[false]\n", "bool_index");
    assert_eq!(stdout_of(&output), "6\n5\n", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0099, TYPES-19 (the condition 1 of VERIFY-67): the texts the executable
/// prints today for a store by an `int` key into a string value and for a
/// subscript on the null value, two recorded divergences from the interpreter
/// (`str does not support item assignment`, `NoneType`).
#[test]
fn a_store_into_a_string_value_and_a_subscript_on_null_keep_their_texts() {
    let output = native_source(
        "d = {\"a\": \"xyz\"}\nd[\"a\"][0] = \"q\"\n",
        "store_into_string",
    );
    assert!(
        stderr_of(&output).contains("error: type error: expected list, got str"),
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1));
    let output = native_source("d = {\"a\": null}\n? d[\"a\"][0]\n", "subscript_on_null");
    assert!(
        stderr_of(&output).contains("error: type error: none does not support indexing"),
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1));
}

/// AZ-0121, slice 1: `import math` binds the name of the module for the
/// file. `math.sqrt(x)` is `i2f` then `fsqrt` on an `int`, `fsqrt` on a
/// `float`: the intrinsic `llvm.sqrt.f64`, printed with the text of the
/// interpreter.
#[test]
fn the_import_of_a_module_compiles_from_source_and_runs_natively() {
    let output = native_source(
        "import math\n? math.sqrt(16)\n? math.sqrt(2.25)\n",
        "import_module",
    );
    assert_eq!(stdout_of(&output), "4.0\n1.5\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121 (the decision (370); V-1 of VERIFY-68): the native path keeps
/// IEEE for `math.sqrt` of a negative argument. `fsqrt` is the intrinsic
/// `llvm.sqrt.f64`: `math.sqrt(-1)` prints `nan` and `math.sqrt(-0.0)`
/// prints `-0.0`, the status is 0 and no error is raised; the retired
/// interpreter raised an arithmetic error for it (a deduction from its
/// removed source). `math.pi()` prints the constant.
#[test]
fn the_square_root_of_a_negative_argument_keeps_ieee_and_raises_nothing() {
    let output = native_source(
        "import math\n? math.sqrt(-1)\n? math.sqrt(-0.0)\n? math.pi()\n",
        "import_sqrt_negative",
    );
    assert_eq!(
        stdout_of(&output),
        "nan\n-0.0\n3.141592653589793\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121 (the decision (371); V-2 of VERIFY-68): an import never re-binds
/// the name of a built-in. Refused at the import, by name.
#[test]
fn an_import_that_binds_the_name_of_a_built_in_is_refused_at_the_import() {
    source::refused_by_the_translation(
        "import math as print\nprint(1)\n",
        "import_builtin_name",
        "an import: `print` is a name of the built-ins; the native path does not re-bind it",
        1,
        1,
    );
}

/// AZ-0121 (V-3 of VERIFY-68): an import inside a block of the top level is
/// refused with the text of the gate.
#[test]
fn an_import_inside_a_block_of_the_top_level_is_refused_by_name() {
    source::refused_by_the_translation(
        "let c = 1\nif c != 0\n    import math\n",
        "import_in_a_block",
        "an import inside a block of the top level: an import binds at the top level of the file \
         alone",
        3,
        5,
    );
}

/// AZ-0121, slice 1: `import math as m` binds the alias to the module.
/// `m.pi()` is the constant and `m.sqrt(x)` the square root.
#[test]
fn the_import_of_a_module_under_an_alias_compiles_from_source_and_runs_natively() {
    let output = native_source(
        "import math as m\n? m.pi() > 3\n? m.sqrt(9)\n",
        "import_alias",
    );
    assert_eq!(stdout_of(&output), "true\n3.0\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121, slice 1: `from math import sqrt` binds the name `sqrt` to the
/// function of the module.
#[test]
fn the_from_import_of_a_name_compiles_from_source_and_runs_natively() {
    let output = native_source(
        "from math import sqrt\n? sqrt(25)\n? sqrt(0.25)\n",
        "from_import",
    );
    assert_eq!(stdout_of(&output), "5.0\n0.5\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121, slice 1: `from math import sqrt as root` binds the alias to the
/// function of the module, at the top level and inside a function.
#[test]
fn the_from_import_of_a_name_under_an_alias_compiles_from_source_and_runs_natively() {
    let output = native_source(
        "from math import sqrt as root\nfn side(area)\n    root(area)\n? root(9)\n? side(16)\n",
        "from_import_alias",
    );
    assert_eq!(stdout_of(&output), "3.0\n4.0\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121, slice 1: an import of a module the native path does not know is
/// refused by name, where it stands, with the list of what is known.
#[test]
fn an_import_of_a_module_the_native_path_does_not_know_is_refused_by_name() {
    source::refused_by_the_translation(
        "import dict\n? dict.sum([1, 2])\n",
        "import_unknown_module",
        "an import: the module `dict` is not known to the native path; `math` and `list` are",
        1,
        1,
    );
}

/// AZ-0121, slice 1: an import of a name the module does not hold is refused
/// by name, with the names it holds.
#[test]
fn an_import_of_a_name_the_module_does_not_hold_is_refused_by_name() {
    source::refused_by_the_translation(
        "from math import floor\n? floor(1.5)\n",
        "import_unknown_name",
        "an import: `floor` is not a name of the module `math`; `pi` and `sqrt` are",
        1,
        1,
    );
}

/// AZ-0121, slice 1: an import inside a function stays refused, by name.
#[test]
fn an_import_inside_a_function_is_still_refused_by_name() {
    source::refused_by_the_translation(
        "import math\nfn f(x)\n    import math\n    x\n? f(1)\n",
        "import_in_a_function",
        "an import or an export inside a function",
        3,
        5,
    );
}

/// Compiles and runs `case`, then compares with its recording: every line
/// of the golden status, the exact stdout and the whole of stderr. A program
/// that ends has `ok` alone in the status, status 0 and an empty stderr. A
/// program that fails has one golden line `error <text>`, its stdout is
/// exactly the lines of `.out`, those printed before the error
/// (`slice_step_zero`, AZ-0155), and its stderr is exactly `error: <text>`
/// with its newline, with status 1. The errors of run time follow the retired
/// interpreter (the decision (266) of the Director), so nothing is compared
/// by inclusion.
/// AZ-0167: `f(1)` gives `b` its default and `f(b = 3, a = 1)` binds each
/// parameter by its name, as the retired interpreter printed them.
#[test]
fn a_default_value_and_the_keyword_arguments_run_natively() {
    let output = native_source(
        "fn f(a, b = 2)\n    return a + b\n? f(1)\n? f(b = 3, a = 1)\n? f(1, 5)\n? f(7, b = 9)\n",
        "default_arguments",
    );
    assert_eq!(
        stdout_of(&output),
        "3\n4\n6\n16\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0167: the interpreter evaluated each argument expression in the
/// caller, the positional ones in order then the keyword ones in source
/// order, then each default the call needs, in the order of the parameters.
/// The three calls print their evaluations in that order.
#[test]
fn the_order_of_the_arguments_and_of_the_defaults_is_the_one_of_the_interpreter() {
    let output = native_source(
        "fn side(x)\n    ? x\n    return x\nfn f(a, b = side(2), c = side(3))\n    \
         return a + b + c\n? f(side(1))\n? f(side(1), c = side(9))\n? f(side(4), b = side(5))\n",
        "default_order",
    );
    assert_eq!(
        stdout_of(&output),
        "1\n2\n3\n6\n1\n9\n2\n12\n4\n5\n3\n12\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0167: a default reads the parameters bound before it, and a default
/// that builds a list gives a new list at each call that needs it.
#[test]
fn a_default_reads_the_parameters_before_it_and_a_list_default_is_new_at_each_call() {
    let output = native_source(
        "fn f(a, b = a + 1, c = b * 2)\n    return c\n? f(1)\n? f(1, 5)\n\
         fn g(a, xs: list = [a])\n    xs.append(a)\n    return len(xs)\n? g(1)\n? g(1)\n",
        "default_reads",
    );
    assert_eq!(
        stdout_of(&output),
        "4\n10\n2\n2\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0167: a lambda with a default value, called where the value is a
/// local or a module-level binding read from a function; a function of the
/// file through a module-level binding, at the top level. The names are
/// distinct: a name that a top-level `let` binds and that a later function
/// of the file defines again is the clash of the module-level bindings, not
/// a call of this feature.
#[test]
fn a_lambda_with_a_default_and_a_function_through_a_value_run_natively() {
    let output = native_source(
        "let f = (a, b = 10) => a + b\n? f(1)\n? f(1, 2)\n? f(b = 5, a = 1)\n\
         fn h()\n    let g = (a, n = 10) => a + n\n    return g(1)\n? h()\n\
         double = (x, y = 3) => x * y\nfn k()\n    return double(2)\n? k()\n\
         fn scale(a, b = 2)\n    return a * b\nlet v = scale\n? v(5)\n",
        "lambda_default",
    );
    assert_eq!(
        stdout_of(&output),
        "11\n3\n6\n11\n6\n10\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0167: a method on an instance, a method applied through the name of
/// its class and a constructor bind their arguments by the signature of the
/// method: the missing argument takes its default, a keyword argument binds
/// by name.
#[test]
fn a_method_and_a_constructor_bind_their_arguments() {
    let output = native_source(
        "class Point\n    fn __init__(self, x, y = 1)\n        self.x = x\n        \
         self.y = y\nlet p = Point(1)\n? p.x + p.y\n? Point(y = 5, x = 2).y\n\
         class K\n    fn m(self, a, b = 2)\n        return a + b\nlet k = K()\n\
         ? k.m(1)\n? k.m(b = 3, a = 1)\n? K.m(k, 5)\n",
        "default_method",
    );
    assert_eq!(
        stdout_of(&output),
        "2\n5\n3\n4\n7\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0167: the case of the corpus whose parameters receive strings, its two
/// parameters annotated `str` (D0025 types a parameter without annotation as
/// an integer), prints its recording: `Hello, Bob`, `Hi, Ann`, `Hey, Cy`.
#[test]
fn the_function_case_of_the_corpus_with_its_parameters_annotated_str_prints_its_recording() {
    let output = native_source(
        "fn greet(name: str, greeting: str = \"Hello\")\n    return $\"$greeting, $name\"\n\
         ? greet(\"Bob\")\n? greet(name = \"Ann\", greeting = \"Hi\")\n? greet(\"Cy\", greeting = \"Hey\")\n",
        "default_annotated",
    );
    assert_eq!(
        stdout_of(&output),
        "Hello, Bob\nHi, Ann\nHey, Cy\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

fn check(case: &str) {
    let dir = source::dir_of(case);
    let expected = std::fs::read_to_string(dir.join(format!("{case}.out")))
        .unwrap_or_else(|error| panic!("{case}: {error}"))
        .replace('\r', "");
    let status = std::fs::read_to_string(dir.join(format!("{case}.status")))
        .unwrap_or_else(|error| panic!("{case}: {error}"))
        .replace('\r', "");
    let mut lines = status.lines();
    let first = lines.next();
    let alone = lines.next().is_none();
    let output = native(case);
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    let stderr = String::from_utf8_lossy(&output.stderr).replace('\r', "");
    let code = output.status.code();
    match first {
        Some("ok") if alone => {
            assert!(
                stdout == expected && code == Some(0) && stderr.is_empty(),
                "{case}: expected {:?} with status 0 and an empty stderr, got {:?} with status {code:?} and stderr {stderr:?}",
                expected,
                stdout
            );
        }
        Some(error) if alone => {
            let Some(text) = error.strip_prefix("error ").filter(|text| !text.is_empty()) else {
                panic!(
                    "{case}: the golden status is one line, `ok` or `error <text>`, got {status:?}"
                )
            };
            // The line of the retired interpreter: `error: ` and the text of
            // the golden line, which carries the kind of the error.
            let line = format!("error: {text}\n");
            assert!(
                stdout == expected && code == Some(1) && stderr == line,
                "{case}: expected stderr {line:?} with status 1 and the stdout of `.out`, got status {code:?}, stdout {stdout:?}, stderr {stderr:?}"
            );
        }
        _ => {
            panic!("{case}: the golden status is one line, `ok` or `error <text>`, got {status:?}")
        }
    }
}

macro_rules! case {
    ($(#[$meta:meta])* $name:ident, $case:literal) => {
        $(#[$meta])*
        #[test]
        fn $name() {
            check($case);
        }
    };
}

case!(bindings_assign_compiles_from_source, "bindings_assign");

case!(nullable_narrowing, "nullable_narrowing");

case!(nullable_result, "nullable_result");

case!(nullable_default, "nullable_default");
case!(syntax_type_annotations, "syntax_type_annotations");
// AZ-0161: the interpolated string of the corpus, against its recording.
case!(
    string_interpolation_compiles_from_source,
    "string_interpolation"
);
// AZ-0164: the services of a string, against their recordings.
case!(
    string_concat_repeat_compiles_from_source,
    "string_concat_repeat"
);
case!(string_index_compiles_from_source, "string_index");
case!(slice_string_compiles_from_source, "slice_string");
case!(
    syntax_multiline_string_compiles_from_source,
    "syntax_multiline_string"
);
// AZ-0171: the five methods of a string value, against their recording.
case!(
    syntax_string_methods_compiles_from_source,
    "syntax_string_methods"
);
case!(booleans_compiles_from_source, "booleans");
// AZ-0161: the two inherited methods return an interpolated string.
case!(
    syntax_inheritance_compiles_from_source,
    "syntax_inheritance"
);
// AZ-0167: a lambda with a default value, called with one argument, against
// its recording.
case!(syntax_lambda_compiles_from_source, "syntax_lambda");
// The null value (AZ-0170): `??` is a null test, never a truthiness.
case!(
    syntax_null_coalesce_compiles_from_source,
    "syntax_null_coalesce"
);
case!(fn_define_call_compiles_from_source, "fn_define_call");
case!(
    fn_recursion_depth_200_compiles_from_source,
    "fn_recursion_depth_200"
);
case!(
    fn_recursion_factorial_compiles_from_source,
    "fn_recursion_factorial"
);
case!(
    if_returns_from_function_compiles_from_source,
    "if_returns_from_function"
);
case!(
    int_arith_add_sub_mul_compiles_from_source,
    "int_arith_add_sub_mul"
);
case!(int_comparisons_compiles_from_source, "int_comparisons");
case!(int_div_by_zero_compiles_from_source, "int_div_by_zero");
case!(
    int_floor_division_compiles_from_source,
    "int_floor_division"
);
case!(int_limits_compiles_from_source, "int_limits");
case!(int_literals_compiles_from_source, "int_literals");
case!(
    int_min_floor_div_by_minus_one_compiles_from_source,
    "int_min_floor_div_by_minus_one"
);
case!(
    int_min_mod_by_minus_one_compiles_from_source,
    "int_min_mod_by_minus_one"
);
case!(int_mod_by_zero_compiles_from_source, "int_mod_by_zero");
case!(int_modulo_compiles_from_source, "int_modulo");
case!(
    int_min_true_div_by_minus_one_compiles_from_source,
    "int_min_true_div_by_minus_one"
);
case!(
    int_true_div_by_zero_compiles_from_source,
    "int_true_div_by_zero"
);
case!(int_true_division_compiles_from_source, "int_true_division");
case!(
    int_negative_values_compiles_from_source,
    "int_negative_values"
);
case!(int_wrap_add_compiles_from_source, "int_wrap_add");
case!(int_wrap_mul_compiles_from_source, "int_wrap_mul");
case!(int_wrap_sub_compiles_from_source, "int_wrap_sub");
case!(
    logic_short_circuit_compiles_from_source,
    "logic_short_circuit"
);
case!(
    while_break_continue_compiles_from_source,
    "while_break_continue"
);
case!(while_loop_compiles_from_source, "while_loop");
case!(fn_return_compiles_from_source, "fn_return");
case!(if_elif_else_compiles_from_source, "if_elif_else");
case!(
    syntax_conditional_expression_compiles_from_source,
    "syntax_conditional_expression"
);
case!(logic_and_or_not_compiles_from_source, "logic_and_or_not");
case!(logic_values_compiles_from_source, "logic_values");
case!(
    syntax_membership_and_identity_compiles_from_source,
    "syntax_membership_and_identity"
);
case!(
    mem_explicit_probe_compiles_from_source,
    "mem_explicit_probe"
);
case!(
    syntax_bitwise_operators_compiles_from_source,
    "syntax_bitwise_operators"
);
case!(syntax_unless_compiles_from_source, "syntax_unless");
case!(syntax_until_compiles_from_source, "syntax_until");
case!(syntax_repeat_compiles_from_source, "syntax_repeat");
case!(
    syntax_augmented_assignment_compiles_from_source,
    "syntax_augmented_assignment"
);
case!(syntax_import_compiles_from_source, "syntax_import");
case!(syntax_power_compiles_from_source, "syntax_power");
case!(float_literals_compiles_from_source, "float_literals");
case!(float_arithmetic_compiles_from_source, "float_arithmetic");
case!(float_div_by_zero_compiles_from_source, "float_div_by_zero");
case!(float_infinity_compiles_from_source, "float_infinity");
case!(
    float_int_comparisons_compiles_from_source,
    "float_int_comparisons"
);
case!(
    float_nan_comparisons_compiles_from_source,
    "float_nan_comparisons"
);
// AZ-0165: the loop over a dict and the built-in conversions, against their recordings.
case!(for_dict_compiles_from_source, "for_dict");
// AZ-0178: the loop over a string at the top level of a file, against its recording.
case!(for_string_compiles_from_source, "for_string");
// The null value (AZ-0170): the literal prints `null`, `is null` tests it.
case!(null_value_compiles_from_source, "null_value");
// AZ-0212: `==` on two nulls stops through R35 with the recorded type error.
case!(
    null_eq_type_error_compiles_from_source,
    "null_eq_type_error"
);
case!(
    syntax_type_and_conversion_compiles_from_source,
    "syntax_type_and_conversion"
);
case!(
    string_comparisons_compiles_from_source,
    "string_comparisons"
);
case!(string_literals_compiles_from_source, "string_literals");
case!(
    syntax_string_escapes_compiles_from_source,
    "syntax_string_escapes"
);
case!(lists_compiles_from_source, "lists");
// The tuple as a value (AZ-0159): the four cases of the corpus.
case!(tuples_compiles_from_source, "tuples");
case!(
    tuple_eq_type_error_compiles_from_source,
    "tuple_eq_type_error"
);
case!(
    tuple_index_out_of_range_compiles_from_source,
    "tuple_index_out_of_range"
);
// `in` on a tuple and a tuple inside a list compare by elements (AZ-0159,
// the decision (472)): R33 reads a tuple as a list.
case!(tuple_membership_compiles_from_source, "tuple_membership");
case!(for_tuple_compiles_from_source, "for_tuple");
case!(lists_equality_compiles_from_source, "lists_equality");
case!(list_append_compiles_from_source, "list_append");
case!(
    list_index_out_of_range_compiles_from_source,
    "list_index_out_of_range"
);
case!(
    list_index_type_error_compiles_from_source,
    "list_index_type_error"
);
case!(
    list_element_type_error_compiles_from_source,
    "list_element_type_error"
);
case!(
    list_return_element_compiles_from_source,
    "list_return_element"
);
case!(
    syntax_multiline_brackets_compiles_from_source,
    "syntax_multiline_brackets"
);
case!(dicts_compiles_from_source, "dicts");
case!(dict_missing_key_compiles_from_source, "dict_missing_key");
case!(
    dict_multi_key_lookups_compiles_from_source,
    "dict_multi_key_lookups"
);
case!(
    syntax_dict_attribute_access_compiles_from_source,
    "syntax_dict_attribute_access"
);
case!(dict_argument_compiles_from_source, "dict_argument");
case!(dict_return_compiles_from_source, "dict_return");
case!(dict_return_owned_compiles_from_source, "dict_return_owned");
case!(
    dict_unhashable_key_compiles_from_source,
    "dict_unhashable_key"
);
case!(
    dict_key_type_error_compiles_from_source,
    "dict_key_type_error"
);
case!(
    syntax_first_class_functions_compiles_from_source,
    "syntax_first_class_functions"
);
case!(list_map_compiles_from_source, "list_map");
case!(list_filter_compiles_from_source, "list_filter");
case!(
    list_map_not_callable_compiles_from_source,
    "list_map_not_callable"
);
case!(
    syntax_list_append_compiles_from_source,
    "syntax_list_append"
);
case!(list_method_map_compiles_from_source, "list_map");
case!(range_literal_compiles_from_source, "range_literal");
case!(
    range_literal_empty_compiles_from_source,
    "range_literal_empty"
);
case!(
    range_literal_max_int_compiles_from_source,
    "range_literal_max_int"
);
case!(
    range_literal_size_limit_compiles_from_source,
    "range_literal_size_limit"
);
case!(
    range_literal_type_error_compiles_from_source,
    "range_literal_type_error"
);
case!(for_range_compiles_from_source, "for_range");
case!(syntax_range_step_compiles_from_source, "syntax_range_step");
case!(slice_list_compiles_from_source, "slice_list");
case!(slice_empty_compiles_from_source, "slice_empty");
case!(
    slice_bound_type_error_compiles_from_source,
    "slice_bound_type_error"
);
// A step of zero prints before it fails: the first corpus case that prints
// before a recorded error (AZ-0155).
case!(slice_step_zero_compiles_from_source, "slice_step_zero");
// The same step of zero on a string: R53 raises at run time (AZ-0180).
case!(
    slice_string_step_zero_compiles_from_source,
    "slice_string_step_zero"
);
// A nested function that mutates the list its enclosing function holds
// (AZ-0186): the three calls of the counter print the next integer.
case!(
    fn_closure_counter_compiles_from_source,
    "fn_closure_counter"
);
// A default value and keyword arguments on parameters annotated `str`, the
// run of the same program the retired interpreter recorded (AZ-0167, AZ-0194).
case!(
    syntax_fn_default_and_named_arguments_compiles_from_source,
    "syntax_fn_default_and_named_arguments"
);
// A default through a callee the translation cannot name: admitted, and R13
// refuses the missing argument at run time, after the line printed by the
// call by name (AZ-0193).
case!(
    default_value_unnamed_callee_compiles_from_source,
    "default_value_unnamed_callee"
);
// `len` and the index on a `dynamic` that holds a string at run time, proved
// a string box on every path: the string forms (AZ-0200).
case!(
    len_index_captured_string_compiles_from_source,
    "len_index_captured_string"
);

// A module-level binding that holds a string, read by a function: the string
// forms on the box of the binding, against its recording (AZ-0201).
case!(
    string_module_binding_compiles_from_source,
    "string_module_binding"
);
// A module-level string in functions: a concatenation, a comparison, a `str`
// parameter and a `return` of a `-> str` function (AZ-0203).
case!(
    string_module_binding_functions_compiles_from_source,
    "string_module_binding_functions"
);

// A string the module body built, bound at the top level and read by a
// function: the string forms on the box of the binding, against its recording
// (AZ-0204).
case!(
    string_module_built_binding_compiles_from_source,
    "string_module_built_binding"
);

case!(
    syntax_destructure_list_compiles_from_source,
    "syntax_destructure_list"
);
case!(
    syntax_destructure_dict_compiles_from_source,
    "syntax_destructure_dict"
);
case!(
    syntax_rest_destructure_compiles_from_source,
    "syntax_rest_destructure"
);
// A function annotated `-> str` returns an interpolation: the string box
// crosses the boundary as the result of the function (AZ-0199).
case!(
    fn_str_result_interpolation_compiles_from_source,
    "fn_str_result_interpolation"
);
case!(syntax_closure_compiles_from_source, "syntax_closure");
// The class (AZ-0158): the declaration, the constructor, a read of a field,
// a method call, a store of a field made outside the class and the call that
// sees it — `1`, `3`, `12` against the recording.
case!(syntax_class_compiles_from_source, "syntax_class");
// The bare right side of a pipeline (AZ-0166).
case!(syntax_pipeline_compiles_from_source, "syntax_pipeline");
// A function defined inside a function (AZ-0168): the nested function
// reads the local of its enclosing function by value where it is defined —
// `11` against the recording.
case!(
    syntax_nested_functions_compiles_from_source,
    "syntax_nested_functions"
);
// A `match` with literal arms and an `else` (AZ-0169): the first arm whose
// pattern equals the subject runs — `one`, `two`, `many` against the
// recording.
case!(
    syntax_match_literal_compiles_from_source,
    "syntax_match_literal"
);
// The truthiness of a `str` (AZ-0213): `and`, `or` and `not` return one of
// their operands on an `int` and on a `str`, and the null operand is false:
// `x`, `2`, `d`, `true` against the recording.
case!(
    syntax_logical_operator_values_compiles_from_source,
    "syntax_logical_operator_values"
);
// The three forms of a `match` (AZ-0217), recorded from the rule of the
// reference: a guard on an arm runs once its pattern matched — `guarded`,
// `plain`, `other`; several patterns in an arm — `one or two`, `one or two`,
// `three or minus four`, `other`; the wildcard as the last arm — `one`,
// `anything`; the wildcard with a guard — `negative b`, `anything`,
// `negative b`.
case!(
    syntax_match_guard_compiles_from_source,
    "syntax_match_guard"
);
case!(
    syntax_match_or_pattern_compiles_from_source,
    "syntax_match_or_pattern"
);
case!(
    syntax_match_wildcard_compiles_from_source,
    "syntax_match_wildcard"
);
case!(
    syntax_match_wildcard_guard_compiles_from_source,
    "syntax_match_wildcard_guard"
);
// The error text (AZ-0157): the three cases of the corpus.
case!(
    syntax_raise_try_finally_compiles_from_source,
    "syntax_raise_try_finally"
);
case!(
    try_catch_runtime_error_compiles_from_source,
    "try_catch_runtime_error"
);
case!(
    try_catch_uncaught_error_compiles_from_source,
    "try_catch_uncaught_error"
);

/// AZ-0155 and AZ-0159: the destructuring of a list whose length is known at
/// run time alone binds its names, a rest takes the rest, and a count that
/// differs stops the program with the text of the retired interpreter and the
/// status 1; a tuple returned between parentheses is destructured by the
/// caller (since AZ-0174 the parser admits `return a, b` too: it builds the
/// tuple the parentheses build).
#[test]
fn the_destructuring_of_a_run_time_length_and_a_returned_tuple_run_natively() {
    assert_eq!(
        closure_output(
            "fn pair()\n    return [1, 2]\n\nlet [a, b] = pair()\n? a + b\n",
            "destructure_call"
        ),
        "3\n"
    );
    assert_eq!(
        closure_output(
            "xs = [1, 2, 3]\nlet [a, *rest] = xs\n? a\n? rest\n",
            "destructure_rest"
        ),
        "1\n[2, 3]\n"
    );
    let output = native_source(
        "xs = [1, 2, 3]\n? \"before\"\nlet [a, b] = xs\n",
        "destructure_count",
    );
    assert_eq!(stdout_of(&output), "before\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: value error: list destructuring expected 2 value(s), got 3\n"
    );
    assert_eq!(output.status.code(), Some(1));
    let output = native_source(
        "xs = [1]\nlet [a, b, *rest] = xs\n",
        "destructure_rest_count",
    );
    assert_eq!(
        stderr_of(&output),
        "error: value error: list destructuring expected at least 2 value(s), got 1\n"
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        closure_output(
            "fn two()\n    return (1, 2)\n\nlet [a, b] = two()\n? a + b\n",
            "return_tuple"
        ),
        "3\n"
    );
}

/// AZ-0157, the paths without a case of the corpus: a `try` with `finally`
/// and no `catch` on a division by zero prints `done` then the original
/// error, which continues outward with its text; `raise` at the top level
/// ends the program with `error: type error: <v>` and the status 1; a
/// `catch` without a name catches; the body of a `try` reads a local of its
/// function through its environment.
#[test]
fn a_finally_without_a_catch_and_a_raise_at_the_top_level_run_natively() {
    let output = native_source(
        "? \"start\"\ntry\n    ? 1 // 0\nfinally\n    ? \"done\"\n? \"after\"\n",
        "try_finally_only",
    );
    assert_eq!(stdout_of(&output), "start\ndone\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: arithmetic error: division by zero\n"
    );
    assert_eq!(output.status.code(), Some(1));
    let output = native_source("? \"a\"\nraise \"negative\"\n? \"b\"\n", "raise_top");
    assert_eq!(stdout_of(&output), "a\n", "{output:?}");
    assert_eq!(stderr_of(&output), "error: type error: negative\n");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        closure_output(
            "try\n    ? 1 // 0\ncatch\n    ? \"caught\"\n? \"after\"\n",
            "catch_without_name"
        ),
        "caught\nafter\n"
    );
    assert_eq!(
        closure_output(
            "fn f(n)\n    let k = n * 2\n    try\n        ? k\n        ? 1 // 0\n    catch e\n        ? e\n        ? k\n    finally\n        ? \"done\"\n    ? k\nf(3)\n",
            "try_captures"
        ),
        "6\narithmetic error: division by zero\n6\ndone\n6\n"
    );
}

/// AZ-0157: the refusals by name of the statements, without LLVM.
#[test]
fn the_statements_of_the_error_text_are_refused_by_name() {
    for (tag, source, construct, line, column) in [
        (
            "try_explicit_native",
            "fn f() mem explicit\n    try\n        ? 1\n    catch e\n        ? e\nf()\n",
            "a `try` statement inside a `mem explicit` function",
            2,
            5,
        ),
        (
            "raise_explicit_native",
            "fn f() mem explicit\n    raise \"negative\"\nf()\n",
            "a `raise` statement inside a `mem explicit` function",
            2,
            5,
        ),
        (
            "try_continue",
            "while 1\n    try\n        continue\n    catch e\n        ? e\n",
            "a `continue` inside the body of a `try`",
            3,
            9,
        ),
    ] {
        source::refused_by_the_translation(source, tag, construct, line, column);
    }
}

/// The closure tests of AZ-0066, slice 2: a program run natively, whose
/// stdout is returned when it ends with status 0.
fn closure_output(source: &str, tag: &str) -> String {
    let output = native_source(source, tag);
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        output.status.code(),
        Some(0),
        "{tag}: stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    stdout
}

/// A lambda capturing a local, a parameter and two names: the closure sees
/// the values the names held where the arrow stood.
#[test]
fn a_lambda_captures_a_local_a_parameter_and_two_names() {
    assert_eq!(
        closure_output(
            "fn local()\n    let k = 10\n    return x => x + k\nlet f = local()\n? f(5)\n",
            "closure_local"
        ),
        "15\n"
    );
    assert_eq!(
        closure_output(
            "fn param(n)\n    return x => x * n\nlet f = param(3)\n? f(4)\n",
            "closure_parameter"
        ),
        "12\n"
    );
    assert_eq!(
        closure_output(
            "fn two(a, b)\n    let c = a * b\n    return x => x + a + c\nlet f = two(2, 5)\n? f(1)\n",
            "closure_two"
        ),
        "13\n"
    );
}

/// The capture is by value: a change of the captured local after the arrow
/// is not seen by the closure (no interpreter source remains: this pins the
/// rule of the slice, decision (378)).
#[test]
fn the_capture_is_by_value_at_the_arrow() {
    assert_eq!(
        closure_output(
            "fn make()\n    let n = 1\n    let f = x => x + n\n    n = 100\n    return f\nlet g = make()\n? g(5)\n",
            "closure_by_value"
        ),
        "6\n"
    );
}

/// A lambda created in a loop gets one environment per iteration, and a
/// closure returned from a function is called after its frame ended, with
/// a collection forced before every allocation of the run.
#[test]
fn one_environment_per_iteration_and_a_closure_outlives_its_frame() {
    let source = "fn make(n)\n    return x => x + n\nlet total = 0\nlet i = 0\nwhile i < 3\n    let f = make(i)\n    let r = f(10)\n    total = total + r\n    i = i + 1\n? total\n";
    assert_eq!(closure_output(source, "closure_loop"), "33\n");
    let options = source::options("closure_collected");
    let program = options.out_dir.join("program");
    let compiled = compile_source(source, "closure_collected", &options)
        .unwrap_or_else(|error| panic!("closure_collected: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("closure_collected: the link failed: {error:?}"));
    let output = run_program_with_env(
        &program,
        PROGRAM_LIMIT_SECONDS,
        &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
    )
    .unwrap_or_else(|error| panic!("closure_collected: the program does not run: {error}"));
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        "33\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

case!(
    list_method_identity_compiles_from_source,
    "list_method_identity"
);
case!(
    list_method_filter_identity_compiles_from_source,
    "list_method_filter_identity"
);
case!(
    function_value_print_compiles_from_source,
    "function_value_print"
);
case!(
    function_value_print_nested_compiles_from_source,
    "function_value_print_nested"
);
case!(
    list_method_filter_compiles_from_source,
    "list_method_filter"
);

/// AZ-0121, slice 2: `list.sum` of an `int` list gives an `int`, of a list
/// with a `float` element a `float`, of an empty list `0`; `x |> f(args)` is
/// `f(x, args)` for a function of the file, a name of `list` and a lambda.
#[test]
fn the_sum_of_a_list_and_the_pipeline_run_natively() {
    let output = native_source(
        "import list\n? list.sum([1, 2, 3])\n? list.sum([1, 2.5])\n? list.sum([])\n? list.sum([1.5, 2.5])\n",
        "list_sum",
    );
    assert_eq!(stdout_of(&output), "6\n3.5\n0\n4.0\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
    let output = native_source(
        "import list\nfn double(x)\n    x * 2\nfn add(a, b)\n    a + b\n? [1, 2] |> list.map(x => x * 3)\n? 5 |> double()\n? 5 |> add(2)\n? [1, 2] |> list.map(double)\n",
        "pipeline_call",
    );
    assert_eq!(stdout_of(&output), "[3, 6]\n10\n7\n[2, 4]\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
    // The four forms bind the names of `list`.
    let output = native_source(
        "import list as l\nfrom list import sum\n? l.sum([2, 4])\n? sum([1, 2.5])\n",
        "list_forms",
    );
    assert_eq!(stdout_of(&output), "6\n3.5\n", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0121, slice 2: an error of the function of `list.map` or of the
/// predicate of `list.filter` ends the call, the output of the calls that
/// ran being kept: the two corpus cases that print before they fail.
#[test]
fn an_error_of_the_callback_of_the_module_keeps_the_output_of_the_calls() {
    for (case, source) in [
        (
            "list_map_callee_error",
            "import list\nfn broken(x)\n    ? x\n    x // 0\n? list.map([1, 2], broken)\n",
        ),
        (
            "list_filter_predicate_error",
            "import list\nfn broken(x)\n    ? x\n    x // 0\n? list.filter([1, 2, 3], broken)\n",
        ),
    ] {
        let output = native_source(source, case);
        assert_eq!(stdout_of(&output), "1\n", "{case}: {output:?}");
        assert_eq!(
            stderr_of(&output),
            "error: arithmetic error: division by zero\n",
            "{case}"
        );
        assert_eq!(output.status.code(), Some(1), "{case}");
    }
}

/// AZ-0066: a slice taken inside a function on a list the function received
/// as a parameter builds a copy, never a view: the append to the original
/// after the call leaves the copy unchanged, the original keeps its append,
/// and the two are not the same object. The values follow the recorded rules
/// of `slice_list` (a slice is a new list; an append to the original leaves
/// the copy) and of `list_append`.
#[test]
fn a_slice_of_a_list_parameter_inside_a_function_is_a_copy() {
    let output = native_source(
        "fn tail(xs: list)\n    ys = xs[2:]\n    return ys\n\nxs = [0, 1, 2, 3, 4, 5]\nys = tail(xs)\nxs.append(6)\n? ys\n? xs\n? ys is xs\n",
        "list_slice_parameter",
    );
    assert_eq!(
        stdout_of(&output),
        "[2, 3, 4, 5]\n[0, 1, 2, 3, 4, 5, 6]\nfalse\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// The list of [`ACCEPTED`] is the complement of the refused cases. The
/// accepted cases of L0 include `syntax_first_class_functions` (AZ-0066,
/// slice 1: a function value and a call through a value) and
/// `syntax_closure` (slice 2: a lambda that captures a parameter). The accepted
/// cases of L1 are 32 plus the two of the conditions of VERIFY-53
/// (`dict_unhashable_key`, `dict_key_type_error`), which compile and stop
/// at run time with their recorded error, plus the three of `map` and
/// `filter` of AZ-0066 (`list_method_map`, `list_method_filter` and
/// `list_method_map_error`, which prints before it fails and runs through
/// the native command tests alone), plus `lists_equality` (AZ-0099,
/// slice 4e); `syntax_membership_and_identity` joined L0 (slice 4e);
/// `syntax_import` joined L0 (AZ-0121, slice 1); the seven cases of the range
/// (AZ-0066: `range_literal` and its four variants, `for_range` and
/// `syntax_range_step`) and the three cases of the slice of a list that
/// translate (AZ-0066: `slice_list`, `slice_empty` and
/// `slice_bound_type_error`; the fourth, `slice_step_zero`, prints before it
/// fails and reproduces its recording, AZ-0155, and its string twin
/// `slice_string_step_zero` prints and fails the same way, AZ-0180) joined L1, and the three cases of the destructuring assignment joined
/// L1 (AZ-0156: `syntax_destructure_list`, `syntax_destructure_dict` and
/// `syntax_rest_destructure`), `tuple_membership`, the `in` on a tuple and
/// the tuple inside a list (AZ-0159); `for_string` joined L1 (AZ-0178: the
/// loop over a string at the top level of a file); `fn_closure_counter` joined
/// L1 (AZ-0186: a nested function that mutates the list its enclosing
/// function holds); `syntax_class` joined L0
/// (AZ-0158: a class of the top level, its constructor, its methods and the
/// attributes of its instances); `syntax_string_methods` joined L1 (AZ-0171:
/// the five methods of a string value, and its reason `METHOD_CALL` left the
/// inventory).
/// `syntax_fn_default_and_named_arguments` moved from L0 to L1 (AZ-0194: its parameters annotated `str`, it is
/// refused no longer); `default_value_unnamed_callee` joined L1 (AZ-0193: a
/// default through a callee the translation cannot name; it prints, then
/// fails at run time and reproduces its recording); `len_index_captured_string`
/// joined L1 (AZ-0200: `len` and the index on a `dynamic` proved a string box
/// on every path take the string forms); `string_module_binding`
/// joined L1 (AZ-0201: a module-level binding that holds a string is a string
/// to every function, its services and its loop against its recording);
/// `string_module_built_binding` joined L1 (AZ-0204: a string the module body
/// built and bound at the top level is a string to every function);
/// `syntax_match_literal` joined L0 (AZ-0169: a `match` with literal arms
/// lowers as a chain of comparisons on one evaluated subject, against its
/// recording, and its reason `MATCH` left the inventory);
/// `syntax_logical_operator_values` joined L0 (AZ-0213: `and`, `or` and
/// `not` on a `str` take its truthiness, against its recording, and its
/// reason `STR_CONDITION` left the inventory); `syntax_match_guard`,
/// `syntax_match_or_pattern`, `syntax_match_wildcard` and
/// `syntax_match_wildcard_guard` joined L0 (AZ-0217: the three missing forms
/// of a `match` — a guard on an arm, several patterns in an arm and the
/// wildcard — against recordings written from the rule of the reference).
/// `builtin_chr_hex` joined L1 (AZ-0342: `chr(n)` and `hex(n)` through R64 and R65,
/// against a recording written from the contract).
#[test]
fn the_accepted_cases_are_the_cases_the_inventory_does_not_refuse() {
    assert_eq!(ACCEPTED.len(), 54);
    assert_eq!(source::ACCEPTED_L1.len(), 96);
}

macro_rules! refused {
    ($(#[$meta:meta])* $name:ident, $case:literal, $construct:literal) => {
        $(#[$meta])*
        #[test]
        fn $name() {
            source::refusal($case, $construct);
        }
    };
}

refused!(an_arity_error_is_refused, "fn_arity_error", "which takes");
refused!(
    a_call_of_an_undefined_function_is_refused,
    "fn_call_undefined",
    "which is not a function of the file"
);
refused!(a_type_error_is_refused, "int_add_type_error", "on a `str`");
refused!(
    a_name_that_is_no_literal_is_refused,
    "int_hex_prefix_is_not_a_literal",
    "which is neither a parameter nor a local"
);
refused!(async_and_await_are_refused, "syntax_async_await", "`async`");
refused!(
    a_function_defined_after_a_binding_of_its_name_is_refused,
    "fn_defined_after_binding",
    "is defined after a binding of"
);

#[test]
fn a_for_loop_outside_the_file_fragment_is_refused() {
    source::for_loop_is_refused();
}

#[test]
fn the_translated_while_cases_pass_the_verifier_of_the_typed_ir() {
    for case in ["while_loop", "while_break_continue"] {
        let module = source::translated(case)
            .unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        assert!(azro_ir::verify::verify_module(&module).is_ok(), "{case}");
    }
}

#[test]
fn a_syntax_error_is_refused_by_the_parser_before_the_translation() {
    source::syntax_error_is_refused_by_the_parser();
}

/// Compiles `source` (named `tag`), links it and runs it with `env` added to
/// its environment.
fn native_source_with_env(source: &str, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = source::options(tag);
    let program = options.out_dir.join("program");
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    common::run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"))
}

/// AZ-0149: a function reads a module-level binding of each scalar kind and
/// a static string: the module body fills the LLVM global before its first
/// call, the function reads the box and unboxes it to its kind, and the
/// module body's own reading keeps its meaning.
#[test]
fn a_function_reads_a_scalar_or_a_static_string_module_level_binding_natively() {
    let output = native_source(
        "x = 1\ny = 2.5\nb = true\ns = \"azro\"\nfn f()\n    ? x\n    ? x + 10\n    ? y\n    ? y * 2.0\n    \
         ? b\n    ? s\nf()\n? x\n",
        "module_binding_scalars",
    );
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        stdout,
        "1\n11\n2.5\n5.0\ntrue\nazro\n1\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0149: a function reads a module-level binding that holds a managed
/// value, a list, a dict and a built string: the module body registers each
/// in the global root table, the function reads the box with its global
/// handle and never releases it. Under the hook of the collector a pause
/// precedes every allocation, so the values move while the function holds
/// them, between the two prints; the content stays exact.
#[test]
fn a_function_reads_a_managed_module_level_binding_natively_under_the_hook() {
    let source = "xs = [1, 2]\nd = {1: 2}\ns = \"a\" + \"b\"\nfn f()\n    ? xs\n    ? d\n    ? s\n    \
                  t = \"c\" + \"d\"\n    ? t\n    ? xs\n    ? d\n    ? s\nf()\n";
    let expected = "[1, 2]\n{1: 2}\nab\ncd\n[1, 2]\n{1: 2}\nab\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let tag = if env.is_empty() {
            "module_binding_managed"
        } else {
            "module_binding_managed_hook"
        };
        let output = native_source_with_env(source, tag, &env);
        let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
        assert_eq!(
            stdout,
            expected,
            "{tag}, stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0149 (C-1 of the review VERIFY-70): a call through a function value
/// whose callee returns a module-level binding. The box the call returns
/// carries the global handle of the binding: the slot of the call takes over
/// nothing, so no exit of the caller releases that handle through R19.
/// Before the mask, each program printed `[1, 2]` and ended with `internal
/// error: the managed heap failed: the handle names a slot of a module-level
/// binding, which a frame does not release`.
#[test]
fn a_call_through_a_value_that_returns_a_module_level_binding_releases_no_global_handle() {
    for (source, tag) in [
        (
            "xs = [1, 2]\nfn f()\n    return xs\ng = f\n? g()\n",
            "dyn_call_global_binding",
        ),
        (
            "xs = [1, 2]\nfn h()\n    g = () => xs\n    ? g()\nh()\n",
            "lambda_global_binding",
        ),
    ] {
        let output = native_source(source, tag);
        assert_eq!(stdout_of(&output), "[1, 2]\n", "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0149 (C-2 of the review VERIFY-70): a function reads a module-level
/// binding before the module body stores it. The program ends with the line
/// of the retired interpreter, which names the binding, and the status 1;
/// before, it printed `internal error: unknown error code 10`, since R7
/// composes no text for the code 10. A function called after the store
/// reads the binding.
#[test]
fn a_read_of_a_module_level_binding_before_its_store_names_the_binding() {
    let output = native_source("fn f()\n    ? x\nf()\nx = 1\n", "module_binding_undefined");
    assert_eq!(stdout_of(&output), "", "{output:?}");
    assert_eq!(stderr_of(&output), "error: name `x` is not defined\n");
    assert_eq!(output.status.code(), Some(1));
    let output = native_source("fn f()\n    ? x\nx = 1\nf()\n", "module_binding_defined");
    assert_eq!(stdout_of(&output), "1\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0149 (F-3 of the review of BACKEND-77): a callback of `map` that
/// returns a module-level binding. The box each call returns carries the
/// global handle of the binding: R38 stores the reference the handle names
/// and leaves the handle to the binding, which a frame releases never (R19
/// refuses it). Before, R38 released the handle of every result, the
/// refusal stayed recorded on the thread, and the program ended with the
/// error 7. Under the hook of the collector a pause precedes every
/// allocation of the run.
#[test]
fn a_map_whose_callback_returns_a_module_level_binding_runs_natively() {
    let source = "xs = [1, 2]\nys = [3, 4]\nfn same(x)\n    return xs\n? ys.map(same)\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let tag = if env.is_empty() {
            "map_global_binding"
        } else {
            "map_global_binding_hook"
        };
        let output = native_source_with_env(source, tag, &env);
        assert_eq!(
            stdout_of(&output),
            "[[1, 2], [1, 2]]\n",
            "{tag}: {output:?}"
        );
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// A filter whose callback answers a managed value: R38 releases the handle
/// of each result once it has read its truthiness, as a map does once the
/// new list stores the result (before, one root slot stayed per call). The
/// elements kept are the elements themselves. Under the hook of the
/// collector a pause precedes every allocation of the run.
#[test]
fn a_filter_whose_callback_answers_a_managed_value_runs_natively() {
    let source = "ys = [3, 4]\n? ys.filter(x => [x])\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let tag = if env.is_empty() {
            "filter_managed_result"
        } else {
            "filter_managed_result_hook"
        };
        let output = native_source_with_env(source, tag, &env);
        assert_eq!(stdout_of(&output), "[3, 4]\n", "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0066, TYPES-23: the parameter of a lambda without annotation receives a
/// value of any kind. `x => x` gives each box back as it is: the identity
/// prints an int, a str and the null value as the case `lists` prints them,
/// and a filter keeps the truthy elements of the case `list_filter`; `x % 2`
/// unboxes the element through R16, so a filter on ints keeps the even ones
/// and a str element stops the map with the text of the interpreter; a
/// parameter annotated `str` keeps its box; a callback that receives lists
/// reads their length through R24 and their first element through R25.
#[test]
fn a_lambda_parameter_without_annotation_receives_a_value_of_any_kind() {
    for (source, tag, expected) in [
        (
            "? [1, \"a\", null].map(x => x)\n",
            "lambda_identity_map",
            "[1, 'a', null]\n",
        ),
        (
            "? [0, \"\", \"a\", null, 7].filter(x => x)\n",
            "lambda_identity_filter",
            "['a', 7]\n",
        ),
        (
            "? [1, 2, 3, 4].filter(x => x % 2 == 0)\n",
            "lambda_mod_filter",
            "[2, 4]\n",
        ),
        (
            "? [\"ab\", \"c\"].map((s: str) => s)\n",
            "lambda_str_annotation",
            "['ab', 'c']\n",
        ),
        (
            "? [[1, 2], [3]].map(xs => len(xs))\n",
            "lambda_list_length",
            "[2, 1]\n",
        ),
        (
            "? [[1, 2], [3]].map(xs => xs[0])\n",
            "lambda_list_index",
            "[1, 3]\n",
        ),
    ] {
        let output = native_source(source, tag);
        assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
    // A `str` element beside an `int` under `%` is one call of R12 since
    // AZ-0354: the text is the one R10 composes for the operator, where the
    // unboxing of the base through R16 answered `expected int, got str`.
    let output = native_source("? [1, \"a\"].map(x => x % 2)\n", "lambda_mod_str");
    assert_eq!(stdout_of(&output), "", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: type error: unsupported operator on str and int: Mod\n"
    );
    assert_eq!(output.status.code(), Some(1));
}

/// AZ-0066, TYPES-23 (the decision on F7): a box given to a
/// scalar parameter of a function of the file at a direct call is unboxed
/// through R16 at the call site, as the dynamic entry of the callee binds a
/// scalar parameter: `[1, 2].map(x => double(x))` prints the doubled ints,
/// and a str element stops the program with the type error of R16 at the
/// call site (`expected int, got str`). A parameter of a lambda
/// that the body calls is `function`: `[double].map(f => f(1))` calls each
/// function value of the list.
#[test]
fn a_box_argument_of_a_direct_call_is_unboxed_at_the_call_site() {
    let output = native_source(
        "fn double(x)\n    return x * 2\n? [1, 2].map(x => double(x))\n",
        "lambda_direct_call",
    );
    assert_eq!(stdout_of(&output), "[2, 4]\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
    let output = native_source(
        "fn double(x)\n    return x * 2\n? [1, \"a\"].map(x => double(x))\n",
        "lambda_direct_call_str",
    );
    assert_eq!(stdout_of(&output), "", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: type error: expected int, got str\n"
    );
    assert_eq!(output.status.code(), Some(1));
    let output = native_source(
        "fn double(x)\n    return x * 2\n? [double].map(f => f(1))\n",
        "lambda_called_parameter",
    );
    // The list holds one function value: one call, one result.
    assert_eq!(stdout_of(&output), "[2]\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0149 (F-4 of the review of BACKEND-77): a list given as an argument
/// of a call through a function value. The argument is a box already and
/// crosses to R13 as it is; before, the translation boxed it a second time
/// and the verifier of the Typed IR refused the program (`box takes int,
/// float, bool, str or none for operand 1 and got dynamic`).
#[test]
fn a_list_as_an_argument_of_a_call_through_a_value_runs_natively() {
    let output = native_source(
        "fn f(ys: list)\n    return len(ys)\ng = f\n? g([3, 4])\n",
        "dyn_call_list_argument",
    );
    assert_eq!(stdout_of(&output), "2\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0149: a function mutates a list or a dict held by a module-level
/// binding. The module body registers the container in the global root table,
/// the function reads the box with its global handle and the service
/// resolves it: the mutation lands in the container the binding holds.
#[test]
fn a_function_mutates_a_list_or_a_dict_held_by_a_module_level_binding() {
    for (source, tag, expected) in [
        (
            "xs = [1, 2]\nfn set0()\n    xs[0] = 9\nset0()\n? xs\n",
            "binding_set0",
            "[9, 2]\n",
        ),
        (
            "xs = [1, 2]\nfn push(v)\n    xs.append(v)\npush(3)\npush(4)\n? xs\n",
            "binding_push",
            "[1, 2, 3, 4]\n",
        ),
        (
            "xs = [1, 2]\nfn setv(i, v)\n    xs[i] = v\nsetv(1, 5)\n? xs\n",
            "binding_setv",
            "[1, 5]\n",
        ),
        (
            "d = {\"a\": 1}\nfn put(k: str)\n    d[k] = 2\nput(\"a\")\n? d\n",
            "binding_put",
            "{'a': 2}\n",
        ),
        (
            "d = {\"a\": 1}\nfn put(k: str, v)\n    d[k] = v\nput(\"b\", 3)\n? len(d)\n? d[\"b\"]\n",
            "binding_put_new",
            "2\n3\n",
        ),
        // The attribute store on a module-level dict, as on a `dict` parameter.
        (
            "d = {\"a\": 1}\nfn f()\n    d.a = 2\nf()\n? d\n",
            "binding_attribute_store",
            "{'a': 2}\n",
        ),
    ] {
        let output = native_source(source, tag);
        assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0149: the mutation survives a collection that runs during it. Under
/// the hook of the collector a pause precedes every allocation, the growth
/// of an append and of a dict store included; and a call that allocates
/// stands between the read of the binding and each mutation, so the
/// container moves while the function holds its box. The container the
/// binding holds carries every mutation.
#[test]
fn a_mutation_of_a_module_level_binding_survives_a_collection_during_it() {
    let source = "xs = [1, 2]\nd = {\"a\": 1}\nfn build()\n    return \"a\" + \"b\"\nfn push(v)\n    ys = xs\n    ? build()\n    ys.append(v)\n    ys[0] = 9\nfn put(k: str, v)\n    ? build()\n    d[k] = v\npush(3)\npush(4)\nput(\"a\", 2)\nput(\"b\", 5)\n? xs\n? d[\"a\"]\n? d[\"b\"]\n";
    let expected = "ab\nab\nab\nab\n[9, 2, 3, 4]\n2\n5\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let tag = if env.is_empty() {
            "binding_mutation"
        } else {
            "binding_mutation_hook"
        };
        let output = native_source_with_env(source, tag, &env);
        assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0149: the rule of the language reference, bound by the executable: a
/// direct assignment inside a function creates a local, as the native entry
/// defines a name; the module-level binding keeps its value.
#[test]
fn an_assignment_inside_a_function_binds_a_local_and_leaves_the_binding() {
    let output = native_source(
        "count = 0\nfn f()\n    count = 1\n    ? count\nf()\n? count\n",
        "binding_local_assignment",
    );
    assert_eq!(stdout_of(&output), "1\n0\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

#[test]
fn a_captured_list_is_read_after_the_allocation_of_its_environment_under_the_hook() {
    // AZ-0066 slice 2, repair (V72-1): R39 resolves each captured box again
    // right before its store, since the allocation of the environment may run
    // a pause that moves the captured list.
    let source = "fn make(xs: list)\n    return x => xs\nlet ys = [1, 2]\nlet f = make(ys)\nlet r = f(0)\n? r\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let output = native_source_with_env(source, "closure_captured_list", &env);
        assert_eq!(stdout_of(&output), "[1, 2]\n", "{}", stderr_of(&output));
    }
}

#[test]
fn a_list_holding_a_closure_prints_and_two_closures_compare_not_equal() {
    // AZ-0066 slice 2, repair (V72-3, V72-4): the print of a list holding a
    // closure reads the descriptor of its environment; two closures of two
    // environments are not equal and a closure equals itself.
    let source = "fn make(n)\n    return x => x + n\nlet f = make(1)\nlet g = make(2)\nlet fs = [f]\n? fs\n? f == g\n? f == f\n? f in [g]\n";
    let output = closure_output(source, "closure_print_and_equality");
    let lines: Vec<&str> = output.lines().collect();
    assert_eq!(lines.len(), 4, "{output}");
    assert!(
        lines[0].starts_with("[<function") && lines[0].ends_with(">>]"),
        "{}",
        lines[0]
    );
    assert_eq!(&lines[1..], &["false", "true", "false"]);
}

/// A parameter of a lambda annotated `bool` is a `bool` of the body: the
/// payload of its box is compared with zero, as a direct function reads its
/// one-byte parameter, where it was read as one byte and a branch on it was
/// refused by the verifier of LLVM (the decision on F1 of the review of
/// TYPES-23).
#[test]
fn a_lambda_parameter_annotated_bool_is_a_bool_of_the_body() {
    for (source, tag, expected) in [
        (
            "? [true, false].map((b: bool) => b and true)\n",
            "lambda_bool_and",
            "[true, false]\n",
        ),
        (
            "? [true, false].map((b: bool) => 1 if b else 2)\n",
            "lambda_bool_conditional",
            "[1, 2]\n",
        ),
        (
            "? [true, false].map((b: bool) => b)\n",
            "lambda_bool_identity",
            "[true, false]\n",
        ),
        (
            "? [true, false].map((b: bool) => not b)\n",
            "lambda_bool_not",
            "[false, true]\n",
        ),
    ] {
        let output = native_source(source, tag);
        assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// `in` on a list and on a dict held by a module-level binding, inside a
/// function: the function reads the box with its global handle and the
/// services R33 and R37 answer for it.
#[test]
fn in_on_a_module_level_collection_inside_a_function_runs_natively() {
    let output = native_source(
        "xs = [1, 2]\nd = {\"a\": 1}\nfn has(v)\n    return v in xs\nfn key(k: str)\n    return k in d\n? has(2)\n? has(5)\n? key(\"a\")\n? key(\"b\")\n",
        "binding_in",
    );
    assert_eq!(
        stdout_of(&output),
        "true\nfalse\ntrue\nfalse\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// A store by a literal index followed by `list.sum`: the `float` stored makes
/// the sum a `float`, the `int` stored over a `float` an `int`. A `float`
/// appended under a condition that does not run still makes the sum a
/// `float`: the executable prints `3.0` where the retired interpreter prints
/// `3` (a recorded divergence: the translation decides the loop from the
/// elements it knows on every path; a service that decides at run time
/// resolves it).
#[test]
fn the_sum_follows_a_store_by_index_and_a_conditional_append() {
    for (source, tag, stdout) in [
        (
            "import list\nxs = [1, 2]\nxs[0] = 2.5\n? list.sum(xs)\n",
            "list_sum_store_float",
            "4.5\n",
        ),
        (
            "import list\nxs = [1, 2.5]\nxs[1] = 7\n? list.sum(xs)\n",
            "list_sum_store_int",
            "8\n",
        ),
        (
            "import list\nxs = [1, 2]\nn = 0\nif n > 1\n    xs.append(2.5)\n? list.sum(xs)\n",
            "list_sum_conditional_append",
            "3.0\n",
        ),
    ] {
        let output = native_source(source, tag);
        assert_eq!(stdout_of(&output), stdout, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}: {output:?}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// A file that imports a module has a function that reads one of its
/// module-level bindings: the module body gives its bindings to the
/// functions as the native entry translates it, with the imports of the
/// file. Before, the top-level `math.sqrt(16)` refused that translation of
/// the body, every function of the file that read a binding was refused, and
/// no such file compiled.
#[test]
fn a_function_of_a_file_that_imports_a_module_reads_a_module_level_binding_natively() {
    let output = native_source(
        "import math\nx = 1\nfn f()\n    return x\n? math.sqrt(16)\n? f()\n",
        "module_binding_import",
    );
    assert_eq!(stdout_of(&output), "4.0\n1\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// A function calls a lambda held by a module-level binding: the call is a
/// `dyn.call` on the box of the binding and the built-in `range` does not
/// answer. Before, the function printed `[0, 1, 2]` where the top level
/// printed `6`.
#[test]
fn a_function_calls_a_lambda_held_by_a_module_level_binding_natively() {
    let output = native_source(
        "range = x => x * 2\nfn f()\n    return range(3)\n? f()\n",
        "module_binding_function_value",
    );
    assert_eq!(stdout_of(&output), "6\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// A module-level binding named `print` wins over the print service inside a
/// function (BIND-7: `print` is lowered to the print service only when no
/// statement binds the name): a binding that holds no function is refused by
/// name, as a call of a non-function value. Before, the statement lowered to
/// the print service and printed `3`.
#[test]
fn a_module_level_binding_named_print_wins_over_the_print_service_inside_a_function() {
    source::refused_by_the_translation(
        "print = 5\nfn f()\n    print(3)\nf()\n",
        "module_binding_print",
        "a call of `print`, which is a module-level binding holding an `int`",
        3,
        5,
    );
}

/// A closure held by a module-level binding keeps its environment through a
/// collection: a function calls it after allocations that force the collector
/// to run, under the hook (a pause precedes every allocation of the run: the
/// environment moves between its creation and the calls) and without it. The
/// top level calls the closure through its local and the function through
/// the binding.
#[test]
fn a_closure_held_by_a_module_level_binding_keeps_its_environment_under_the_hook() {
    let source = "fn make(n)\n    return x => x + n\ng = make(2)\nfn churn()\n    s = \"a\" + \"b\"\n    \
                  xs = [1, 2]\n    return s\nfn f()\n    return g(1)\nchurn()\nchurn()\n? g(1)\n? \
                  f()\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let tag = if env.is_empty() {
            "module_binding_closure"
        } else {
            "module_binding_closure_hook"
        };
        let output = native_source_with_env(source, tag, &env);
        assert_eq!(stdout_of(&output), "3\n3\n", "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// A closure held by a module-level binding is registered in the global root
/// table by the store of the binding, as a list is, and its environment
/// resolves through the global handle: a function calls the closure through
/// the binding and the lifted lambda reads the value it captured through
/// that handle (R13 and R40); the print of the closure inside a function
/// reads the descriptor of its environment through it. The binding is
/// assigned a second closure: the top level and the function both answer the
/// second one; since AZ-0160 the second store takes the slot the first
/// registered, and the environment of the first closure is reclaimed by the
/// next pause (the heap scenario of `azro-runtime` binds the slot; which
/// environment a pause reclaims is not observable here). Under the hook a
/// pause precedes every allocation of the run.
#[test]
fn a_closure_held_by_a_module_level_binding_is_registered_and_called_through_its_global_handle() {
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let hook = if env.is_empty() { "" } else { "_hook" };
        for (source, name, expected) in [
            (
                "fn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    return g(1)\n? f()\n",
                "call",
                Some("3\n"),
            ),
            (
                "fn make(n)\n    return x => x + n\ng = make(2)\ng = make(3)\nfn f()\n    return g(1)\n? g(1)\n? f()\n",
                "reassigned",
                Some("4\n4\n"),
            ),
            (
                "fn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    ? g\nf()\n",
                "print",
                None,
            ),
        ] {
            let tag = format!("module_binding_closure_global_{name}{hook}");
            let output = native_source_with_env(source, &tag, &env);
            let stdout = stdout_of(&output);
            match expected {
                Some(expected) => assert_eq!(stdout, expected, "{tag}: {output:?}"),
                None => {
                    assert!(
                        stdout.starts_with("<function <lambda ") && stdout.ends_with(">>\n"),
                        "{tag}: {output:?}"
                    );
                }
            }
            assert_eq!(stderr_of(&output), "", "{tag}");
            assert_eq!(output.status.code(), Some(0), "{tag}");
        }
    }
}

/// AZ-0160 (C1 of the review VERIFY-77): the shapes through which the module
/// body stores a closure into a binding a function reads, each called from a
/// function under the hook and without it. A `let` of the result of a call, a
/// binding of each arm of an `if`, a destructuring (a closure per name), a
/// binding of a file that imports a module, and a store inside a function,
/// which binds a local of the function and leaves the binding to the module
/// body (`h` reads the binding, `f` its own local). A loop that assigns a
/// binding holding a closure is refused by the translation, and is bound by
/// the translation test; the loop of a built string is the native case of a
/// store in a loop.
#[test]
fn a_closure_stored_into_a_binding_by_each_shape_is_called_from_a_function_under_the_hook() {
    let make = "fn make(n)\n    return x => x + n\n";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let hook = if env.is_empty() { "" } else { "_hook" };
        for (name, source, expected) in [
            (
                "let_call",
                format!("{make}let g = make(2)\nfn f()\n    return g(1)\n? f()\n"),
                "3\n",
            ),
            (
                "conditional",
                format!(
                    "{make}if true\n    g = make(2)\nelse\n    g = make(3)\nfn f()\n    return g(1)\n? f()\n"
                ),
                "3\n",
            ),
            (
                "destructuring",
                format!(
                    "{make}let [g, h] = [make(2), make(3)]\nfn f()\n    return g(1) + h(1)\n? f()\n"
                ),
                "7\n",
            ),
            (
                "import",
                format!(
                    "import math\n{make}g = make(2)\nfn f()\n    return g(1)\n? math.sqrt(16)\n? f()\n"
                ),
                "4.0\n3\n",
            ),
            (
                "store_in_a_function",
                format!(
                    "{make}g = make(2)\nfn f()\n    g = make(3)\n    return g(1)\nfn h()\n    \
                     return g(1)\n? f()\n? h()\n"
                ),
                "4\n3\n",
            ),
        ] {
            let tag = format!("binding_shape_{name}{hook}");
            let output = native_source_with_env(&source, &tag, &env);
            assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
            assert_eq!(stderr_of(&output), "", "{tag}");
            assert_eq!(output.status.code(), Some(0), "{tag}");
        }
    }
}

/// AZ-0160: the value a binding is assigned takes the slot of the binding,
/// and the value it held is rooted by that slot no longer. A binding that
/// takes a value without a handle after a list (the slot is emptied and stays
/// the binding's) and a list again (it takes the slot); a second binding that
/// received the first closure keeps it when the first binding is assigned
/// another one: its own slot roots that environment, and a function reads
/// the two closures through their bindings. Under the hook and without it.
#[test]
fn a_binding_that_changes_kind_keeps_its_slot_and_another_binding_keeps_the_old_closure() {
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let hook = if env.is_empty() { "" } else { "_hook" };
        for (name, source, expected) in [
            (
                "kinds",
                "xs = [1, 2]\nfn f()\n    ? xs\nf()\nxs = 5\nf()\nxs = [3]\nf()\n",
                "[1, 2]\n5\n[3]\n",
            ),
            (
                "kept",
                "fn make(n)\n    return x => x + n\ng = make(2)\nh = g\ng = make(3)\nfn f()\n    \
                 return g(1) + h(1)\n? f()\n",
                "7\n",
            ),
        ] {
            let tag = format!("binding_slot_{name}{hook}");
            let output = native_source_with_env(source, &tag, &env);
            assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
            assert_eq!(stderr_of(&output), "", "{tag}");
            assert_eq!(output.status.code(), Some(0), "{tag}");
        }
    }
}

/// AZ-0160 (C2 of the review VERIFY-77, F81-3 from a loop): a loop of the
/// module body assigns a built string again to a binding a function reads, on
/// the smallest heap the collector serves (`AZRO_HEAP_BYTES=312k`) and under
/// the hook. Every store takes the slot the first store registered, and the
/// slot roots the string of the iteration before no longer: the pause before
/// the next allocation reclaims it, and the loop of 64 strings of 8 KiB ends
/// on a heap that holds one. Each program prints its string (`len` is the
/// service of a list alone, which refuses a string). Before, every store registered a slot of its
/// own and nothing released the first: the strings stayed rooted to the end
/// of the process, and the loop ended with the error 15 once they filled the
/// heap (a loop of a closure or of a list is refused by the translation; the
/// store of a built string is the shape through which the loop is reachable).
/// The same loop assigning a local that no function reads runs the same way:
/// the handle of a local is released before each store (AZ-0154); it prints
/// its string, `len` at the top level being outside the native entry.
#[test]
fn a_loop_that_assigns_a_module_level_binding_again_keeps_its_slot_on_the_smallest_heap() {
    let word = "azro".repeat(1024);
    let text = format!("\"{word}\" + \"{word}\"");
    let looped = format!("let i = 0\nwhile i < 64\n    s = {text}\n    i = i + 1\n");
    for (name, source, expected) in [
        (
            "binding",
            format!("s = {text}\n{looped}fn f()\n    return s\n? f()\n"),
            format!("{word}{word}\n"),
        ),
        (
            "local",
            format!("let s = {text}\n{looped}? s\n"),
            format!("{word}{word}\n"),
        ),
    ] {
        for env in [
            vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
            vec![
                ("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1"),
                ("AZRO_HEAP_BYTES", "312k"),
            ],
        ] {
            let smallest = if env.len() == 2 { "_smallest" } else { "" };
            let tag = format!("binding_loop_{name}{smallest}");
            let output = native_source_with_env(&source, &tag, &env);
            assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
            assert_eq!(stderr_of(&output), "", "{tag}");
            assert_eq!(output.status.code(), Some(0), "{tag}");
        }
    }
}

/// AZ-0154: a loop of a thousand iterations that builds a list, a closure
/// and the result of a `map` again on each iteration releases the handle of
/// the iteration before each store, so the live slots stay bounded; under
/// the hook of the collector a pause precedes every allocation and reclaims
/// the objects of the iterations before. The last values print.
#[test]
fn a_long_loop_holding_a_list_a_closure_and_a_map_result_runs_natively() {
    let source = "fn run()
    let i = 0
    while i < 1000
        let xs = [i, i]
        let add = (x) => x + i
        \
                  let g = add(1)
        let ys = xs.map(x => x + 1)
        if i == 999
            ? xs
            \
                  ? g
            ? ys
        i = i + 1
run()
";
    for env in [Vec::new(), vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]] {
        let output = native_source_with_env(source, "loop_handles_bounded", &env);
        assert_eq!(
            stdout_of(&output),
            "[999, 999]\n1000\n[1000, 1000]\n",
            "{output:?}"
        );
        assert_eq!(stderr_of(&output), "", "{output:?}");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
    }
}

/// A `mem explicit` function reads a scalar module-level binding: the box of
/// `load.global` is unboxed to the kind of the binding through R16, and the
/// function returns it. Before, the translation of the function stopped on a
/// panic: the ownership facts of its body named the binding as a local of the
/// function.
#[test]
fn a_mem_explicit_function_reads_a_scalar_module_level_binding_natively() {
    let output = native_source(
        "x = 5\nfn f() mem explicit -> int\n    return x\n? f()\n",
        "explicit_module_binding",
    );
    assert_eq!(stdout_of(&output), "5\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0161: a program per refusal of an interpolated string (the design
/// D-S, 2.6). Each is refused by the translation before anything is
/// compiled: by name, at the position the translation reports (the string,
/// or the statement that holds it). The capture refusals of a lambda are
/// reached inside `mem explicit` alone, where the string is refused first.
#[test]
fn every_refusal_of_an_interpolated_string_names_its_construct() {
    source::refused_by_the_translation(
        "fn f() mem explicit\n    ? $\"a $\"\nf()\n",
        "interp_explicit",
        "an interpolated string",
        2,
        7,
    );
    source::refused_by_the_translation(
        "? $\"${1 +}\"\n",
        "interp_parse",
        "an interpolation expression the parser refuses: '1 +'",
        1,
        3,
    );
    source::refused_by_the_translation(
        "? $\"${1 |> twice}\"\n",
        "interp_part_outside",
        "which is not a function of the file",
        1,
        3,
    );
}

/// AZ-0157: the texts R3 spells for a raised class (`<class K>`), a raised
/// instance (`<K instance>`) and a raised closure (`<function <name>>`,
/// the closure a function returns as its value); and the arm `(TUPLE,
/// TUPLE)` of the equality service, without which `(1, 2) in [(1, 2)]`
/// answers `false`: the walk falls to the arm that answers `false` for two
/// tuples. The four programs end with the status 1, 1, 1 and 0.
#[test]
fn a_raised_class_an_instance_and_a_closure_spell_the_texts_of_r3_and_a_tuple_is_in_a_list() {
    let class = "class Point\n    fn __init__(self, x)\n        self.x = x\n? \"before\"\nraise \
                 Point\n? \"after\"\n";
    let output = native_source(class, "raise_class");
    assert_eq!(stdout_of(&output), "before\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: type error: <class Point>\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1));

    let instance = "class Point\n    fn __init__(self, x)\n        self.x = x\nlet p = Point(1)\n? \
                    p.x\nraise p\n? \"after\"\n";
    let output = native_source(instance, "raise_instance");
    assert_eq!(stdout_of(&output), "1\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: type error: <Point instance>\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1));

    let closure = "fn make(n)\n    return x => x + n\nlet f = make(2)\n? f(5)\nraise f\n";
    let output = native_source(closure, "raise_closure");
    assert_eq!(stdout_of(&output), "7\n", "{output:?}");
    let stderr = stderr_of(&output);
    assert!(
        stderr.starts_with("error: type error: <function <lambda 2:") && stderr.ends_with(">>\n"),
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1));

    let output = native_source("? (1, 2) in [(1, 2)]\n", "tuple_in_list");
    assert_eq!(stdout_of(&output), "true\n", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0157: a `raise`, a `return`, a `break` and a `continue` written in
/// the body of a `finally` are refused by the native entry at the position
/// of the construct; nothing is compiled.
#[test]
fn a_signal_in_the_body_of_a_finally_is_refused_by_name() {
    for (tag, source, construct, line, column) in [
        (
            "finally_raise_native",
            "? \"a\"\ntry\n    ? 1 // 0\ncatch e\n    ? \"caught\"\nfinally\n    raise \"in \
             finally\"\n",
            "a `raise` inside the body of a `finally`",
            7,
            5,
        ),
        (
            "finally_return_native",
            "fn f()\n    try\n        ? 1 // 0\n    finally\n        return 7\nf()\n",
            "a `return` inside the body of a `finally`",
            5,
            9,
        ),
        (
            "finally_break_native",
            "while 1\n    try\n        ? \"a\"\n    finally\n        break\n",
            "a `break` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
        (
            "finally_continue_native",
            "while 1\n    try\n        ? \"a\"\n    finally\n        continue\n",
            "a `continue` inside the body of a `finally`, outside a loop of the block",
            5,
            9,
        ),
    ] {
        source::refused_by_the_translation(source, tag, construct, line, column);
    }
}

/// AZ-0175: a `try` written in a `finally` is lifted into one function and
/// called on both paths of the `try` of the `finally`. The loop runs the
/// body of the `try` with `1`, then with `0`: the `finally` runs on the
/// normal path, where the nested `try` raises and catches, and on the caught
/// path, where the clause runs then the `finally`; the outputs come in the
/// order of the paths and the program ends with the status 0. The text of
/// the caught error is the text of the error, `type error: inner` as R44
/// spells `raise "inner"`.
#[test]
fn a_try_in_a_finally_is_lifted_once_and_called_on_both_paths_natively() {
    let output = native_source(
        "? \"a\"\nfor k in [1, 0]\n    try\n        ? 1 // k\n    catch e\n        ? \
         \"caught\"\n    finally\n        try\n            raise \"inner\"\n        catch e\n            ? \
         e\n? \"end\"\n",
        "try_in_finally",
    );
    assert_eq!(
        stdout_of(&output),
        "a\n1\ntype error: inner\ncaught\ntype error: inner\nend\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0160 (C5 of the review VERIFY-81): a store of a value without a handle
/// into a module-level binding frees the value its slot rooted, seen on the
/// smallest heap the collector serves. A branch on a constant keeps one value
/// per binding rooted, the one before the store without a handle, until the
/// next store with a handle. A value built by the module body stays rooted by
/// the slot of its maker until the module body ends, so the kept value shows
/// only where that slot is released before: an instruction that runs again in
/// a loop releases the handle of its round before (AZ-0154). The loop has two
/// rounds: in the first a built string of 96,000 bytes goes from `t` into `s`
/// through the arm `then`; in the second the string is built again (the slot
/// of the maker lets the first round go) and the arm `else` stores a static
/// string into `s`, which empties the slot of `s`. A built string of 128,000
/// bytes is then asked for: with the string of the first round gone, 96,000
/// bytes are live and the heap of 312k holds it. With the branch on a constant
/// the string of the first round stays rooted in the slot: 192,000 bytes are
/// live, the heap cannot hold the string asked for, and the runtime refuses it
/// with the error 15 after one collection (AZ-0173). Before that refusal of
/// the runtime the program did not end within the limit of the harness: the
/// collector did not end its pause over a string asked for among large
/// strings alone (the dispatch 53006075245). A list asked for in its place is
/// refused at once under the mutation even before AZ-0173 where a small list
/// is kept live, but then the program without the mutation does not end
/// either (the dispatch 53008031157). A list in place of the string of the
/// loop is refused: a loop may not assign a binding that holds a boxed value
/// (RTMEM-37).
#[test]
fn a_scalar_store_to_a_module_level_binding_frees_the_string_of_its_slot() {
    let text = |byte: char, len: usize| std::iter::repeat_n(byte, len).collect::<String>();
    let (c, d) = (text('c', 48_000), text('d', 48_000));
    let (e, f) = (text('e', 64_000), text('f', 64_000));
    let source = format!(
        "s = \"x\"\nlet i = 0\nwhile i < 2\n    t = \"{c}\" + \"{d}\"\n    if i == 0\n        \
         s = t\n    else\n        s = \"y\"\n    i = i + 1\nu = \"{e}\" + \"{f}\"\nfn f()\n    \
         ? s\nf()\n"
    );
    let output = native_source_with_env(
        &source,
        "binding_scalar_frees_the_slot",
        &[("AZRO_HEAP_BYTES", "312k")],
    );
    assert_eq!(stdout_of(&output), "y\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0177 (the decision (528)): a module that builds and drops a few
/// values in a row runs on the smallest heap the collector serves
/// (`AZRO_HEAP_BYTES=312k`). Each list of 4,000 zeros (96,000 bytes) is
/// bound, then dropped by the scalar stored into its binding. The store of
/// the built list releases the slot of its maker once the binding roots the
/// value, so each list dropped is reclaimed by the pause the next one asks
/// for, and a function prints the sum of the four bindings, `0`. Before,
/// every slot of a maker kept its handle to the exit of the module body:
/// three lists filled the heap and the runtime refused the fourth with the
/// error 15 (AZ-0173). Four lists bound before any is dropped do not fit
/// the heap while the four bindings hold them; the build and the drop
/// alternate. Under the hook of the collector and without it.
#[test]
fn a_module_that_builds_and_drops_a_few_values_in_a_row_runs_on_the_smallest_heap() {
    let zeros = std::iter::repeat_n("0, ", 3_999)
        .chain(std::iter::once("0"))
        .collect::<String>();
    let mut source = String::new();
    for name in ["xs0", "xs1", "xs2", "xs3"] {
        source.push_str(&format!("{name} = [{zeros}]\n{name} = 0\n"));
    }
    source.push_str("fn f()\n    return xs0 + xs1 + xs2 + xs3\n? f()\n");
    for env in [
        vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
        vec![
            ("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1"),
            ("AZRO_HEAP_BYTES", "312k"),
        ],
    ] {
        let smallest = if env.len() == 2 { "_smallest" } else { "" };
        let tag = format!("binding_release_build_drop{smallest}");
        let output = native_source_with_env(&source, &tag, &env);
        assert_eq!(stdout_of(&output), "0\n", "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// AZ-0182: a lambda written in a `finally` is lifted into one function, and
/// each path of the `try` of the `finally` builds its own closure of that
/// function from the local it binds. The loop calls `step` with `1` (the
/// normal path, where `x` is 7), then with `0` (the caught path, where the
/// clause gives `x` the value 2): the mapped list shows the capture of each
/// path, the outputs come in the order of the paths and the program ends
/// with the status 0.
#[test]
fn a_lambda_in_a_finally_is_lifted_once_and_closed_over_on_both_paths_natively() {
    let output = native_source(
        "fn step(k)\n    if k == 1\n        let x = 7\n    else\n        let x = 1\n    try\n        ? 1 \
         // k\n    catch e\n        ? \"caught\"\n        x = 2\n    finally\n        ? [3].map(m => m + \
         x)\n    ? x\n? \"a\"\nfor k in [1, 0]\n    step(k)\n? \"end\"\n",
        "lambda_in_finally",
    );
    assert_eq!(
        stdout_of(&output),
        "a\n1\n[10]\n7\ncaught\n[5]\n2\nend\n",
        "{output:?}"
    );
}

/// AZ-0168 (the decision (529)): a nested function that captures is returned
/// by its function; two calls give two function values of two environments,
/// called after the frames that built them ended, through `fn.closure`,
/// R39, R40 and R13 as a lambda's. `2`, `101` and `105` against the run of
/// the dispatch 53022762195.
#[test]
fn two_closures_of_a_nested_function_returned_by_its_function_run_natively() {
    let output = native_source(
        "fn make_adder(n)\n    fn add(x)\n        return x + n\n    return add\n\
         let a = make_adder(1)\nlet b = make_adder(100)\n? a(1)\n? b(1)\n? a(2) + b(2)\n",
        "nested_returned_two_closures",
    );
    assert_eq!(stdout_of(&output), "2\n101\n105\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0168: the environment of a nested function lives on the managed heap
/// as long as the function value does. A closure bound at the top level
/// survives the collections the allocation of 200,000 lists runs, and the
/// value it captured is the one of the definition: `7`, against the run of
/// the dispatch 53022762195.
#[test]
fn the_environment_of_a_nested_function_survives_the_collections_of_a_heavy_allocation() {
    let output = native_source(
        "fn make(n)\n    fn get()\n        return n\n    return get\nlet g = make(7)\n\
         i = 0\nwhile i < 200000\n    xs = [i, i + 1]\n    i += 1\n? g()\n",
        "nested_environment_survives_collections",
    );
    assert_eq!(stdout_of(&output), "7\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0168: a nested function of a method captures `self`, the instance the
/// method receives, as a lambda does, and reads a field of the instance
/// through R49 inside the lifted function: `10`, against the run of the job
/// `llvm-feature` of 53024643429.
#[test]
fn a_nested_function_of_a_method_captures_self_and_reads_a_field() {
    let output = native_source(
        "class Box\n    fn __init__(self)\n        self.n = 5\n    fn get(self)\n        fn twice()\n            return self.n * 2\n        return twice()\nlet b = Box()\n? b.get()\n",
        "nested_captures_self_in_a_method",
    );
    assert_eq!(stdout_of(&output), "10\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0168: a nested function defined in the body of a loop captures where
/// each iteration stands (three iterations print `13`, `12` and `11`), and
/// a nested function defined in both arms of an `if` is one of two function
/// values at the merge, the block parameter of the merge typed `function`
/// (`1`, `2`); against the run of the dispatch 53022762195.
#[test]
fn a_nested_function_in_a_loop_and_in_the_two_arms_of_an_if_run_natively() {
    let output = native_source(
        "fn outer(n)\n    while n > 0\n        fn inner(x)\n            return x + n\n        ? inner(10)\n        n -= 1\nfn pick(c)\n    if c\n        fn inner()\n            return 1\n    else\n        fn inner()\n            return 2\n    return inner()\nouter(3)\n? pick(1)\n? pick(0)\n",
        "nested_in_a_loop_and_in_two_arms",
    );
    assert_eq!(stdout_of(&output), "13\n12\n11\n1\n2\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0167 with AZ-0168: a nested function with a default value binds the
/// calls through its value: the default is evaluated at each call, with the
/// capture it reads, and a keyword argument binds by name.
#[test]
fn a_nested_function_with_a_default_value_binds_its_calls_natively() {
    let output = native_source(
        "fn outer(n)\n    fn inner(y = n + 1)\n        return y\n    return inner() + \
         inner(y = 2)\n? outer(1)\nfn plain()\n    fn pick(y = 1)\n        return y\n    \
         return pick() + pick(y = 5)\n? plain()\n",
        "nested_default",
    );
    assert_eq!(
        stdout_of(&output),
        "4\n6\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0));
}

/// AZ-0185: a function value captured in an environment is read back as
/// `function`, so a nested function calls a sibling nested function and a
/// lambda calls the function value it captures. `outer(2)` binds `b`, whose
/// sibling `a` adds `n`: `b(3)` is `(3 + 2) * 2`. `twice` calls the `add` it
/// captures twice on `1`.
#[test]
fn a_nested_function_calls_its_sibling_and_a_lambda_calls_what_it_captures_natively() {
    let output = native_source(
        "fn outer(n)\n    fn a(x)\n        return x + n\n    fn b(x)\n        return a(x) * 2\n    \
         return b\nlet b = outer(2)\n? b(3)\n",
        "captured_function_nested",
    );
    assert_eq!(stdout_of(&output), "10\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let output = native_source(
        "fn f()\n    let add = x => x + 1\n    let twice = y => add(y) + add(y)\n    return \
         twice(1)\n? f()\n",
        "captured_function_lambda",
    );
    assert_eq!(stdout_of(&output), "4\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0171: the five methods of a string run natively. A binding typed
/// `str`, a parameter annotated `str`, a slice, a concatenation and an
/// interpolation are receivers; `upper` maps the case of every scalar value
/// (`ß` to `SS`); `find` counts scalar values (`"héllo".find("l")` is 2)
/// and answers -1 for an absent part; `contains` answers `false` then;
/// `split` answers the empty parts at a separator at each end and alone, and
/// the whole string for a separator absent; its list is read by `len`, by an
/// index and by a `for`.
#[test]
fn the_methods_of_a_string_run_natively() {
    let output = native_source(
        "s = \"héllo\"\n? s.upper()\n? s.find(\"l\")\n? s.find(\"z\")\n? s.contains(\"llo\")\n\
         ? s.contains(\"z\")\n?\"straße\".upper()\n?\"a,b,c\".split(\",\")\n? \",\".split(\",\")\n\
         ?\"a,\".split(\",\")\n?\"abc\".split(\",\")\n?\"\".split(\",\")\n?\"a,,b\".split(\",\")\n\
         parts = \"a,b\".split(\",\")\n? len(parts)\n? parts[0]\n? parts[1]\n\
         for p in parts\n    ? p\n? (\"a\" + \"bc\").upper()\n? (\"x\" * 2).repeat(2)\n\
         name = \"ab\"\n? $\"x$name\".contains(\"b\")\n\
         fn shout(s: str)\n    ? s.upper()\n    ? s.find(\"b\")\n    ? s.repeat(2)\nshout(\"ab\")\n",
        "string_methods_native",
    );
    assert_eq!(
        stdout_of(&output),
        "HÉLLO\n2\n-1\ntrue\nfalse\nSTRASSE\n['a', 'b', 'c']\n['', '']\n['a', '']\n['abc']\n['']\n\
         ['a', '', 'b']\n2\na\nb\na\nb\nABC\nxxxx\ntrue\nAB\n1\nabab\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0171: the limits are the error 13 before anything is built. A string
/// of 5,000,001 sharp s maps to 10,000,002 scalar values, over the limit of
/// `upper`; 1,000,001 commas give 1,000,002 parts, over the limit of a list
/// for `split`. The program prints its first line, then stops with the
/// recorded text of each.
#[test]
fn the_limits_of_upper_and_split_stop_the_program_with_the_size_limit() {
    let output = native_source(
        "? \"abc\".upper()\n?\"ß\".repeat(5_000_001).upper()\n",
        "string_methods_upper_limit",
    );
    assert_eq!(stdout_of(&output), "ABC\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: size limit exceeded: 10000000\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let output = native_source(
        "? \"abc\".upper()\n?\",\".repeat(1_000_001).split(\",\")\n",
        "string_methods_split_limit",
    );
    assert_eq!(stdout_of(&output), "ABC\n", "{output:?}");
    assert_eq!(
        stderr_of(&output),
        "error: size limit exceeded: 1000000\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
}

/// AZ-0184 (the decision (539)): a module body that prints four lists of
/// 4,000 zeros one after the other runs on the smallest heap the collector
/// serves (`AZRO_HEAP_BYTES=312k`). Each list is a temporary, a value no name
/// holds: its handle is released at the end of the statement that printed it,
/// so one list at a time fills the heap. Before, every slot of a maker kept
/// its handle to the exit of the module body: three lists filled the heap and
/// the runtime refused the fourth with the error 15 (AZ-0173). Under the
/// hook of the collector, and on the smallest heap under it.
#[test]
fn the_temporaries_of_a_module_body_run_on_the_smallest_heap() {
    let zeros = std::iter::repeat_n("0, ", 3_999)
        .chain(std::iter::once("0"))
        .collect::<String>();
    let source = format!("? [{zeros}]\n").repeat(4);
    let expected = format!("[{zeros}]\n").repeat(4);
    for env in [
        vec![("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
        vec![
            ("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1"),
            ("AZRO_HEAP_BYTES", "312k"),
        ],
    ] {
        let smallest = if env.len() == 2 { "_smallest" } else { "" };
        let tag = format!("temporary_release_print{smallest}");
        let output = native_source_with_env(&source, &tag, &env);
        assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
        assert_eq!(stderr_of(&output), "", "{tag}");
        assert_eq!(output.status.code(), Some(0), "{tag}");
    }
}

/// A function annotated `-> str` returns the `str` its `return` gives, and
/// its callers read its result as a `str`: the literal prints, then crosses
/// into the `str` parameter of another.
#[test]
fn a_function_annotated_str_returns_a_string_and_its_callers_read_a_str_natively() {
    let output = native_source(
        "fn greet() -> str\n    return \"Hello\"\nfn shout(g: str) -> str\n    return g\n? greet()\n? shout(greet())\n",
        "return_type_str",
    );
    assert_eq!(stdout_of(&output), "Hello\nHello\n", "{output:?}");
}

/// AZ-0200: `len` and the index of a `str` parameter captured by a lambda
/// read the box of the environment, a string: the string forms run natively.
#[test]
fn len_and_the_index_of_a_str_captured_by_a_lambda_run_natively() {
    let output = native_source(
        "fn outer(s: str)\n    size = () => len(s)\n    first = () => s[0]\n    ? size()\n    ? first()\nouter(\"ab\")\n",
        "captured_str_len_index",
    );
    assert_eq!(stdout_of(&output), "2\na\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0200, AZ-0359: a `dynamic` that is a list on one path takes a string
/// kind test on the merge, `str.len` on the string arm and `list.len` on the
/// other arm; before AZ-0359 the translation refused it by name.
#[test]
fn a_len_of_a_mixed_join_lowers_to_a_kind_test_with_both_services() {
    let options = source::options("mixed_join_len");
    let compiled = compile_source(
        "fn f(c)\n    if c\n        x = \"ab\"\n    else\n        x = [1, 2]\n    ? len(x)\nf(1)\n",
        "mixed_join_len",
        &options,
    )
    .expect("since AZ-0359 the program compiles: the kind test decides at run time");
    let text = &compiled.ir_before;
    assert!(
        text.contains("call i32 @azro_str_len("),
        "the string arm: {text}"
    );
    assert!(
        text.contains("call i32 @azro_list_len("),
        "the other arm: {text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A function annotated `-> str` returns an interpolation: the string box
/// crosses the function boundary as the result of the function (AZ-0199),
/// and the caller prints it.
#[test]
fn a_computed_string_is_returned_by_a_str_function_natively() {
    let output = native_source(
        "fn greet(name: str) -> str\n    return$\"Hello, $name\"\n? greet(\"Ann\")\n",
        "return_type_str_computed",
    );
    assert_eq!(stdout_of(&output), "Hello, Ann\n", "{output:?}");
}
/// A module-level string read in functions (AZ-0203): the plan proves the
/// box the binding holds from the stores of the module, so a function
/// concatenates it, compares it, gives it to a `str` parameter and returns
/// it from a `-> str` function.
#[test]
fn a_module_level_string_read_in_functions_prints_natively() {
    let output = native_source(
        "s = \"abc\"\nfn show(x: str)\n    ? x\nfn read() -> str\n    return s\nfn concat()\n    \
         ? s + \"d\"\nfn same()\n    ? s == \"abc\"\nfn given()\n    show(s)\nconcat()\nsame()\n\
         given()\n? read()\n",
        "string_slot_in_functions",
    );
    assert_eq!(stdout_of(&output), "abcd\ntrue\nabc\nabc\n", "{output:?}");
}

/// AZ-0209: `==` and `!=` on two `bool`s run natively, as the language
/// compares them: two literals, the result of a comparison, a binding and
/// the `bool` a call answers.
#[test]
fn two_bools_compare_natively() {
    let output = native_source(
        "? true == true\n? true != false\n? (1 < 2) == true\nflag = false\n? flag == false\n\
         ? flag != flag\nfn answer()\n    return true\n? answer() == true\n",
        "bool_equality_native",
    );
    assert_eq!(
        stdout_of(&output),
        "true\ntrue\ntrue\ntrue\nfalse\ntrue\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169 (the decision (566)): a `match` on a `str` parameter compares
/// through `seq`, two `str` values: `first`, `second`, `other`.
#[test]
fn a_match_on_a_str_subject_runs_natively() {
    let output = native_source(
        r#"fn name(s: str)
    match s:
        "a":
            return "first"
        "b":
            return "second"
        else:
            return "other"
? name("a")
? name("b")
? name("z")
"#,
        "match_str_subject",
    );
    assert_eq!(stdout_of(&output), "first\nsecond\nother\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: `else` is optional — a subject no arm equals leaves the
/// statement with nothing done — and the first equal arm runs alone. The
/// function returns nothing: each call prints `null`, as `fn_return` records.
#[test]
fn a_match_without_else_and_its_first_equal_arm_run_natively() {
    let output = native_source(
        r#"fn f(n)
    match n:
        1:
            ? "first one"
        1:
            ? "second one"
        2:
            ? "two"
    ? "after"
?f(1)
?f(3)
"#,
        "match_without_else",
    );
    assert_eq!(
        stdout_of(&output),
        "first one\nafter\nnull\nafter\nnull\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: the subject is evaluated once — `tick` prints once per
/// statement, whatever the arm that runs; `f` and `tick` return nothing, so
/// each call prints `null`.
#[test]
fn a_call_subject_of_a_match_is_evaluated_once() {
    let output = native_source(
        r#"fn tick(n)
    ? "tick"
    return n
fn f(n)
    match tick(n):
        1:
            ? "one"
        2:
            ? "two"
?f(1)
?f(2)
?f(9)
"#,
        "match_call_subject_once",
    );
    assert_eq!(
        stdout_of(&output),
        "tick\none\nnull\ntick\ntwo\nnull\ntick\nnull\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: `continue` and `break` in an arm leave the loop as in the arm
/// of an `if`: `i` is `1` when the first arm runs, the second breaks; `f`
/// returns nothing, so its call prints `null`.
#[test]
fn continue_and_break_in_an_arm_of_a_match_run_natively() {
    let output = native_source(
        r#"fn f(n)
    let i = 0
    while i < n
        match i:
            1:
                i += 1
                continue
            2:
                break
            else:
                ? i
        i += 1
    ? "done"
?f(4)
"#,
        "match_continue_break",
    );
    assert_eq!(stdout_of(&output), "0\ndone\nnull\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: an element of a list is unboxed to the type of the literal
/// before the comparison (R16 checks its kind): `two`, `other`; `f` returns
/// nothing, so each call prints `null`.
#[test]
fn a_match_on_an_element_of_a_list_runs_natively() {
    let output = native_source(
        r#"fn f(i)
    let xs = [1, 2, 3]
    match xs[i]:
        2:
            ? "two"
        else:
            ? "other"
?f(1)
?f(0)
"#,
        "match_element_subject",
    );
    assert_eq!(stdout_of(&output), "two\nnull\nother\nnull\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: a negative literal is a constant and a float literal beside an
/// `int` subject compares as a float: `minus one`, `other`, `other`; `f`
/// returns nothing, so each call prints `null`.
#[test]
fn a_negative_and_a_float_literal_of_a_match_run_natively() {
    let output = native_source(
        r#"fn f(n)
    match n:
        -1:
            ? "minus one"
        1.5:
            ? "one and a half"
        else:
            ? "other"
?f(-1)
?f(2)
?f(1)
"#,
        "match_negative_float",
    );
    assert_eq!(
        stdout_of(&output),
        "minus one\nnull\nother\nnull\nother\nnull\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0169: a built string beside a `str` literal compares through R22:
/// `both`, `other`.
#[test]
fn a_match_on_a_built_string_runs_natively() {
    let output = native_source(
        r#"fn name(a: str, b: str)
    let s = a + b
    match s:
        "ab":
            return "both"
        else:
            return "other"
? name("a", "b")
? name("x", "y")
"#,
        "match_built_string",
    );
    assert_eq!(stdout_of(&output), "both\nother\n", "{output:?}");
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0213: the truthiness of a `str` runs natively: `not ""` prints `true`
/// (the recording of the corpus case `syntax_logical_operator_values`) and
/// `not "a"` prints `false`; `and` and `or` return one of their operands; a
/// `str` that crosses a function boundary or a block edge keeps its
/// truthiness: its box reads its length through R54 on the row of
/// `str.len`.
#[test]
fn the_truthiness_of_a_str_runs_natively() {
    let output = native_source(
        r#"fn f(s: str)
    return not s
? not ""
? not "a"
? "" or "x"
? "a" and "b"
? "" and 1
? f("")
? f("ab")
fn chosen(c)
    if c
        t = ""
    else
        t = "x"
    ? not t
chosen(1)
chosen(0)
"#,
        "str_truthy",
    );
    assert_eq!(
        stdout_of(&output),
        "true\nfalse\nx\nb\n\ntrue\nfalse\ntrue\nfalse\n",
        "{output:?}"
    );
    assert_eq!(stderr_of(&output), "", "{output:?}");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// AZ-0213: a built string (a concatenation, an interpolation with a part)
/// and a `float` stay refused by name as a condition, and nothing is
/// compiled.
#[test]
fn a_built_string_and_a_float_stay_refused_as_a_condition() {
    for (source, head) in [
        ("? not \"\" + \"a\"\n", "a condition that is a boxed value"),
        (
            "fn f(n)\n    if $\"a $n\"\n        ? 1\nf(1)\n",
            "a condition that is a boxed value",
        ),
        ("? not 1.0\n", "a condition that is a `float`"),
    ] {
        let error = compile_source(
            source,
            "str_condition_refused",
            &source::options("str_condition_refused"),
        )
        .expect_err("the program is refused by the translation");
        let azro_codegen::SourceError::Translate(diagnostics) = &error else {
            panic!("refused by another stage: {error}");
        };
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.starts_with(head)),
            "{diagnostics:?}"
        );
    }
}
