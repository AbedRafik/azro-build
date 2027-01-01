//! The native entry from source text, without LLVM (slice R1): the
//! translation of the cases of the corpus into the Typed IR, its verifier and
//! the refusals of the translation.

use std::path::{Path, PathBuf};

use azro_codegen::{CompileOptions, Optimization, SourceError, compile_source};

use super::corpus_dir;

/// The L0 cases the native entry compiles from source (the explicit domain
/// since AZ-0145, slice 1b).
pub const ACCEPTED: &[&str] = &[
    // The null value in the native subset (AZ-0170): `??` is a null test.
    "syntax_null_coalesce",
    // The annotations of a `let`: `string`, and `int?` at the top level (AZ-0216).
    "syntax_type_annotations",
    "bindings_assign",
    "fn_define_call",
    "fn_recursion_depth_200",
    "fn_recursion_factorial",
    "fn_return",
    "if_elif_else",
    "if_returns_from_function",
    "int_arith_add_sub_mul",
    "int_comparisons",
    "int_div_by_zero",
    "int_floor_division",
    "int_limits",
    "int_literals",
    "int_min_floor_div_by_minus_one",
    "int_min_mod_by_minus_one",
    "int_min_true_div_by_minus_one",
    "int_mod_by_zero",
    "int_modulo",
    "int_negative_values",
    "int_true_div_by_zero",
    "int_true_division",
    "int_wrap_add",
    "int_wrap_mul",
    "int_wrap_sub",
    "logic_and_or_not",
    "logic_short_circuit",
    "logic_values",
    "mem_explicit_probe",
    "syntax_bitwise_operators",
    // A lambda with a default value and the call that omits the argument
    // (AZ-0167).
    "syntax_lambda",
    // The class (AZ-0158).
    "syntax_class",
    // Inheritance with an interpolated string in a method (AZ-0161).
    "syntax_inheritance",
    "syntax_conditional_expression",
    "syntax_import",
    "syntax_power",
    "syntax_augmented_assignment",
    "syntax_membership_and_identity",
    "syntax_first_class_functions",
    "syntax_closure",
    "syntax_repeat",
    "syntax_unless",
    "syntax_until",
    "while_break_continue",
    "while_loop",
    // The bare right side of a pipeline (AZ-0166).
    "syntax_pipeline",
    // A function defined inside a function (AZ-0168).
    "syntax_nested_functions",
    // A `match` statement with literal arms (AZ-0169).
    "syntax_match_literal",
    // `and`, `or` and `not` on a `str` take its truthiness (AZ-0213): `x`,
    // `2`, `d`, `true` against the recording.
    "syntax_logical_operator_values",
    // The three forms of a `match` (AZ-0217): a guard on an arm, several
    // patterns in an arm and the wildcard, against recordings written from
    // the rule of the reference.
    "syntax_match_guard",
    "syntax_match_or_pattern",
    "syntax_match_wildcard",
    "syntax_match_wildcard_guard",
];

/// The L1 cases the native entry compiles from source (slice R1d: the
/// floats; slice R1e: the strings compared and printed); [`dir_of`] reads them from `L1`.
pub const ACCEPTED_L1: &[&str] = &[
    // The null value in the native subset (AZ-0170): the literal and `is null`;
    // the equality of two nulls through R35, the recorded type error (AZ-0212).
    "null_value",
    "null_eq_type_error",
    "float_arithmetic",
    "float_div_by_zero",
    "float_infinity",
    "float_int_comparisons",
    "float_literals",
    "float_nan_comparisons",
    // The loop over a dict and the built-in conversions (AZ-0165).
    "for_dict",
    // The code point of the first scalar value of a string (AZ-0325).
    "string_escape_forms",
    // The string of a code point and the hexadecimal of an int (AZ-0342).
    "builtin_chr_hex",
    "syntax_type_and_conversion",
    "string_comparisons",
    "string_literals",
    "syntax_string_escapes",
    "lists",
    "tuples",
    "tuple_eq_type_error",
    "tuple_index_out_of_range",
    "tuple_membership",
    "for_tuple",
    "lists_equality",
    "list_append",
    "for_list",
    "list_argument",
    "list_return",
    "list_return_chain",
    "list_return_owned",
    "list_return_received",
    "list_return_branch",
    "list_return_element",
    "list_return_loop",
    "list_return_error",
    "list_index_out_of_range",
    "list_index_type_error",
    "list_element_type_error",
    "syntax_multiline_brackets",
    "dicts",
    "dict_missing_key",
    "dict_multi_key_lookups",
    "syntax_dict_attribute_access",
    "dict_argument",
    "dict_return",
    "dict_return_owned",
    "dict_unhashable_key",
    "dict_key_type_error",
    "list_method_map",
    "list_method_filter",
    "list_method_map_error",
    "list_method_identity",
    "list_method_filter_identity",
    "function_value_print",
    "function_value_print_nested",
    "list_map",
    "list_filter",
    "list_map_not_callable",
    "list_map_callee_error",
    "list_filter_predicate_error",
    "syntax_list_append",
    // The range and its loops (AZ-0066).
    "range_literal",
    "range_literal_empty",
    "range_literal_max_int",
    "range_literal_size_limit",
    "range_literal_type_error",
    "for_range",
    "syntax_range_step",
    // The slice of a list (AZ-0066).
    "slice_list",
    "slice_empty",
    "slice_bound_type_error",
    // The destructuring assignment (AZ-0156).
    "syntax_destructure_list",
    "syntax_destructure_dict",
    "syntax_rest_destructure",
    // The error text (AZ-0157).
    "syntax_raise_try_finally",
    "try_catch_runtime_error",
    "try_catch_uncaught_error",
    // The interpolated string (AZ-0161).
    "string_interpolation",
    // The services of a string (AZ-0164), and its loop: in a function since
    // AZ-0164, at the top level of a file since AZ-0178.
    "string_concat_repeat",
    "string_index",
    "slice_string",
    "syntax_multiline_string",
    "for_string",
    // A step of zero: the first case that prints before a recorded error
    // (AZ-0155).
    "slice_step_zero",
    // The rule of a step of zero for a string, the rule of a list (AZ-0180).
    "slice_string_step_zero",
    // A nested function that mutates the list its enclosing function holds
    // (AZ-0186): the state shared with a nested function lives in a list.
    "fn_closure_counter",
    // The five methods of a string value (AZ-0171).
    "syntax_string_methods",
    // The equality of two `bool`s (AZ-0209): the reason `EQ_ON_BOOL` left the
    // inventory with its last case.
    "booleans",
    // A default value and keyword arguments on parameters annotated `str`
    // (AZ-0167; AZ-0194: a parameter without annotation is typed `int` by
    // D0025, which refused the case).
    "syntax_fn_default_and_named_arguments",
    // A default through a callee the translation cannot name: the call is
    // admitted and R13 refuses the missing argument at run time (AZ-0193).
    "default_value_unnamed_callee",
    // `len` and the index on a value typed `dynamic` that holds a string at
    // run time: a join of two string boxes, a `str` parameter captured by a
    // lambda and by a nested function (AZ-0200).
    "len_index_captured_string",
    // A function annotated `-> str` returns an interpolation: the string box
    // crosses the boundary as the result of the function (AZ-0199).
    "fn_str_result_interpolation",
    // A module-level binding that holds a string is a string to every
    // function (AZ-0201): `len`, the index, the slice, the methods and the
    // loop take the string forms on the box of the binding a function reads.
    "string_module_binding",
    // A module-level string in functions: a concatenation, a comparison, a `str`
    // parameter and a `return` of a `-> str` function (AZ-0203).
    "string_module_binding_functions",
    // A string the module body built, bound at the top level, is a string to
    // every function (AZ-0204): the concatenation, the repetition and the
    // interpolation are published by the module body.
    "string_module_built_binding",
    "nullable_narrowing",
    "nullable_result",
    "nullable_default",
];

/// One refused case per category of refusal of `corpus_inventory.rs`, and a
/// text its refusal names (empty when the construct is any one of the case).
pub const REFUSED: &[(&str, &str)] = &[
    ("fn_arity_error", "which takes"),
    ("fn_call_undefined", "which is not a function of the file"),
    ("int_add_type_error", "on a `str`"),
    (
        "int_hex_prefix_is_not_a_literal",
        "which is neither a parameter nor a local",
    ),
    ("syntax_async_await", "`async`"),
    ("fn_defined_after_binding", "is defined after a binding of"),
];

/// The directory of the corpus holding `case`: `L1` for a case of
/// [`ACCEPTED_L1`], `L0` otherwise.
pub fn dir_of(case: &str) -> PathBuf {
    match ACCEPTED_L1.contains(&case) {
        true => corpus_dir().with_file_name("L1"),
        false => corpus_dir(),
    }
}

pub fn source_of(case: &str) -> String {
    std::fs::read_to_string(dir_of(case).join(format!("{case}.az")))
        .unwrap_or_else(|error| panic!("{case}: {error}"))
}

/// The directory of the artifacts of `case`, under
/// `<target>/<profile>/azro-source/`.
pub fn out_dir(case: &str) -> PathBuf {
    let dir = std::env::current_exe()
        .expect("the executable")
        .ancestors()
        .nth(2)
        .expect("the profile directory")
        .join("azro-source")
        .join(case);
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

pub fn options(case: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::Default,
        out_dir: out_dir(case),
        stem: "program".to_owned(),
        target_triple: None,
    }
}

/// The Typed IR `case` translates to.
pub fn translated(
    case: &str,
) -> Result<azro_ir::Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    let source = source_of(case);
    let module = azro_parser::parse(&source).unwrap_or_else(|error| panic!("{case}: {error}"));
    azro_verify_pipeline::translate_module(&module, case, &source)
}

/// The case is refused by the translation: the diagnostic names `construct`
/// and a position, and nothing is compiled.
pub fn refusal(case: &str, construct: &str) {
    let error =
        compile_source(&source_of(case), case, &options(case)).expect_err("the case is refused");
    let SourceError::Translate(diagnostics) = &error else {
        panic!("{case}: expected a translation refusal, got {error}");
    };
    let first = &diagnostics[0];
    assert!(
        first.message.contains(construct),
        "{case}: {:?} does not name {construct:?}",
        first.message
    );
    assert!(first.line >= 1 && first.column >= 1, "{case}: no position");
    let produced = std::fs::read_dir(out_dir(case))
        .map(|entries| entries.count())
        .unwrap_or(0);
    assert_eq!(produced, 0, "{case}: files were produced");
}

/// The files the compilation of `tag` produced under its directory of
/// artifacts.
fn produced(tag: &str) -> usize {
    std::fs::read_dir(out_dir(tag))
        .map(|entries| entries.count())
        .unwrap_or(0)
}

/// The case `name` of `dir` is refused by the native entry before LLVM: its
/// error. A case that is not refused, or that produced a file, fails.
pub fn refused(dir: &Path, name: &str) -> SourceError {
    let source = std::fs::read_to_string(dir.join(format!("{name}.az")))
        .unwrap_or_else(|error| panic!("{name}: {error}"));
    let error = compile_source(&source, name, &options(name)).expect_err("the case is refused");
    assert!(
        matches!(error, SourceError::Parse(_) | SourceError::Translate(_)),
        "{name}: not refused before LLVM: {error}"
    );
    assert_eq!(produced(name), 0, "{name}: files were produced");
    error
}

/// The program `source`, named `tag`, is refused by the translation: its
/// first diagnostic names `construct` at `line` and `column` (from 1), and
/// nothing is produced.
pub fn refused_by_the_translation(
    source: &str,
    tag: &str,
    construct: &str,
    line: u32,
    column: u32,
) {
    let error = compile_source(source, tag, &options(tag)).expect_err("the program is refused");
    let SourceError::Translate(diagnostics) = &error else {
        panic!("{tag}: expected a refusal of the translation, got {error}");
    };
    let first = &diagnostics[0];
    assert!(
        first.message.contains(construct) && first.line == line && first.column == column,
        "{tag}: {}:{}: {} does not name {construct:?} at {line}:{column}",
        first.line,
        first.column,
        first.message
    );
    assert_eq!(produced(tag), 0, "{tag}: files were produced");
}

/// The program `source`, named `tag`, is refused by the lexer or the parser,
/// before the translation: its message names `construct` and the position
/// `line`:`column` (from 1), and nothing is produced.
pub fn refused_by_the_parser(source: &str, tag: &str, construct: &str, line: u32, column: u32) {
    let error = compile_source(source, tag, &options(tag)).expect_err("the program is refused");
    let SourceError::Parse(message) = &error else {
        panic!("{tag}: expected a refusal of the lexer or the parser, got {error}");
    };
    assert!(
        message.contains(construct) && message.contains(&format!("{line}:{column}: ")),
        "{tag}: {message:?} does not name {construct:?} at {line}:{column}"
    );
    assert_eq!(produced(tag), 0, "{tag}: files were produced");
}

/// A `for` loop over an iterable the gate of the top level refuses is refused
/// with its construct and its position: a concatenation here, a string that
/// is not a literal. Over a string literal (AZ-0164 in a function, AZ-0178 at
/// the top level), a list, a tuple, a range (AZ-0099 slice 4c, AZ-0066) or a
/// dict (AZ-0165) the loop translates.
pub fn for_loop_is_refused() {
    refused_by_the_translation(
        "i = 0\nfor x in \"a\" + \"b\"\n    ? x\n",
        "for_loop",
        "`for` loop",
        2,
        1,
    );
}

/// A syntax error is refused by the parser, before any translation.
pub fn syntax_error_is_refused_by_the_parser() {
    let error =
        compile_source("? 1 +\n", "syntax", &options("syntax")).expect_err("the text is refused");
    assert!(matches!(error, SourceError::Parse(_)), "{error}");
    let error = compile_source("? 9223372036854775808\n", "range", &options("range"))
        .expect_err("the literal is refused");
    assert!(matches!(error, SourceError::Parse(_)), "{error}");
}
