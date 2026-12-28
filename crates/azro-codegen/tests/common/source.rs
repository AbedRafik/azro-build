//! The native entry from source text, without LLVM (slice R1): the
//! translation of the cases of the corpus into the Typed IR, its verifier and
//! the refusals of the translation.

use std::path::PathBuf;

use azro_codegen::{CompileOptions, Optimization, SourceError, compile_source};

use super::corpus_dir;

/// The L0 cases the native entry compiles from source.
pub const ACCEPTED: &[&str] = &[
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
    "syntax_bitwise_operators",
    "syntax_conditional_expression",
    "syntax_power",
    "syntax_repeat",
    "syntax_unless",
    "syntax_until",
    "while_break_continue",
    "while_loop",
];

/// The L1 cases the native entry compiles from source (slice R1d: the
/// floats; slice R1e: the strings compared and printed); [`dir_of`] reads them from `L1`.
pub const ACCEPTED_L1: &[&str] = &[
    "float_arithmetic",
    "float_div_by_zero",
    "float_infinity",
    "float_int_comparisons",
    "float_literals",
    "float_nan_comparisons",
    "string_comparisons",
    "string_literals",
    "syntax_string_escapes",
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
    ("syntax_augmented_assignment", "concatenation of strings"),
    ("syntax_class", "a class"),
    ("syntax_import", "an import"),
    ("syntax_lambda", ""),
    ("syntax_match_literal", "`match`"),
    ("syntax_nested_functions", "a nested function definition"),
    (
        "syntax_type_annotations",
        "a type annotation other than `int`",
    ),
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

/// A `for` loop, outside the file-level fragment, is refused with its
/// construct and its position.
pub fn for_loop_is_refused() {
    let source = "i = 0\nfor x in [1, 2]\n    ? x\n";
    let options = options("for_loop");
    let error = compile_source(source, "for_loop", &options).expect_err("the loop is refused");
    let SourceError::Translate(diagnostics) = &error else {
        panic!("expected a translation refusal, got {error}");
    };
    let first = &diagnostics[0];
    assert!(
        first.message.contains("`for` loop") && first.line == 2 && first.column == 1,
        "{first:?}"
    );
    assert_eq!(
        std::fs::read_dir(out_dir("for_loop"))
            .map(|e| e.count())
            .unwrap_or(0),
        0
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
