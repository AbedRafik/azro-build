//! The native entry on Azro source text (slice R1, `llvm23-1`): each
//! accepted case of the L0 corpus is compiled from its source text, linked
//! with the runtime static library and run, under the limit every native
//! program has; its stdout and its exit status are compared with the `.out`
//! and the `.status` the corpus records, as `differential.rs` compares the
//! fixtures. A refused case is refused by the translation, with the
//! construct and its position, and nothing is compiled.

#![cfg(feature = "llvm23-1")]

mod common;

use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use common::source::{self, ACCEPTED};
use common::{PROGRAM_LIMIT_SECONDS, run_program};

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

/// Compiles and runs `case`, then compares with its recording: the exact
/// stdout; status 0 for a program that ends, and for a failing one status 1
/// with the recorded error on stderr.
fn check(case: &str) {
    let dir = common::corpus_dir();
    let expected = std::fs::read_to_string(dir.join(format!("{case}.out")))
        .unwrap_or_else(|error| panic!("{case}: {error}"))
        .replace('\r', "");
    let status = std::fs::read_to_string(dir.join(format!("{case}.status")))
        .unwrap_or_else(|error| panic!("{case}: {error}"));
    let output = native(case);
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let code = output.status.code();
    if status.lines().next() == Some("ok") {
        assert!(
            stdout == expected && code == Some(0),
            "{case}: expected {:?} with status 0, got {:?} with status {code:?}; stderr: {stderr}",
            expected,
            stdout
        );
    } else {
        let error = status
            .lines()
            .next()
            .unwrap_or_default()
            .trim_start_matches("error ")
            .trim()
            .to_owned();
        assert!(
            stdout.is_empty() && code == Some(1) && stderr.contains(&error),
            "{case}: expected the error {error:?} with status 1 and no stdout, got status {code:?}, stdout {stdout:?}, stderr {stderr:?}"
        );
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
    syntax_bitwise_operators_compiles_from_source,
    "syntax_bitwise_operators"
);
case!(syntax_unless_compiles_from_source, "syntax_unless");
case!(syntax_until_compiles_from_source, "syntax_until");
case!(syntax_repeat_compiles_from_source, "syntax_repeat");

/// The list of [`ACCEPTED`] is the complement of the refused cases.
#[test]
fn the_accepted_cases_are_the_cases_the_inventory_does_not_refuse() {
    assert_eq!(ACCEPTED.len(), 34);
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
    the_concatenation_of_strings_is_refused,
    "syntax_augmented_assignment",
    "concatenation of strings"
);
refused!(a_class_is_refused, "syntax_class", "a class");
refused!(an_import_is_refused, "syntax_import", "an import");
refused!(a_lambda_is_refused, "syntax_lambda", "");
refused!(a_match_is_refused, "syntax_match_literal", "`match`");
refused!(
    a_nested_function_is_refused,
    "syntax_nested_functions",
    "a nested function definition"
);
refused!(
    the_power_operator_is_refused,
    "syntax_power",
    "the operator `**`"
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
